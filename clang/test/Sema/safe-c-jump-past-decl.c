// A local struct or array holding a pointer is zero filled at its declaration, and the
// ownership check counts on its owners starting empty. A jump past the
// declaration leaves stale bytes, which 'free(_Take(s.p))' would free, so
// under -fsafe-c no jump may pass one, nor leave its initializer for a label
// past it (C itself allows both). The same holds for a struct with an
// _Invariant, which its initializer makes true.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s
void free(void *_Owned _Nullable);
struct S { int *_Owned _Nullable p; };
struct N { int n; };
struct Less { int lo, hi; } _Invariant(lo < hi);
struct Held { int n; struct Less in[2]; };

void before_first_case(int k) {
  switch (k) {
    struct S s; // expected-note 2 {{jump bypasses initialization}}
  case 1: // expected-error {{cannot jump from switch statement to this case label}}
    break;
  case 2: // expected-error {{cannot jump from switch statement to this case label}}
    free(_Take(s.p));
    break;
  }
}
void initialized_in_case(int k) {
  switch (k) {
  case 1:;
    struct S s = {0}; // expected-note {{jump bypasses initialization}}
    (void)s;
  case 2: // expected-error {{cannot jump from switch statement to this case label}}
    break;
  }
}
void goto_forward(void) {
  goto out; // expected-error {{cannot jump from this goto statement to its label}}
  struct S s = {0}; // expected-note {{jump bypasses initialization}}
  (void)s;
out:
  return;
}
int invariant_goto(int c) {
  if (c)
    goto skip; // expected-error {{cannot jump from this goto statement to its label}}
  struct Less o = {1, 2}; // expected-note {{jump bypasses initialization}}
skip:
  return o.lo;
}
int invariant_switch(int k) {
  switch (k) {
  case 1:;
    struct Held o[1] = {{0, {{1, 2}, {1, 2}}}}; // expected-note {{jump bypasses initialization}}
    return o[0].in[1].lo;
  case 2: // expected-error {{cannot jump from switch statement to this case label}}
    return o[0].in[1].lo;
  }
  return 0;
}
int invariant_goto_in_initializer(int c) {
  struct Less o = {1, ({ // expected-note {{jump bypasses initialization}}
                     if (c)
                       goto skip; // expected-error {{cannot jump from this goto statement to its label}}
                     2;
                   })};
skip:
  return o.lo;
}
int invariant_goto_in_for_initializer(int c) {
  for (struct Less o = {1, ({ if (c) goto skip; 2; })};;) { // expected-error {{cannot jump from this goto statement to its label}} expected-note {{jump bypasses initialization}}
  skip:
    return o.lo;
  }
}
int invariant_goto_around(int c) {
top:;
  {
    struct Less o = {1, ({ if (c == 1) { c = 0; goto top; } if (c) goto out; 2; })};
    c += o.lo;
  }
out:
  return c;
}
void owner_array(int k) {
  switch (k) {
    int *_Owned _Nullable a[2]; // expected-note {{jump bypasses initialization}}
  case 1: // expected-error {{cannot jump from switch statement to this case label}}
    free(_Take(a[1]));
    break;
  }
}
// These are fine: no pointers, or the declaration is not jumped over.
void plain_data(int k) {
  switch (k) {
    struct N n;
  case 1:
    (void)n;
    break;
  }
}
void in_braces(int k) {
  struct S t = {0};
  switch (k) {
  case 1: {
    struct S s = {0};
    (void)s;
    break;
  }
  case 2:
    (void)t;
    break;
  }
}
// The file has ordinary errors, so the flow checks skip the bodies that hold them and say so.
// expected-note@* {{8 function bodies with errors were not checked for nullable pointers, locks or lifetimes}}
