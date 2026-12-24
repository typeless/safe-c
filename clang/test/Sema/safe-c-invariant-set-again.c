// A 'goto' back past a declaration runs its initializer again, after the
// object is filled with zero bytes, so what the initializer reads through an
// older pointer to the object may break its _Invariant.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

struct less { int lo, hi; } _Invariant(lo < hi);
struct held { int k; struct less in; };
int more(void);
struct less make(struct less *_Nullable p);
int peek(struct less *p);

int again_call(void) {
  struct less *_Nullable p = 0;
top:;
  struct less o = make(p); // expected-error {{a 'goto' back past this declaration sets 'o' again}}
  p = &o;
  if (more())
    goto top;
  return o.lo;
}
int again_member(void) {
  struct less *_Nullable p = 0;
top:;
  struct held h = {p ? peek(p) : 0, {1, 2}}; // expected-error {{a 'goto' back past this declaration sets 'h' again}}
  p = &h.in;
  if (more())
    goto top;
  return h.k;
}
int again_element(void) {
  struct less *_Nullable p = 0;
top:;
  struct held a[2] = {{p ? peek(p) : 0, {1, 2}}, {0, {3, 4}}}; // expected-error {{a 'goto' back past this declaration sets 'a' again}}
  p = &a[1].in;
  if (more())
    goto top;
  return a[0].k;
}
int again_from_initializer(int n) {
  struct less *_Nullable p = 0;
top:;
  if (p && n == 2)
    return peek(p);
  struct held h = {({ if (n == 1) { n = 2; goto top; } 0; }), {1, 2}}; // expected-error {{a 'goto' back past this declaration sets 'h' again}}
  p = &h.in;
  return h.k;
}
int again_no_address(void) {
top:;
  struct less o = make(0);
  if (more())
    goto top;
  return o.lo;
}
int again_reads_nothing(int k) {
top:;
  struct held h = {k, {1, 2}};
  if (more() && peek(&h.in))
    goto top;
  return h.k;
}
int once(void) {
  if (more())
    goto out;
  {
    struct less o = make(0);
    return peek(&o);
  }
out:
  return 0;
}
int left_block(void) {
top:;
  {
    struct less first = {1, 2};
    struct less o = make(&first);
    if (peek(&o))
      goto top;
  }
  return 0;
}

// What a test proved of the object ends before its initializer reads it, with
// or without an _Invariant, through a pointer or by name.
struct pair { int a, b; };
extern const int table[8];
int peek_pair(struct pair *p);
int fact_pointer(int c) {
  struct pair *q;
  goto body;
top:;
  struct pair t = {0, table[q->a - 5]}; // expected-error {{Safe C cannot prove '0 <= q->a - 5 && q->a - 5 < 8'}} expected-note {{check it}}
  c = t.b;
body:
  t.a = 5;
  q = &t;
  if (q->a != 5)
    return 0;
  if (c)
    goto top;
  return 0;
}
int fact_name(int c) {
  goto body;
top:;
  struct pair t = {table[t.a - 5], 0}; // expected-error {{Safe C cannot prove '0 <= t.a - 5 && t.a - 5 < 8'}} expected-note {{check it}}
  c = t.a;
body:
  t.a = 5;
  if (c)
    goto top;
  return 0;
}
int fact_scalar(int c) {
  goto body;
top:;
  int n = table[n - 5]; // expected-error {{Safe C cannot prove '0 <= n - 5 && n - 5 < 8'}} expected-note {{check it}}
  c = n;
body:
  n = 5;
  if (c)
    goto top;
  return 0;
}
int fact_goto_inside(int c) {
  struct pair *q;
  goto body;
top:;
  struct pair t = {0, ({ if (c == 9) goto top; table[q->a - 5]; })}; // expected-error {{Safe C cannot prove '0 <= q->a - 5 && q->a - 5 < 8'}} expected-note {{check it}}
  c = t.b;
body:
  t.a = 5;
  q = &t;
  if (q->a != 5)
    return 0;
  if (c)
    goto top;
  return 0;
}
int fact_label_inside(int c) {
  goto body;
top:;
  struct pair t = {({ again:; if (c == 9) { c = 0; goto again; } table[t.a - 5]; }), 0}; // expected-error {{Safe C cannot prove '0 <= t.a - 5 && t.a - 5 < 8'}} expected-note {{check it}}
  c = t.a;
body:
  t.a = 5;
  if (c)
    goto top;
  return 0;
}
int fact_loop_inside(int c) {
  goto body;
top:;
  int n = ({ for (;;) { c = table[n - 5]; break; } 1; }); // expected-error {{Safe C cannot prove '0 <= n - 5 && n - 5 < 8'}} expected-note {{check it}}
body:
  n = 5;
  if (c)
    goto top;
  return n;
}
int fact_nested(int c) {
  int n = ({
    goto body;
  top:;
    int m = table[m - 5]; // expected-error {{Safe C cannot prove '0 <= m - 5 && m - 5 < 8'}} expected-note {{check it}}
    c = m;
  body:
    m = 5;
    if (c)
      goto top;
    (int)sizeof(n) + m;
  });
  return n;
}
int fact_tested_in_initializer(int c) {
  struct pair s = {7, 0}, *q = &s;
again:;
  struct pair t = {q->a >= 5 && q->a < 13 ? table[q->a - 5] : 0, 1};
  if (c-- > 0 && peek_pair(&t))
    goto again;
  return t.a;
}
int fact_tested_inside(struct pair *q, int c) {
top:;
  struct pair t = {q->a >= 5 && q->a < 13 ? table[q->a - 5] : 0, 1};
  c -= t.a;
  if (c > 0)
    goto top;
  return t.b;
}
