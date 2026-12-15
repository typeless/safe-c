// Static bounds: a test that a pointer field's current element is not the
// terminator, read through a local pointer ('r->p'), lets that field step once,
// as it does for a local; a field of a local struct ('s.p') does not. Any call,
// any store outside a local, a declaration or compound literal whose object a
// pointer may reach, and any write of the pointer end the fact. Found porting
// parson (its reader).
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -triple aarch64-linux-gnu -isystem %S/Inputs -verify %s

void rewrite(void);

struct reader { const char *__null_terminated p; int n; };
struct outer { struct reader *in; };

void after_ne(struct reader *r) {
  if (*r->p != '{')
    return;
  r->p++;
}

void after_eq(struct reader *r) {
  if (*r->p == '\0')
    return;
  else if (*r->p == '\\')
    r->p++;
}

void spaces(struct reader *r) {
  while (*r->p == ' ')
    r->p++;
}

const char *__null_terminated plus_one(struct reader *r) {
  if (!*r->p)
    return r->p;
  return r->p + 1;
}

void each_step_tested(struct reader *r) {
  if (*r->p != 'a')
    return;
  r->p++;
  if (*r->p != 'b')
    return;
  r->p++;
}

void two_steps(struct reader *r) {
  if (*r->p != 'a')
    return;
  r->p++;
  r->p++; // expected-error {{Safe C cannot prove 'r->p++' does not step past the terminator}}
}

void call_between(struct reader *r) {
  if (*r->p != 'a')
    return;
  rewrite();
  r->p++; // expected-error {{Safe C cannot prove 'r->p++' does not step past the terminator}}
}

void store_between(struct reader *r, int *q) {
  if (*r->p != 'a')
    return;
  *q = 0;
  r->p++; // expected-error {{Safe C cannot prove 'r->p++' does not step past the terminator}}
}

void other_field_store(struct reader *r) {
  if (*r->p != 'a')
    return;
  r->n = 0;
  r->p++; // expected-error {{Safe C cannot prove 'r->p++' does not step past the terminator}}
}

void other_reader(struct reader *r, struct reader *s) {
  if (*r->p != 'a')
    return;
  s->p++; // expected-error {{Safe C cannot prove 's->p++' does not step past the terminator}}
}

void reader_moved(struct reader *r, struct reader *s) {
  if (*r->p != 'a')
    return;
  r = s;
  r->p++; // expected-error {{Safe C cannot prove 'r->p++' does not step past the terminator}}
}

void whole_copy(struct reader *r, struct reader *s) {
  if (*r->p != 'a')
    return;
  *r = *s;
  r->p++; // expected-error {{Safe C cannot prove 'r->p++' does not step past the terminator}}
}

void two_arrows(struct outer *o) {
  if (*o->in->p != 'a')
    return;
  o->in->p++; // expected-error {{Safe C cannot prove 'o->in->p++' does not step past the terminator}}
}

void false_branch(struct reader *r) {
  if (*r->p == 'a')
    return;
  r->p++; // expected-error {{Safe C cannot prove 'r->p++' does not step past the terminator}}
}

void joined(struct reader *r, int k) {
  if (k) {
    if (*r->p != 'a')
      return;
  }
  r->p++; // expected-error {{Safe C cannot prove 'r->p++' does not step past the terminator}}
}

void local_struct(void) {
  struct reader s = {"ab", 0};
  if (*s.p == 0)
    return;
  s.p++; // expected-error {{Safe C cannot prove 's.p++' does not step past the terminator}}
}

void unrelated_local(struct reader *r, const char *__null_terminated q) {
  if (*r->p == 0 || *q == 0)
    return;
  q++;
  r->p++;
}

void step_kills_local(struct reader *r, const char *__null_terminated q) {
  if (*r->p == 0 || *q == 0)
    return;
  r->p++;
  q++; // expected-error {{Safe C cannot prove 'q++' does not step past the terminator}}
}

void loop_head(struct reader *r) {
  if (*r->p == 0)
    return;
  while (r->n) {
    r->p++; // expected-error {{Safe C cannot prove 'r->p++' does not step past the terminator}}
    r->n--;
  }
}

void redeclared(struct reader *s, int n) {
  struct reader *r = s;
  if (*r->p == 0)
    return;
again:;
  struct reader t = {"", 0};
  if (n) {
    r->p++; // expected-error {{Safe C cannot prove 'r->p++' does not step past the terminator}}
    return;
  }
  n = 1;
  r = &t;
  t.p = "a";
  if (*r->p == 0)
    return;
  goto again;
}

void local_redeclared(void) {
  char b0[__null_terminated 2] = "x";
  const char *__null_terminated p = b0;
  int n = 0;
  if (*p != 'x')
    return;
again:;
  char buf[__null_terminated 2] = "";
  if (n) {
    p++; // expected-error {{Safe C cannot prove 'p++' does not step past the terminator}}
    return;
  }
  p = buf;
  if (*p != 'x')
    return;
  n = 1;
  goto again;
}

void literal_again(const char *__null_terminated a, const char *__null_terminated b) {
  struct reader s0 = {a, 0};
  struct reader *r = &s0;
  int n = 0;
  if (*r->p != 'x')
    return;
again:;
  struct reader *t = &(struct reader){b, 0};
  if (n) {
    r->p++; // expected-error {{Safe C cannot prove 'r->p++' does not step past the terminator}}
    return;
  }
  r = t;
  t->p = a;
  if (*r->p != 'x')
    return;
  n = 1;
  goto again;
}

struct wrap { struct reader a; struct reader b; };

void nested(struct wrap *w) {
  if (*w->a.p != 'a')
    return;
  w->a.p++;
}

void nested_other(struct wrap *w) {
  if (*w->a.p != 'a')
    return;
  w->b.p++; // expected-error {{Safe C cannot prove 'w->b.p++' does not step past the terminator}}
}

void volatile_reader(volatile struct reader *r) {
  if (*r->p != 'a')
    return;
  r->p++; // expected-error {{Safe C cannot prove 'r->p++' does not step past the terminator}}
}
#include <stdatomic.h>
void step_after_atomic_store(void) {
  char b[__null_terminated 2] = "x";
  const char *__null_terminated p = b;
  _Atomic char *__single q = (_Atomic char *)b;
  if (*p != 'x')
    return;
  atomic_store(q, 0);
  p++; // expected-error {{Safe C cannot prove 'p++' does not step past the terminator}}
}
