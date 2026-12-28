// A struct assignment sets each field to its value: a condition that reads the
// struct through a pointer finds the values there.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

struct S { int w, h; };
struct T { int w; };
struct P { struct S in; int k; };
struct A { int n, a[4]; };
void need(struct S *s, int w) _Pre(w == s->w); // expected-note 0+{{'_Pre' is here}}
void need_one(struct T *t, int w) _Pre(w == t->w); // expected-note 0+{{'_Pre' is here}}

void literal(struct S *s, int w) {
  *s = (struct S){.w = w, .h = 1};
  need(s, w);
}

void copy(struct S *d, struct S *s, int w) {
  if (s->w != w)
    return;
  *d = *s;
  need(d, w);
}

void left_out(struct S *s) {
  *s = (struct S){.h = 1};
  need(s, 0);
}

void only_field(struct T *t, int w) {
  struct T u;
  u.w = w;
  *t = u;
  need_one(t, w);
}

void nested(struct P *p, int w) {
  *p = (struct P){{w, 1}, 2};
  need(&p->in, w);
}

void local(int w) {
  struct S s = {.w = w};
  need(&s, w);
}

void element(struct A *p, struct A *q) {
  if (p->a[0] >= 0 && p->a[0] < 4) {
    *p = *p;
    q->a[p->a[0]] = 1;
  }
}

void other_field(struct S *s, int w, int h) {
  *s = (struct S){.w = h, .h = w};
  need(s, w); // expected-error {{cannot prove 'w == s->w'}} expected-note 0+{{}}
}

void other_struct(struct S *d, struct S *s, int w) {
  if (s->w != w)
    return;
  *s = *d;
  need(s, w); // expected-error {{cannot prove 'w == s->w'}} expected-note 0+{{}}
}

void set_again(struct S *s, struct S *t, int w) {
  *s = (struct S){.w = w, .h = 1};
  t->w = 0;
  need(s, w); // expected-error {{cannot prove 'w == s->w'}} expected-note 0+{{}}
}
