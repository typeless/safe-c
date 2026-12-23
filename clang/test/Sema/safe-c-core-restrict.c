// 'restrict' at a call: the argument and each other pointer argument point
// into different objects.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

struct node {
  int *p;
  int k;
};
static void put(int *restrict d, const int *s) { *d = *s; }
static int ga, gb;

void slots(int k) {
  int a = 0, b = 1, c = 2;
  put(&a, &b);
  put(&ga, &a);
  put(&ga, &gb);
  put(&a, &a); // expected-error {{Safe C cannot prove that '&a' and '&a' point into different objects, as 'restrict' on 'put' requires}}
  put(&ga, &ga); // expected-error {{Safe C cannot prove that '&ga' and '&ga' point into different objects, as 'restrict' on 'put' requires}}
  int *r = k ? &a : &b;
  put(&c, r);
  put(&a, r); // expected-error {{Safe C cannot prove that '&a' and 'r' point into different objects, as 'restrict' on 'put' requires}}
}
void parameters(int *p, int *q, struct node *n) {
  int a = 0;
  put(&a, n->p);
  put(&a, p);
  put(p, &a);
  put(p, q); // expected-error {{Safe C cannot prove that 'p' and 'q' point into different objects, as 'restrict' on 'put' requires}}
  put(p, &ga); // expected-error {{Safe C cannot prove that 'p' and '&ga' point into different objects, as 'restrict' on 'put' requires}}
  put(p, n->p); // expected-error {{Safe C cannot prove that 'p' and 'n->p' point into different objects, as 'restrict' on 'put' requires}}
}
void fields(void) {
  struct node n = {&ga, 0};
  int x = 0;
  put(&x, n.p);
  put(&n.k, &x);
  put(&n.k, &n.k); // expected-error {{Safe C cannot prove that '&n.k' and '&n.k' point into different objects, as 'restrict' on 'put' requires}}
}

static int *same(int *p) { return p; }
static struct node held(int *p) {
  struct node n = {p, 0};
  return n;
}
void copies(int k) {
  int a = 0, b = 0;
  int arr[4] = {0};
  struct node n = {&a, 0}, m = n;
  int *__single r = &b;
  int *__single *__single at = &r;
  put(&a, m.p); // expected-error {{point into different objects}}
  put(&a, same(&a)); // expected-error {{point into different objects}}
  put(&b, *at); // expected-error {{point into different objects}}
  put(&arr[0], &arr[1]); // expected-error {{point into different objects}}
  put(&a, held(&a).p); // expected-error {{point into different objects}}
  for (int i = 0; i < k; i++) {
    put(&b, r); // expected-error {{point into different objects}}
    r = &a;
  }
  put(&b, k ? &a : m.p);
}
void kept_later(void) {
  struct node n = {&ga, 0};
  int a = 0;
  put(&a, n.p);
  n.p = &a;
  put(&a, n.p); // expected-error {{point into different objects}}
}
void kept_in_a_loop(int k) {
  struct node n = {&ga, 0};
  int a = 0;
  for (int i = 0; i < k; i++) {
    put(&a, n.p); // expected-error {{point into different objects}}
    n.p = &a;
  }
}

static const int *same_const(const int *p) { return p; }
struct view {
  const int *p;
};
void read_only_copies(int k) {
  int a = 0, b = 0;
  put(&a, same_const(&b));
  put(&b, same_const(&b)); // expected-error {{point into different objects}}
  const int *q = same_const(&a);
  put(&a, q); // expected-error {{point into different objects}}
  put(&a, k ? same_const(&a) : &b); // expected-error {{point into different objects}}
  struct view v = {same_const(&a)};
  put(&a, v.p); // expected-error {{point into different objects}}
}

static const int *_Nullable kept;
static void keep(const int *p) { kept = p; }
void read_only_kept(void) {
  int a = 0;
  keep(&a);
  const int *q = kept;
  if (q)
    put(&a, q); // expected-error {{point into different objects}}
}
