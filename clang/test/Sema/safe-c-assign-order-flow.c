// The left side of a struct assignment runs first, so a test or a store on the
// right side comes too late for it, and a store on the left side in time.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -triple aarch64-linux-gnu -isystem %S/Inputs -verify %s

struct T { int k, v; };

int null_test_on_the_right(int *_Nullable p, struct T t) {
  struct T a[4] = {0};
  a[*p & 3] = ({ // expected-error {{dereference of nullable pointer}} expected-note 0+{{}}
    if (!p)
      return -1;
    t;
  });
  return a[0].k;
}
int index_set_on_the_right(struct T t) {
  struct T a[4] = {0};
  int i; // expected-note 0+{{}}
  a[i & 3] = ({ // expected-error {{variable 'i' is uninitialized when used here}}
    i = 1;
    t;
  });
  return a[0].k;
}
int index_set_on_the_left(void) {
  struct T a[4] = {0};
  int i;
  a[(i = 2)] = ({
    struct T u = {i, i};
    u;
  });
  return a[0].k;
}

enum tag { A, B };
struct Tagged {
  enum tag kind;
  union _Tagged_by(kind) {
    int a _When(A);
    struct T b _When(B);
  };
};
void member_read_before_it_is_written(struct Tagged *e) {
  e->kind = B;
  e->b = e->b; // expected-error {{'b' has not been written since the tag changed}}
}

int atomics_of_other_languages(int v) {
  _Atomic int x = 0;
  return __opencl_atomic_fetch_add(&x, v, 5, 1); // expected-error {{'__opencl_atomic_fetch_add' is a compiler builtin that accesses memory without any check}}
}
