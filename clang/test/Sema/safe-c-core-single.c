// A __single pointer the nullability analysis holds non-null by its
// declaration points at a whole object of its pointee type (increment 3, P3):
// a parameter, a call result, and a loaded field. A '_Nullable' one is null or
// points at such an object (c9), and is proven after a null test.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --allow-empty --implicit-check-not=lost --implicit-check-not=gained
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s --check-prefix=OFF

// COMPARE-NOT: error
// OFF-NOT: ) single

struct point { int x, y; };

// CHECK-LABEL: core param_default
// CHECK: assume bounds(%0, 8) single
int param_default(struct point *p) {
  return p->y;
}

// CHECK-LABEL: core param_explicit
// CHECK: assume bounds(%0, 8) single
int param_explicit(struct point *_Nonnull p) {
  return p->x;
}

// CHECK-LABEL: core param_nullable
// CHECK: assume bounds_or_null(%0, 8) single
int param_nullable(struct point *_Nullable p) {
  return p ? p->y : 0;
}

// CHECK-LABEL: core param_null_tested
// CHECK: assume bounds_or_null(%0, 8) single
int param_null_tested(struct point *p) {
  if (!p)
    return 0;
  return p->y;
}

// CHECK-LABEL: core param_integer
// CHECK-NOT: ) single
int param_integer(int x) {
  return x;
}

void take(struct point *p);

// CHECK-LABEL: core copied_member
// CHECK: assume bounds(%0, 8) single
int copied_member(struct point *p) {
  struct point *q = p;
  return q->y;
}

int copied_index(int *p) {
  int *q = p;
  return q[0];
}

void copied_passed(struct point *p) {
  struct point *q = p;
  take(q);
}

struct flexible {
  int n;
  char s[__counted_by(n)];
};

void take_string(const char *__null_terminated s);

void flexible_member(struct flexible *f) {
  __unsafe { take_string(__unsafe_terminated_by_from_indexable(0, f->s)); }
}

struct point *make_point(void);
struct point *_Nullable find_point(void);

struct links {
  struct point *first;
  struct point *_Nullable last;
};

// CHECK-LABEL: core call_result
// CHECK: assume bounds(%{{[0-9]+}}, 8) single
int call_result(void) {
  return make_point()->y;
}

// CHECK-LABEL: core call_nullable
// CHECK: assume bounds_or_null(%{{[0-9]+}}, 8) single
// CHECK-LABEL: core field_load
int call_nullable(void) {
  struct point *_Nullable p = find_point();
  return p ? p->y : 0;
}

// CHECK: assume bounds(%{{[0-9]+}}, 16) single
// CHECK: assume bounds(%{{[0-9]+}}, 8) single
int field_load(struct links *l) {
  return l->first->y;
}

// CHECK-LABEL: core field_nullable
// CHECK: assume bounds(%{{[0-9]+}}, 16) single
// CHECK: assume bounds_or_null(%{{[0-9]+}}, 8) single
int field_nullable(struct links *l) {
  struct point *_Nullable p = l->last;
  return p ? p->y : 0;
}

// CHECK-LABEL: core converted_across_loop
int converted_across_loop(struct point *m, struct point *l, int n) {
  struct point *q = m;
  int s = 0;
  for (int i = 0; i < n; ++i) {
    q = l;
    s += q->y;
    q = m;
  }
  return s + q->x;
}
