// A pointer to a sub-object gets the sub-object's bounds where
// -fbounds-safety's CodeGen gives them: an array decays to [p, p + its size)
// (CodeGenFunction::EmitArrayToWidePointerDecay), and '&' of a member or other
// lvalue is [p, p + its size) (AggExprEmitter::VisitUnaryAddrOf). The core
// lowers each as 'narrow', so a check on the pointer reads the sub-object's
// size, not its slot's. A count annotation made wide is [p, p + count)
// (AggExprEmitter::VisitBoundsSafetyPointerPromotionExpr): 'narrow' after
// the count's 'assume', for a flexible array member and a counted field.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s

struct T {
  int a[4];
  int n;
};

// CHECK-LABEL: core member_array
// CHECK: bb4:
// CHECK-NEXT: [[S:%[0-9]+]] = slot 1
// CHECK-NEXT: [[A:%[0-9]+]] = narrow [[S]], 16
// CHECK: [[E:%[0-9]+]] = add int *__bidi_indexable [[A]],
// CHECK-NEXT: check bounds([[E]], 4) subscript 's.a[i]'
int member_array(int i) {
  struct T s = {{0, 0, 0, 0}, 0};
  if (i < 0 || i >= 4)
    return 0;
  return s.a[i];
}

// CHECK-LABEL: core decayed
// CHECK: add int * {{%[0-9]+}}, 16
// CHECK: [[S:%[0-9]+]] = slot 1
// CHECK-NEXT: [[A:%[0-9]+]] = narrow [[S]], 16
// CHECK-NEXT: [[P:%[0-9]+]] = slot 2
// CHECK-NEXT: store int *__bidi_indexable [[P]], [[A]]
// CHECK: check bounds({{%[0-9]+}}, 4) subscript 'p[i]'
int decayed(int i) {
  struct T s = {{0, 0, 0, 0}, 0};
  int *p = s.a;
  if (i < 0 || i >= 4)
    return 0;
  return p[i];
}

// CHECK-LABEL: core row
// CHECK: bb6:
// CHECK-NEXT: [[M:%[0-9]+]] = slot 2
// CHECK-NEXT: [[MN:%[0-9]+]] = narrow [[M]], 32
// CHECK: [[R:%[0-9]+]] = add int (*__bidi_indexable)[4] [[MN]],
// CHECK-NEXT: check bounds([[R]], 16) subscript 'm[j]'
// CHECK-NEXT: [[RN:%[0-9]+]] = narrow [[R]], 16
// CHECK: [[E:%[0-9]+]] = add int *__bidi_indexable [[RN]],
// CHECK-NEXT: check bounds([[E]], 4) subscript 'm[j][i]'
int row(int j, int i) {
  int m[2][4] = {{0}};
  if (j < 0 || j >= 2 || i < 0 || i >= 4)
    return 0;
  return m[j][i];
}

// CHECK-LABEL: core member_address
// CHECK: add int * {{%[0-9]+}}, 16
// CHECK: [[F:%[0-9]+]] = add int * {{%[0-9]+}}, 16
// CHECK-NEXT: [[N:%[0-9]+]] = narrow [[F]], 4
// CHECK: check bounds([[N]], 4) to-single '&s.n'
int member_address(void) {
  struct T s = {{0, 0, 0, 0}, 0};
  int *__single q = &s.n;
  return *q;
}

// CHECK-LABEL: core element_address
// CHECK: [[A:%[0-9]+]] = narrow {{%[0-9]+}}, 16
// CHECK: [[E:%[0-9]+]] = add int *__bidi_indexable [[A]],
// CHECK-NOT: narrow
// CHECK: check bounds([[E]], 4) to-single '&s.a[1]'
int element_address(void) {
  struct T s = {{0, 0, 0, 0}, 0};
  int *__single q = &s.a[1];
  return *q;
}

// CHECK-LABEL: core address_of_deref
// CHECK: [[P:%[0-9]+]] = load int *__bidi_indexable
// CHECK-NOT: narrow
// CHECK: ret
int *__bidi_indexable address_of_deref(int *__bidi_indexable p) {
  return &*p; // expected-error {{Safe C cannot prove '*p' is in bounds}} expected-note {{}}
}

struct F { int n; int a[] __counted_by(n); };

// CHECK-LABEL: core flexible_member
// CHECK: [[A:%[0-9]+]] = add int (*)[] __counted_by(n) [[F:%[0-9]+]], 4
// CHECK: assume bounds([[A]], [[B:%[0-9]+]]) count
// CHECK-NEXT: [[N:%[0-9]+]] = narrow [[A]], [[B]]
// CHECK: [[E:%[0-9]+]] = add int *__bidi_indexable [[N]],
// CHECK-NEXT: check bounds([[E]], 4) subscript 'f->a[i]'
int flexible_member(struct F *f, int i) {
  if (i < 0 || i >= f->n)
    return 0;
  return f->a[i];
}

struct C { int n; int *__counted_by(n) p; };

// CHECK-LABEL: core counted_field
// CHECK: assume bounds([[P:%[0-9]+]], [[B:%[0-9]+]]) count
// CHECK-NEXT: [[N:%[0-9]+]] = narrow [[P]], [[B]]
// CHECK: [[E:%[0-9]+]] = add int *__bidi_indexable [[N]],
// CHECK-NEXT: check bounds([[E]], 4) subscript 'c->p[i]'
int counted_field(struct C *c, int i) {
  if (i < 0 || i >= c->n)
    return 0;
  return c->p[i];
}
