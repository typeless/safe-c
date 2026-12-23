// The core language's storage (safe-c-notes/core-language.md): a declaration is a slot and a store of its initializer, or of a
// havoc value without one; a compound literal is a slot stored where it is
// evaluated; a struct assignment or initializer stores each scalar member and
// element, with zero for those an initializer leaves out; a union member is an
// offset in the union's one slot, and a union copied or left uninitialized is
// an unclassified operation.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s
// expected-no-diagnostics

struct pair { int a; int b; };
union un { int arr[2]; int x; };

// CHECK-LABEL: core decls
// CHECK: slot [[X:[0-9]+]] x : int 4 bytes
// CHECK: slot [[Y:[0-9]+]] y : int 4 bytes
// CHECK: [[XA:%[0-9]+]] = slot [[X]]
// CHECK-NEXT: store int [[XA]], 5
// CHECK: [[YA:%[0-9]+]] = slot [[Y]]
// CHECK-NEXT: [[H:%[0-9]+]] = havoc int
// CHECK-NEXT: assume ge int [[H]], -2147483648 type-range
// CHECK-NEXT: assume le int [[H]], 2147483647 type-range
// CHECK-NEXT: store int [[YA]], [[H]]
int decls(void) {
  int x = 5;
  int y;
  y = x;
  return y;
}

// CHECK-LABEL: core literal
// CHECK: slot [[L:[0-9]+]] <CompoundLiteralExpr '(struct pair){1, 2}' {{.*}}> : struct pair 8 bytes
// CHECK: [[LA:%[0-9]+]] = slot [[L]]
// CHECK-NEXT: store int [[LA]], 1
// CHECK-NEXT: [[B:%[0-9]+]] = add int * [[LA]], 4
// CHECK-NEXT: store int [[B]], 2
int literal(void) {
  struct pair *p = &(struct pair){1, 2};
  return p->b;
}

// CHECK-LABEL: core assign
// CHECK: bb1:
// CHECK-NOT: store struct pair
// CHECK: [[A:%[0-9]+]] = load int [[OA:%[0-9]+]]
// CHECK: store int [[SA:%[0-9]+]], [[A]]
// CHECK: [[OB:%[0-9]+]] = add int * [[OA]], 4
// CHECK-NEXT: [[B:%[0-9]+]] = load int [[OB]]
// CHECK: [[SB:%[0-9]+]] = add int * [[SA]], 4
// CHECK-NEXT: store int [[SB]], [[B]]
// CHECK-NOT: store struct pair
// CHECK: ret
int assign(struct pair o) {
  struct pair s = {0, 0};
  s = o;
  return s.a;
}

// CHECK-LABEL: core uninit
// CHECK: slot [[P:[0-9]+]] p : struct pair 8 bytes
// CHECK: [[PA:%[0-9]+]] = slot [[P]]
// CHECK-NEXT: [[H0:%[0-9]+]] = havoc int
// CHECK-NEXT: assume ge int [[H0]], -2147483648 type-range
// CHECK-NEXT: assume le int [[H0]], 2147483647 type-range
// CHECK-NEXT: store int [[PA]], [[H0]]
// CHECK-NEXT: [[H1:%[0-9]+]] = havoc int
// CHECK-NEXT: assume ge int [[H1]], -2147483648 type-range
// CHECK-NEXT: assume le int [[H1]], 2147483647 type-range
// CHECK-NEXT: [[PB:%[0-9]+]] = add int * [[PA]], 4
// CHECK-NEXT: store int [[PB]], [[H1]]
int uninit(void) {
  struct pair p;
  p.a = 1;
  return p.a;
}

// CHECK-LABEL: core tails
// CHECK: slot [[A:[0-9]+]] a : int[3] 12 bytes
// CHECK: slot [[S:[0-9]+]] s : char[4] 4 bytes
// CHECK: [[AA:%[0-9]+]] = slot [[A]]
// CHECK-NEXT: store int [[AA]], 7
// CHECK-NEXT: [[A1:%[0-9]+]] = add int * [[AA]], 4
// CHECK-NEXT: store int [[A1]], 0
// CHECK-NEXT: [[A2:%[0-9]+]] = add int * [[AA]], 8
// CHECK-NEXT: store int [[A2]], 0
// CHECK: [[SA:%[0-9]+]] = slot [[S]]
// CHECK-NEXT: store char [[SA]], 104
// CHECK-NEXT: [[S1:%[0-9]+]] = add char * [[SA]], 1
// CHECK-NEXT: store char [[S1]], 105
// CHECK-NEXT: [[S2:%[0-9]+]] = add char * [[SA]], 2
// CHECK-NEXT: store char [[S2]], 0
// CHECK-NEXT: [[S3:%[0-9]+]] = add char * [[SA]], 3
// CHECK-NEXT: store char [[S3]], 0
int tails(void) {
  int a[3] = {7};
  char s[4] = "hi";
  return a[0] + s[0];
}

// CHECK-LABEL: core union_member
// CHECK: slot [[U:[0-9]+]] u : union un 8 bytes
// CHECK: [[U0:%[0-9]+]] = slot [[U]]
// CHECK-NEXT: = call unknown<DeclStmt>() writes object [[U0]]
// CHECK-NEXT: [[UA:%[0-9]+]] = slot [[U]]
// CHECK-NEXT: store int [[UA]], 7
// CHECK: [[UB:%[0-9]+]] = slot [[U]]
// CHECK-NEXT: [[UN:%[0-9]+]] = narrow [[UB]], 8
// CHECK: [[E1:%[0-9]+]] = add int *__bidi_indexable [[UN]], {{%[0-9]+}}
// CHECK: load int [[E1]]
int union_member(void) {
  union un u;
  u.x = 7;
  return u.arr[1];
}

// CHECK-LABEL: core union_copy
// CHECK: slot [[W:[0-9]+]] w : union un 8 bytes
// CHECK: [[WA:%[0-9]+]] = slot [[W]]
// CHECK-NEXT: store int [[WA]], 1
// CHECK-NEXT: [[W1:%[0-9]+]] = add int * [[WA]], 4
// CHECK-NEXT: store int [[W1]], 2
// CHECK: = call unknown<BinaryOperator>({{%[0-9]+}}, {{%[0-9]+}})
// CHECK-NOT: store union un
// CHECK: ret
int union_copy(union un v) {
  union un w = {{1, 2}};
  w = v;
  return w.x;
}

// CHECK-LABEL: core volatile_copy
// CHECK: = load volatile struct pair *__single
// CHECK: [[C:%[0-9]+]] = slot 1
// CHECK-NEXT: [[A:%[0-9]+]] = havoc int
// CHECK-NEXT: assume ge int [[A]], -2147483648 type-range
// CHECK-NEXT: assume le int [[A]], 2147483647 type-range
// CHECK-NEXT: store int [[C]], [[A]]
// CHECK-NEXT: [[B:%[0-9]+]] = havoc int
// CHECK-NOT: load int
// CHECK: store int {{%[0-9]+}}, [[B]]
int volatile_copy(volatile struct pair *v) {
  struct pair c = *v;
  return c.a;
}

struct flagged { volatile int flag; int count; };

// CHECK-LABEL: core volatile_field_copy
// CHECK: [[P:%[0-9]+]] = load struct flagged *__single
// CHECK: [[C:%[0-9]+]] = slot 1
// CHECK-NEXT: [[F:%[0-9]+]] = havoc int
// CHECK: store int [[C]], [[F]]
// CHECK-NEXT: [[N:%[0-9]+]] = add int * [[P]], 4
// CHECK-NEXT: = load int [[N]]
int volatile_field_copy(struct flagged *p) {
  struct flagged c = *p;
  return c.count;
}
