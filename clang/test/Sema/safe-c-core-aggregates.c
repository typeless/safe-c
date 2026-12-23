// No load, store or havoc in the core moves a struct, union or array value: a
// struct rvalue lowers to the address of the bytes that hold it, and a copy
// moves each scalar leaf. A call's struct result and a struct parameter are a
// havoc per leaf; a conditional's struct value is copied per leaf from the
// chosen arm into its slot; a union copy or parameter stays unknown.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not='{{(load|store|havoc) (struct|union) [A-Za-z_0-9]+ %}}' \
// RUN:   --implicit-check-not='{{(load|store|havoc) [^%]*\[[0-9]*\] %}}'
// expected-no-diagnostics

struct S {
  int a;
  int b;
};
struct S mk(void);

// CHECK-LABEL: core call_assign
// CHECK: store int {{%[0-9]+}}, 3
// CHECK: = call mk()
// CHECK-NEXT: [[T:%[0-9]+]] = slot [[TS:[0-9]+]]
// CHECK-NEXT: [[HA:%[0-9]+]] = havoc int
// CHECK: store int [[T]], [[HA]]
// CHECK-NEXT: [[HB:%[0-9]+]] = havoc int
// CHECK: [[TB:%[0-9]+]] = add int * [[T]], 4
// CHECK-NEXT: store int [[TB]], [[HB]]
// CHECK: [[VA:%[0-9]+]] = load int [[T]]
// CHECK: store int [[SA:%[0-9]+]], [[VA]]
// CHECK: [[VB:%[0-9]+]] = load int
// CHECK: [[SB:%[0-9]+]] = add int * [[SA]], 4
// CHECK-NEXT: store int [[SB]], [[VB]]
// CHECK: ret
int call_assign(void) {
  struct S s;
  s.a = 0;
  s.b = 3;
  s = mk();
  return s.b;
}

// CHECK-LABEL: core call_init
// CHECK: = call mk()
// CHECK-NEXT: = slot
// CHECK-NEXT: = havoc int
// CHECK: ret
int call_init(void) {
  struct S s = mk();
  return s.b;
}

// CHECK-LABEL: core call_through_pointer
// CHECK: = call mk()
// CHECK: [[T:%[0-9]+]] = slot
// CHECK: [[Q:%[0-9]+]] = load struct S *__single
// CHECK-NEXT: [[V:%[0-9]+]] = load int [[T]]
// CHECK: store int [[Q]], [[V]]
// CHECK: ret
void call_through_pointer(struct S *q) { *q = mk(); }

// CHECK-LABEL: core conditional_assign
// CHECK: slot [[J:[0-9]+]] <ConditionalOperator {{.*}}> : struct S 8 bytes
// CHECK: [[JA:%[0-9]+]] = slot [[J]]
// CHECK-NEXT: [[LA:%[0-9]+]] = load int
// CHECK: store int [[JA]], [[LA]]
// CHECK: [[JB:%[0-9]+]] = slot [[J]]
// CHECK: store int [[JB]],
// CHECK: [[J2:%[0-9]+]] = slot [[J]]
// CHECK: [[CA:%[0-9]+]] = load int [[J2]]
// CHECK: ret
int conditional_assign(int k) {
  struct S s = {0, 0};
  s = (k ? (struct S){1, 2} : (struct S){3, 4});
  return s.b;
}

// CHECK-LABEL: core parameter
// CHECK: bb0:
// CHECK-NEXT: [[A:%[0-9]+]] = slot 0
// CHECK-NEXT: [[H:%[0-9]+]] = havoc int
// CHECK-NEXT: assume ge int [[H]], -2147483648 type-range
// CHECK-NEXT: assume le int [[H]], 2147483647 type-range
// CHECK-NEXT: store int [[A]], [[H]]
// CHECK-NEXT: [[H2:%[0-9]+]] = havoc int
int parameter(struct S p) { return p.b; }

// CHECK-LABEL: core array_of_copies
// CHECK: [[Q:%[0-9]+]] = load struct S *__single
// CHECK: [[V:%[0-9]+]] = load int [[Q]]
// CHECK: store int {{%[0-9]+}}, [[V]]
// CHECK: ret
int array_of_copies(struct S *q) {
  struct S a[2] = {*q, *q};
  return a[1].b;
}

union U {
  int i;
  long l;
};

// CHECK-LABEL: core union_parameter
// CHECK: bb0:
// CHECK-NEXT: [[A:%[0-9]+]] = slot 0
// CHECK-NEXT: = call unknown<ParmVarDecl>() writes object [[A]]
int union_parameter(union U u) { return u.i; }

// CHECK-LABEL: core union_copy
// CHECK: store int {{%[0-9]+}}, 1
// CHECK-NEXT: [[S:%[0-9]+]] = slot 1
// CHECK-NEXT: [[D:%[0-9]+]] = slot 0
// CHECK-NEXT: = call unknown<BinaryOperator>([[D]], [[S]])
int union_copy(void) {
  union U a = {0}, b = {1};
  a = b;
  return a.i;
}

void g(struct S);

// CHECK-LABEL: core pass_by_value
// CHECK: slot 0 s : struct S 8 bytes
// CHECK-NEXT: slot [[C:[0-9]+]] <ImplicitCastExpr 's' {{.*}}> : struct S 8 bytes
// CHECK: store int {{%[0-9]+}}, 2
// CHECK: [[SA:%[0-9]+]] = slot 0
// CHECK-NEXT: [[CA:%[0-9]+]] = slot [[C]]
// CHECK-NEXT: [[VA:%[0-9]+]] = load int [[SA]]
// CHECK: store int [[CA]], [[VA]]
// CHECK: [[CB:%[0-9]+]] = add int * [[CA]], 4
// CHECK-NEXT: store int [[CB]],
// CHECK-NEXT: = call g([[CA]])
// CHECK-NEXT: ret
void pass_by_value(void) {
  struct S s = {1, 2};
  g(s);
}

// CHECK-LABEL: core return_by_value
// CHECK: slot 0 s : struct S 8 bytes
// CHECK-NEXT: slot [[R:[0-9]+]] <ReturnStmt {{.*}}> : struct S 8 bytes
// CHECK: store int {{%[0-9]+}}, 2
// CHECK: [[SA:%[0-9]+]] = slot 0
// CHECK-NEXT: [[RA:%[0-9]+]] = slot [[R]]
// CHECK-NEXT: [[VA:%[0-9]+]] = load int [[SA]]
// CHECK: store int [[RA]], [[VA]]
// CHECK: ret [[RA]]
struct S return_by_value(void) {
  struct S s = {1, 2};
  return s;
}
