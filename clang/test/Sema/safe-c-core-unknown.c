// The core language's default (safe-c-notes/core-language.md): a construct the
// lowering does not classify is a call of 'unknown', with each lvalue operand
// passed by its address and each other operand by its value.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s

// CHECK-LABEL: core address
// CHECK: [[P:%[0-9]+]] = load int *__single
// CHECK-NEXT: [[V:%[0-9]+]] = call unknown<CStyleCastExpr>([[P]])
// CHECK-NEXT: assume ge long [[V]], -9223372036854775808 type-range
// CHECK-NEXT: assume le long [[V]], 9223372036854775807 type-range
// CHECK-NEXT: ret [[V]]
long address(int *p) { return (long)p; }

// CHECK-LABEL: core asm_output
// CHECK: slot [[X:[0-9]+]] x : int
// CHECK: store int {{%[0-9]+}}, 0
// CHECK-NEXT: [[A:%[0-9]+]] = slot [[X]]
// CHECK-NEXT: = call unknown<GCCAsmStmt>([[A]])
int asm_output(void) {
  int x = 0;
  __unsafe { __asm__("" : "=r"(x)); }
  return x;
}

// CHECK-LABEL: core written_operand
// CHECK: = mul __size_t
// CHECK: [[K:%[0-9]+]] = load int
// CHECK: [[K1:%[0-9]+]] = add int [[K]], 1
// CHECK-NEXT: store int {{%[0-9]+}}, [[K1]]
// CHECK: [[N:%[0-9]+]] = load int
// CHECK: = call unknown<BinaryOperator>([[K]], [[N]])
unsigned long written_operand(int k, int n) {
  int vl[n];
  return sizeof(*({ (void)(k++ && n); &vl; })); // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}}
}

// CHECK-LABEL: core pure_operands
// CHECK: = mul __size_t
// CHECK: [[K:%[0-9]+]] = load int
// CHECK: [[N:%[0-9]+]] = load int
// CHECK: [[KT:%[0-9]+]] = ne int [[K]], 0
// CHECK-NEXT: [[NT:%[0-9]+]] = ne int [[N]], 0
// CHECK-NEXT: = or int [[KT]], [[NT]]
// CHECK-NOT: unknown
// CHECK: ret
unsigned long pure_operands(int k, int n) {
  int vl[n];
  return sizeof(*({ (void)(k || n); &vl; }));
}

// CHECK-LABEL: core read_of_recovery
// CHECK: [[A:%[0-9]+]] = call unknown<RecoveryExpr>(
// CHECK-NEXT: = call unknown<ImplicitCastExpr>([[A]])
// CHECK-NEXT: ret
void read_of_recovery(int *p) { // expected-note {{pointer 'p' declared here}}
  p++; // expected-error {{pointer arithmetic on single pointer 'p' is out of bounds}}
}

// CHECK-LABEL: core vector_copy
// CHECK: bb0:
// CHECK-NEXT: [[A:%[0-9]+]] = slot 0
// CHECK-NEXT: = call unknown<ParmVarDecl>([[A]], %0)
// CHECK: [[AA:%[0-9]+]] = slot 0
// CHECK-NEXT: [[V:%[0-9]+]] = call unknown<ImplicitCastExpr>([[AA]])
// CHECK-NEXT: [[B:%[0-9]+]] = slot 1
// CHECK-NEXT: = call unknown<ImplicitCastExpr>([[B]], [[V]])
// CHECK: ret
typedef int v4 __attribute__((vector_size(16)));
v4 vector_copy(v4 a) {
  v4 b = a;
  return b;
}
