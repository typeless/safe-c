// The core language's volatile and atomic accesses
// (safe-c-notes/core-language.md): a read is a havoc value,
// an atomic store or read-modify-write is a call of 'unknown' with the
// pointer among its arguments.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s
// expected-no-diagnostics

// CHECK-LABEL: core vol
// CHECK: [[H:%[0-9]+]] = havoc int
// CHECK-NOT: load int
// CHECK: ret [[H]]
int vol(volatile int *p) { return *p; }

// CHECK-LABEL: core atomic_read
// CHECK: = havoc _Atomic(int)
// CHECK-NOT: load
// CHECK: ret
int atomic_read(_Atomic int *p) { return *p; }

// CHECK-LABEL: core atomic_store
// CHECK: [[P:%[0-9]+]] = load _Atomic(int) *__single
// CHECK-NEXT: = call unknown<AtomicExpr>([[P]], 5, 9)
void atomic_store(_Atomic int *p) { __c11_atomic_store(p, 9, 5); }

// CHECK-LABEL: core atomic_increment
// CHECK: [[P:%[0-9]+]] = load _Atomic(int) *__single
// CHECK-NEXT: = call unknown<UnaryOperator>([[P]])
void atomic_increment(_Atomic int *p) { (*p)++; }
