// The core language's variable length arrays (safe-c-notes/core-language.md): a VLA is a slot whose size is computed where the
// declaration is reached, and a 'sizeof' of a VLA type evaluates its size
// expressions there.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s
// expected-no-diagnostics

// CHECK-LABEL: core vla
// CHECK: slot [[S:[0-9]+]] a : int[n] %[[SZ:[0-9]+]] bytes
// CHECK: assume ge int {{%[0-9]+}}, 1 array-size
// CHECK: %[[SZ]] = mul __size_t
// CHECK: = slot [[S]]
// CHECK-NEXT: [[A:%[0-9]+]] = slot [[S]]
// CHECK: assume bounds([[A]], {{%[0-9]+}}) array-size
int vla(int n) {
  if (n < 1 || n > 8)
    return 0;
  int a[n];
  a[0] = 1;
  return a[0];
}

// CHECK-LABEL: core vla_sizeof
// CHECK: [[N:%[0-9]+]] = add int {{%[0-9]+}}, 1
// CHECK: [[C:%[0-9]+]] = add __size_t [[N]], 0
// CHECK-NEXT: = mul __size_t [[C]], 4
unsigned long vla_sizeof(int n) {
  return sizeof(int[n + 1]);
}

// CHECK-LABEL: core vla_countof
// CHECK: [[N:%[0-9]+]] = add int {{%[0-9]+}}, 1
// CHECK: [[C:%[0-9]+]] = add __size_t [[N]], 0
// CHECK-NEXT: ret [[C]]
unsigned long vla_countof(int n) {
  return _Countof(int[n + 1][2]);
}
