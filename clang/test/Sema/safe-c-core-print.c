// The core language of safe-c-notes/core-language.md: -safe-c-print-core
// prints each function's lowering, with its slots, blocks, the bounds check on
// 'a[i]' and the return. An integer constant expression lowers to its value.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s
// expected-no-diagnostics

// CHECK-LABEL: core f
// CHECK: slot {{[0-9]+}} a
// CHECK: check bounds
// CHECK: ret
int f(int i) {
  int a[4] = {0, 0, 0, 0};
  if (i < 0 || i >= 4)
    return 0;
  return a[i];
}

// CHECK-LABEL: core folded
// CHECK-NOT: div
// CHECK: ret 6
unsigned long folded(void) { return sizeof(int[6]) / sizeof(int); }
