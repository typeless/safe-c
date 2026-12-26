// An access whose index a remainder by a variable computes is proven in __unsafe
// code with -safe-c-refuse-hard-index too: no run-time check is added there.
// RUN: %clang_cc1 -triple arm64-apple-macosx -emit-llvm -o - -fsafe-c -fsafe-c-bounds=proven \
// RUN:   -fbounds-safety -fnullability-safety -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-refuse-hard-index=true %s | FileCheck %s

// CHECK-LABEL: @proven(
// CHECK-NOT: safec_panic
// CHECK: ret i32
__unsafe int proven(int *__counted_by(n) p, unsigned n, unsigned x) {
  if (!n)
    return 0;
  return p[x % n];
}
// CHECK-LABEL: @unproven(
// CHECK: safec_panic
__unsafe int unproven(int *__counted_by(n) p, unsigned n, unsigned x) {
  return p[x];
}
