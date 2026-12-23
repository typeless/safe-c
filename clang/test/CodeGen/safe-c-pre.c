// RUN: %clang_cc1 -triple x86_64-linux-gnu -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -O2 -emit-llvm %s -o - | FileCheck %s
// RUN: %clang_cc1 -triple x86_64-linux-gnu -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -O2 -emit-llvm %s -o - -DWEAKER | FileCheck --check-prefix=WEAKER %s

// The condition is in the name the linker matches, so a caller in another file
// cannot have proven a different one.
// CHECK: @__safec_type_differs_or_defined_without_safe_c.get.4F87E05709EC6D04 =
// WEAKER-NOT: get.4F87E05709EC6D04
// WEAKER: @__safec_type_differs_or_defined_without_safe_c.get.{{[0-9A-F]+}} =
// WEAKER-NOT: get.4F87E05709EC6D04
// CHECK-LABEL: define{{.*}} i32 @get(
// CHECK-NOT: br i1
// CHECK-NOT: panic
// CHECK: ret i32
// WEAKER-LABEL: define{{.*}} i32 @get(
#ifdef WEAKER
#define LOW 1
#else
#define LOW 0
#endif
__bounds_proven int get(const int *__counted_by(n) p, int n, int i)
    _Pre(LOW <= i && i < n) {
  return p[i];
}
