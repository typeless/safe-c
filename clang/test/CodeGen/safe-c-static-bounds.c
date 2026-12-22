// Static bounds: a proven access has no check; -fsafe-c-bounds=runtime keeps
// the check; an obligation Sema did not record stops code generation instead
// of being dropped (-safe-c-bounds-drop-proofs forces one).
// RUN: %clang_cc1 -triple arm64-apple-macosx -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -O0 -emit-llvm -o - %s | FileCheck %s --check-prefix=STATIC
// RUN: %clang_cc1 -triple arm64-apple-macosx -fsafe-c -fsafe-c-bounds=runtime -fbounds-safety \
// RUN:   -fnullability-safety -fnullability-default=nonnull -include safec.h -O0 -emit-llvm -o - %s \
// RUN:   | FileCheck %s --check-prefix=RUNTIME
// RUN: not %clang_cc1 -triple arm64-apple-macosx -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -mllvm -safe-c-core-report -mllvm -safe-c-bounds-drop-proofs=true \
// RUN:   -emit-llvm -o /dev/null %s 2>&1 | FileCheck %s --check-prefix=BACKSTOP

typedef __SIZE_TYPE__ size_t;

// STATIC-LABEL: define{{.*}} i32 @sum(
// STATIC-NOT: llvm.ubsantrap
// STATIC-NOT: trap
// STATIC: ret i32
// RUNTIME-LABEL: define{{.*}} i32 @sum(
// RUNTIME: trap
// BACKSTOP: error: unproven bounds check reached code generation; this is a compiler bug, please report it
int sum(const int *__counted_by(n) p, size_t n) {
  int s = 0;
  for (size_t k = 0; k < n; ++k)
    s += p[k];
  return s;
}

// STATIC-LABEL: define{{.*}} i32 @local(
// STATIC-NOT: trap
// STATIC: ret i32
// RUNTIME-LABEL: define{{.*}} i32 @local(
// RUNTIME: trap
int local(int i) {
  int a[10] = {0};
  if (i < 0 || i >= 10)
    return -1;
  return a[i];
}
