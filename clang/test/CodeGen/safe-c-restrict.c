// Safe C checks a 'restrict' parameter against the other arguments of a call,
// not against the globals the callee names, so it is not 'noalias'.
// RUN: %clang_cc1 -triple arm64-apple-macosx -fsafe-c -fsafe-c-bounds=proven -fbounds-safety \
// RUN:   -fnullability-safety -fnullability-default=nonnull -include safec.h \
// RUN:   -O0 -emit-llvm -o - %s | FileCheck %s
// RUN: %clang_cc1 -triple arm64-apple-macosx -O0 -emit-llvm -o - %s \
// RUN:   | FileCheck %s --check-prefix=C

static int g;
// CHECK: define internal i32 @writes(ptr noundef %
// C: define internal i32 @writes(ptr noalias noundef %
static int writes(int *restrict p) {
  *p = 1;
  g = 2;
  return *p;
}
int calls(void) { return writes(&g); }
