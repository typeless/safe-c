// A count computed from arguments ('qsort(void *__sized_by(nel * width), ...)')
// is checked against the bounds after it is computed: if 'nel * width' wraps, a
// tiny product passes and the callee is told the real nel. Safe C traps when a
// '*' or '+' in the count overflows. So does a return: the prover relies on
// that trap for the count of what a function in the same file returns.
// RUN: %clang_cc1 -mllvm -safec-panic-messages=false -triple arm64-apple-macosx -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -O0 -emit-llvm -o - %s | FileCheck %s
typedef __SIZE_TYPE__ size_t;
void sort(void *__sized_by(nel * width) base, size_t nel, size_t width);
struct e { char x[16]; };
void f(size_t n) {
  struct e t[200] = {0};
  sort(t, n, sizeof t[0]);
}
// CHECK-LABEL: define {{.*}}@f(
// CHECK: call { i64, i1 } @llvm.umul.with.overflow.i64(
// CHECK: call void @llvm.ubsantrap
// CHECK: call void @sort(

const char *_Nullable __sized_by_or_null(a *b) product(const char *__counted_by(n) s, size_t n, unsigned a, unsigned b) {
  return s;
}
// CHECK-LABEL: define {{.*}}@product(
// CHECK: call { i32, i1 } @llvm.umul.with.overflow.i32(
// CHECK: call void @llvm.ubsantrap
// CHECK: ret ptr
