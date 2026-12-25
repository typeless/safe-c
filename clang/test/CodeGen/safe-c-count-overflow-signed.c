// A signed count is compared twice, with 0 and with the bounds, and a call may
// return a struct: the '*' and '+' of the count are checked all the same. An
// argument may wrap.
// RUN: %clang_cc1 -mllvm -safec-panic-messages=false -triple arm64-apple-macosx -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -O0 -emit-llvm -o - %s | FileCheck %s
struct pair { long a, b, c; };
void fill(char *__counted_by(h * w) p, int h, int w);
struct pair both(char *__counted_by(h * w) p, unsigned h, unsigned w);
void one(char *__counted_by(n) p, int n);
void signed_count(int h, int w) {
  char t[200] = {0};
  fill(t, h, w);
}
// CHECK-LABEL: define {{.*}}@signed_count(
// CHECK: call { i32, i1 } @llvm.smul.with.overflow.i32(
// CHECK: call void @llvm.ubsantrap
// CHECK: call void @fill(
void returns_struct(unsigned h, unsigned w) {
  char t[200] = {0};
  struct pair p = both(t, h, w);
}
// CHECK-LABEL: define {{.*}}@returns_struct(
// CHECK: call { i32, i1 } @llvm.umul.with.overflow.i32(
// CHECK: call void @both(
void argument(int h, int w) {
  char t[200] = {0};
  one(t, h * w);
}
// CHECK-LABEL: define {{.*}}@argument(
// CHECK-NOT: with.overflow
// CHECK: call void @one(
