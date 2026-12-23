// The size of a variable length array is tested where the array is made: at
// least 1, and small enough that the array's bytes fit an object. A type that
// holds no size over that limit gets the first test alone. The driver turns
// the tests on for Safe C, and no flag turns them off.
// RUN: %clang_cc1 -triple arm64-apple-macosx -fsafe-c -fsafe-c-bounds=proven -fbounds-safety \
// RUN:   -include safec.h -mllvm -safe-c-ownership=false \
// RUN:   -fsanitize=vla-bound -fsanitize-trap=vla-bound -emit-llvm %s -o - \
// RUN:   | FileCheck %s
// RUN: %clang -target arm64-apple-macosx -fsafe-c -fsafe-c-bounds=proven -fno-sanitize=vla-bound \
// RUN:   -### -c %s 2>&1 | FileCheck %s --check-prefix=DRIVER

// DRIVER: "-fsanitize={{[^"]*}}vla-bound
// DRIVER: "-fsanitize-trap={{[^"]*}}vla-bound

typedef __SIZE_TYPE__ size_t;

// CHECK-LABEL: define i32 @first(
// CHECK: [[SOME:%.*]] = icmp ugt i64 [[N:%.*]], 0
// CHECK: [[FITS:%.*]] = icmp ule i64 [[N]], 576460752303423488
// CHECK: [[BOTH:%.*]] = and i1 [[SOME]], [[FITS]]
// CHECK: br i1 [[BOTH]], label %cont, label %safec.panic
// CHECK: alloca i32, i64 [[N]]
int first(size_t n) {
  if (n < 1)
    return 0;
  int a[n];
  a[0] = 1;
  return a[0];
}

// CHECK-LABEL: define i32 @byte(
// CHECK: [[SOME:%.*]] = icmp sgt i32 {{%.*}}, 0
// CHECK-NEXT: br i1 [[SOME]], label %cont, label %safec.panic
int byte(int n) {
  if (n < 1)
    return 0;
  char a[n];
  a[0] = 1;
  return a[0];
}
