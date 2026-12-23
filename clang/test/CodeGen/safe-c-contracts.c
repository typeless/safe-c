// A function whose accesses are proven only through its _Pre has no bounds
// check: its callers prove the condition instead. The run-time build keeps
// the checks.
// RUN: %clang_cc1 -triple arm64-apple-macosx -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -O0 -emit-llvm -o - %s | FileCheck %s --check-prefix=STATIC
// RUN: %clang_cc1 -triple arm64-apple-macosx -fsafe-c -fbounds-safety \
// RUN:   -fnullability-safety -fnullability-default=nonnull -include safec.h -O0 -emit-llvm -o - %s \
// RUN:   | FileCheck %s --check-prefix=RUNTIME

typedef __SIZE_TYPE__ size_t;
typedef unsigned char uint8_t;

// STATIC-LABEL: define{{.*}} i32 @rd32(
// STATIC-NOT: safec.panic
// STATIC: ret i32
// RUNTIME-LABEL: define{{.*}} i32 @rd32(
// RUNTIME: br i1 {{.*}}, label %safec.panic
// RUNTIME: ret i32
unsigned rd32(const uint8_t *__counted_by(n) p, size_t n, size_t off)
    _Pre(off + 4 <= n) {
  return p[off] + p[off + 1] + p[off + 2] + p[off + 3];
}

// STATIC-LABEL: define{{.*}} i32 @header(
// STATIC-NOT: safec.panic
// STATIC: ret i32
unsigned header(const uint8_t *__counted_by(n) p, size_t n) {
  if (n < 8)
    return 0;
  return rd32(p, n, 4);
}
