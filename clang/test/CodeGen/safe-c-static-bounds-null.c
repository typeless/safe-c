// Static bounds: a proven subscript tests its pointer's lower bound for null,
// not the element's address; runtime mode and __unsafe code keep the test on
// the element.
// RUN: %clang_cc1 -triple arm64-apple-macosx -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -fsanitize=null -fsanitize-trap=null \
// RUN:   -O0 -emit-llvm -o - %s | FileCheck %s --check-prefix=STATIC
// RUN: %clang_cc1 -triple arm64-apple-macosx -fsafe-c -fbounds-safety \
// RUN:   -fnullability-safety -fnullability-default=nonnull -include safec.h -fsanitize=null \
// RUN:   -fsanitize-trap=null -O0 -emit-llvm -o - %s | FileCheck %s --check-prefix=RUNTIME

typedef __SIZE_TYPE__ size_t;
struct span { size_t n; int *__counted_by(n) p; };

// STATIC-LABEL: define{{.*}} i32 @load(
// STATIC-NOT: icmp ne ptr %arrayidx, null
// STATIC: icmp ne ptr %wide_ptr.lb, null
// STATIC-NOT: icmp ne ptr %arrayidx, null
// STATIC: ret i32
// RUNTIME-LABEL: define{{.*}} i32 @load(
// RUNTIME: icmp ne ptr %arrayidx, null
int load(const struct span *s, size_t i) {
  if (i >= s->n)
    return 0;
  return s->p[i];
}

// STATIC-LABEL: define{{.*}} void @store(
// STATIC-NOT: icmp ne ptr %arrayidx, null
// STATIC: icmp ne ptr %wide_ptr.lb, null
// STATIC-NOT: icmp ne ptr %arrayidx, null
// STATIC: ret void
// RUNTIME-LABEL: define{{.*}} void @store(
// RUNTIME: icmp ne ptr %arrayidx, null
void store(struct span *s, size_t i, int v) {
  if (i >= s->n)
    return;
  s->p[i] = v;
}

// STATIC-LABEL: define{{.*}} i32 @unproven(
// STATIC: icmp ne ptr %arrayidx, null
// STATIC: ret i32
__unsafe int unproven(const struct span *s, size_t i) {
  return s->p[i];
}
