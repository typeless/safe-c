// The core of a segment: a condition on the elements of an array field from
// one index to another, and a call's effect on those alone.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-default=nonnull \
// RUN:   -include safec.h -isystem %S/Inputs -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s

struct heap {
  int len;
  int a[10];
} _Invariant(0 <= len && len <= 9 && 0 <= a[] && a[] <= 9);

void sift(struct heap *s, int n) _Pre(s->a[1 ... s->len] < n)
    _Post(s->a[1 ... s->len] < n) _Writes(s->a[1 ... s->len]);

// CHECK-LABEL: core pre
// CHECK: assume segment(int[10] %{{[0-9]+}}, 1 ... %{{[0-9]+}}) lt %{{[0-9]+}} pre-at-entry
// CHECK: check segment(int[10] %{{[0-9]+}}, 1 ... %{{[0-9]+}}) lt %{{[0-9]+}}
// CHECK: call sift({{.*}}) ! {segment int[10] %{{[0-9]+}}, 1 ... %{{[0-9]+[}]}}
// CHECK: assume segment(int[10] %{{[0-9]+}}, 1 ... %{{[0-9]+}}) lt %{{[0-9]+}} post-after-call
void pre(struct heap *s, int n) _Pre(s->a[1 ... s->len] < n) { sift(s, n); }
