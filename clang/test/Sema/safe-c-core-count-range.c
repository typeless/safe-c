// A count source bounds its count: at least 0, and at most 2^61 bytes'
// worth of elements, the old prover's premise for a counted parameter.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s

typedef __SIZE_TYPE__ size_t;

// CHECK-LABEL: core count_range_bytes
// CHECK: assume le size_t 0, %1 count
// CHECK-NEXT: assume le size_t %1, 2305843009213693952 count
// CHECK-NEXT: [[B:%[0-9]+]] = mul __size_t %1, 1
// CHECK-NEXT: assume bounds(%0, [[B]]) count
char count_range_bytes(char *__counted_by(n) p, size_t n) {
  return 0;
}

// CHECK-LABEL: core count_range_elements
// CHECK: assume le long 0, %1 count
// CHECK-NEXT: assume le long %1, 576460752303423488 count
int count_range_elements(int *__counted_by(n) p, long n) {
  return 0;
}

// CHECK-LABEL: core count_range_sized
// CHECK: assume le size_t 0, %1 count
// CHECK-NEXT: assume le size_t %1, 2305843009213693952 count
char count_range_sized(char *__sized_by(n) p, size_t n) {
  return 0;
}

// CHECK-LABEL: core count_range_narrow
// CHECK: assume le int 0, %1 count
// CHECK-NOT: count
// CHECK: assume bounds(%0,
int count_range_narrow(int *__counted_by(n) p, int n) {
  return 0;
}

struct buffer {
  long len;
  int *__counted_by(len) data;
};

// CHECK-LABEL: core count_range_field
// CHECK: assume le long 0, [[N:%[0-9]+]] count
// CHECK-NEXT: assume le long [[N]], 576460752303423488 count
// CHECK: assume bounds({{%[0-9]+}}, {{%[0-9]+}}) count
int count_range_field(struct buffer *b) {
  int *p = b->data;
  return 0;
}

struct or_null_vec {
  size_t cap;
  int *_Nullable __counted_by(cap) p;
};

// CHECK-LABEL: core count_range_or_null
// CHECK: assume le_or_null([[P:%[0-9]+]]) 0, [[N:%[0-9]+]] count
// CHECK-NEXT: assume le_or_null([[P]]) [[N]], 576460752303423488 count
int count_range_or_null(struct or_null_vec *v) {
  if (!v->p || v->cap == 0)
    return 0;
  return v->p[0];
}
