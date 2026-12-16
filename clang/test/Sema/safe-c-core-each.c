// The core language's struct invariants over array elements
// (safe-c-notes/core-language.md): where the old prover reads an element of
// an array field its struct's _Invariant bounds, the lowering assumes the
// atoms over that element; before such an element is written it assumes them
// of the old value, and after it checks them of the new one. Before a _Take
// of a counted field whose count the invariant names, it assumes the
// invariant; the take loads the pointer, stores null and a zero count, and
// checks the invariant's atoms over that count.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s
// expected-no-diagnostics

struct jpeg {
  int scan_n;
  int order[4];
} _Invariant(0 <= scan_n && scan_n <= 4 && 0 <= order[] && order[] < 4);

int comp[4];

// CHECK-LABEL: core element_read
// CHECK: check bounds([[EA:%[0-9]+]], 4) subscript 'z->order[k]'
// CHECK-NEXT: [[E:%[0-9]+]] = load int [[EA]]
// CHECK-NEXT: assume ge int [[E]], -2147483648 type-range
// CHECK-NEXT: assume le int [[E]], 2147483647 type-range
// CHECK-NEXT: [[A:%[0-9]+]] = le int 0, [[E]]
// CHECK-NEXT: [[AT:%[0-9]+]] = ne int [[A]], 0
// CHECK-NEXT: [[B:%[0-9]+]] = lt int [[E]], 4
// CHECK-NEXT: [[BT:%[0-9]+]] = ne int [[B]], 0
// CHECK-NEXT: [[C:%[0-9]+]] = and int [[AT]], [[BT]]
// CHECK-NEXT: assume ne int [[C]], 0 struct-invariant
int element_read(const struct jpeg *z, int k) {
  if (k < 0 || k >= 4)
    return 0;
  int n = z->order[k];
  return comp[n];
}

struct jpeg shared_jpeg;

// CHECK-LABEL: core global_element_read
// CHECK-NOT: struct-invariant
// CHECK: ret
int global_element_read(void) { return shared_jpeg.order[2]; }

// CHECK-LABEL: core element_write
// CHECK: check bounds([[EA:%[0-9]+]], 4) subscript 'z->order[i]'
// CHECK-NEXT: [[O:%[0-9]+]] = load int [[EA]]
// CHECK: [[A:%[0-9]+]] = le int 0, [[O]]
// CHECK: lt int [[O]], 4
// CHECK: assume ne int {{%[0-9]+}}, 0 struct-invariant
// CHECK-NEXT: store int [[EA]], [[W:%[0-9]+]]
// CHECK-NEXT: [[N:%[0-9]+]] = load int [[EA]]
// CHECK-NOT: havoc
// CHECK: le int 0, [[N]]
// CHECK-NOT: havoc
// CHECK: lt int [[N]], 4
// CHECK-NOT: havoc
// CHECK: check ne int {{%[0-9]+}}, 0 inv-write 'z->order[i] = which'
void element_write(struct jpeg *z, int i, int which) {
  if (i < 0 || i >= 4 || which < 0 || which >= 4)
    return;
  z->order[i] = which;
}

// CHECK-LABEL: core count_write
// CHECK-NOT: havoc
// CHECK: [[S:%[0-9]+]] = load int
// CHECK-NOT: havoc
// CHECK: check ne int {{%[0-9]+}}, 0 inv-write 'z->scan_n = 4'
// CHECK-NOT: havoc
// CHECK: ret
void count_write(struct jpeg *z) { z->scan_n = 4; }

void free(void *_Nullable p) __attribute__((ownership_takes(malloc, 1)));

struct buf {
  char *_Owned _Nullable __counted_by(len) data;
  int len;
} _Invariant(len <= 64);

// CHECK-LABEL: core take
// CHECK: [[B:%[0-9]+]] = load struct buf *__single
// CHECK: [[L:%[0-9]+]] = add int * [[B]], 8
// CHECK-NEXT: [[N:%[0-9]+]] = load int [[L]]
// CHECK: le int [[N]], 64
// CHECK: assume ne int {{%[0-9]+}}, 0 struct-invariant
// CHECK-NEXT: [[P:%[0-9]+]] = load char *{{.*}} [[B]]
// CHECK-NEXT: store char *{{.*}} [[B]], 0
// CHECK-NEXT: [[C:%[0-9]+]] = add int * [[B]], 8
// CHECK-NEXT: store int [[C]], 0
// CHECK-NOT: call
// CHECK: [[Z:%[0-9]+]] = load int
// CHECK: le int [[Z]], 64
// CHECK: check ne int {{%[0-9]+}}, 0 inv-write '_Take(b->data)'
// CHECK-NEXT: call free([[P]])
void take(struct buf *b) { free(_Take(b->data)); }
