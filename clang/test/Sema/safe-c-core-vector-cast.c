// A cast between vectors of one size keeps the bits and no bound.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

typedef int v4 __attribute__((vector_size(16)));
typedef float f4 __attribute__((vector_size(16)));

int round_trip(v4 v) {
  f4 f = (f4)v;
  v4 w = (v4)f;
  return w[1];
}

int lane_as_index(v4 v, int i) {
  int a[4] = {0};
  f4 f = (f4)v;
  v4 w = (v4)f;
  // CHECK: :[[@LINE+2]]:{{[0-9]+}}: error: the lane index of a vector is not checked; use a constant, or store the vector into an array first
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= w[i & 3] && w[i & 3] < 4' for 'a[w[i & 3]]' ('a' holds 4 elements)
  return a[w[i & 3]];
}
