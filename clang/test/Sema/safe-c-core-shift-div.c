// A quotient and a shift lie in the range their operands' ranges give: x << n
// is x * 2^n, and x / n and x >> n are at most x for x >= 0.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not='compare lost' --implicit-check-not='compare gained' \
// RUN:   --implicit-check-not=error:

int quotient(int *__counted_by(4) p, unsigned n) {
  return n < 8 ? p[n / 2] : 0;
}

int quotient_below(int *__counted_by(n) p, unsigned n, unsigned i, unsigned d) {
  return i < n && d > 0 ? p[i / d] : 0;
}

int shifted_right(int *__counted_by(16) p, unsigned char n) {
  return p[n >> 4];
}

int shifted_below(int *__counted_by(n) p, unsigned n, unsigned i, unsigned d) {
  return i < n ? p[i >> d] : 0;
}

int shifted_left(int *__counted_by(257) p, int flags) {
  return p[2 << (flags & 7)];
}

static int half(int *__counted_by(n / 2) p, int n) { return n; }

int counted_by_quotient(void) {
  int a[4] = {0};
  return half(a, 8);
}

int quotient_past(int *__counted_by(4) p, unsigned n) {
  return n < 9 ? p[n / 2] : 0;
}
// CHECK: [[@LINE-2]]:18: error: Safe C cannot prove

int quotient_negative(int *__counted_by(4) p, int n) {
  return n < 8 ? p[n / 2] : 0;
}
// CHECK: [[@LINE-2]]:18: error: Safe C cannot prove

int shifted_right_past(int *__counted_by(15) p, unsigned char n) {
  return p[n >> 4];
}
// CHECK: [[@LINE-2]]:10: error: Safe C cannot prove

int shifted_right_unknown(int *__counted_by(16) p, unsigned char n, int d) {
  return p[n >> d];
}
// CHECK: [[@LINE-2]]:10: error: Safe C cannot prove

int shifted_left_past(int *__counted_by(256) p, int flags) {
  return p[2 << (flags & 7)];
}
// CHECK: [[@LINE-2]]:10: error: Safe C cannot prove

int shifted_left_wide(int *__counted_by(257) p, unsigned n) {
  return p[2 << n];
}
// CHECK: [[@LINE-2]]:10: error: Safe C cannot prove
