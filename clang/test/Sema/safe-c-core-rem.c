// A remainder by a divisor of at least 1 is below the divisor, and lies in
// [0, x] where the dividend x is not negative.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=unproven --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;

int slot_of_hash(const int *__counted_by(cap) p, size_t cap, size_t h) {
  if (cap == 0)
    return 0;
  size_t i = h % cap;
  return p[i];
}

int probe(const int *__counted_by(cap) p, size_t cap, unsigned h) {
  if (cap == 0)
    return -1;
  size_t i = h % cap;
  for (size_t n = 0; n < cap; n++) {
    if (p[i] == 0)
      return (int)i;
    i = (i + 1) % cap;
  }
  return -1;
}

int fixed_divisor(unsigned h) {
  int a[8] = {0};
  return a[h % 8];
}

int below_the_dividend(size_t i, size_t y) {
  int a[8] = {0};
  if (i >= 8 || y == 0)
    return 0;
  return a[i % y];
}

int divisor_may_be_zero(const int *__counted_by(cap) p, size_t cap, size_t h) {
  // COMPARE: safe-c-core-rem.c:[[@LINE+1]]:10: error: Safe C cannot prove
  return p[h % cap];
}

int dividend_may_be_negative(const int *__counted_by(n) p, int n, int x) {
  if (n <= 0)
    return 0;
  // COMPARE: safe-c-core-rem.c:[[@LINE+1]]:10: error: Safe C cannot prove
  return p[x % n];
}
