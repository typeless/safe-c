// A sum of two variables that cannot leave its type is each operand plus the
// other: the sum less one operand lies within the other operand's bounds.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=unproven --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;
typedef unsigned int uint32_t;
typedef unsigned char uint8_t;

int sum_left(int *__counted_by(n) a, size_t n, size_t x, size_t y) {
  if (x > 1000 || y > 1000)
    return 0;
  size_t s = x + y;
  if (s >= n)
    return 0;
  return a[x];
}

int sum_right(int *__counted_by(n) a, size_t n, size_t x, size_t y) {
  if (x > 1000 || y > 1000)
    return 0;
  size_t s = x + y;
  if (s >= n)
    return 0;
  return a[y];
}

int may_wrap(int *__counted_by(n) a, uint32_t n, uint32_t x, uint32_t y) {
  if (y > 0x80000000u)
    return 0;
  uint32_t s = x + y;
  if (s >= n)
    return 0;
  // COMPARE: safe-c-core-sum.c:[[@LINE+1]]:10: error: Safe C cannot prove 'x < n'
  return a[x];
}

int negative(int *__counted_by(n) a, int n, int x, int y) {
  if (x < 0 || x > 1000 || y < -5 || y > 0)
    return 0;
  int s = x + y;
  if (s >= n)
    return 0;
  // COMPARE: safe-c-core-sum.c:[[@LINE+1]]:10: error: Safe C cannot prove 'x < n'
  return a[x];
}

int narrow(int *__counted_by(n) a, int n, uint8_t x, uint8_t y) {
  uint8_t s = x + y;
  if (s >= n)
    return 0;
  // COMPARE: safe-c-core-sum.c:[[@LINE+1]]:10: error: Safe C cannot prove 'x < n'
  return a[x];
}

int sum_below(int *__counted_by(n) a, size_t n, size_t x, size_t y) {
  if (y > 3)
    return 0;
  if (n < 4 || x > n - 4)
    return 0;
  size_t s = x + y;
  return a[s];
}

int sum_below_right(int *__counted_by(n) a, size_t n, size_t x, size_t y) {
  if (x > 3)
    return 0;
  if (n < 4 || y > n - 4)
    return 0;
  size_t s = x + y;
  return a[s];
}
