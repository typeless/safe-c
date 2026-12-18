// An equality test gives the loop head its bound as a threshold: a counter
// reset when it reaches a constant stays at or below the constant. A test of
// a comparison's value against 0 gives the comparison's thresholds.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=unproven --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;

int reset_at_seven(const unsigned char *__counted_by(n) p, size_t n) {
  if (n < 8)
    return 0;
  size_t j = 4;
  int s = 0;
  for (size_t i = 0; i < n; i++) {
    s += p[j];
    if (j == 7)
      j = 4;
    else
      j++;
  }
  return s;
}

int reset_past_the_end(const unsigned char *__counted_by(n) p, size_t n) {
  if (n < 8)
    return 0;
  size_t j = 4;
  int s = 0;
  for (size_t i = 0; i < n; i++) {
    // COMPARE: safe-c-core-eq-threshold.c:[[@LINE+1]]:10: error: Safe C cannot prove
    s += p[j];
    if (j == 8)
      j = 4;
    else
      j++;
  }
  return s;
}

int reset_on_the_value(const unsigned char *__counted_by(n) p, size_t n) {
  if (n < 8)
    return 0;
  size_t j = 4;
  int s = 0;
  for (size_t i = 0; i < n; i++) {
    s += p[j];
    if ((j == 7) != 0)
      j = 4;
    else
      j++;
  }
  return s;
}

int reset_expected(const unsigned char *__counted_by(n) p, size_t n) {
  if (n < 8)
    return 0;
  size_t j = 4;
  int s = 0;
  for (size_t i = 0; i < n; i++) {
    s += p[j];
    if (__builtin_expect(j >= 7, 0))
      j = 4;
    else
      j++;
  }
  return s;
}
