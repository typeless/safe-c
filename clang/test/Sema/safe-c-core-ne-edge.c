// On the edge where two integers differ, an order between them that the state
// already proves is strict: 'n != 0' with n unsigned is 'n >= 1'.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=unproven --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;

int last(int *__counted_by(n) a, size_t n) {
  if (n == 0)
    return 0;
  return a[n - 1];
}

int below(int *__counted_by(n) a, size_t n, size_t i) {
  if (i > n)
    return 0;
  if (i != n)
    return a[i];
  return 0;
}

int signed_last(int *__counted_by(n) a, int n, int x) {
  if (x == 0)
    return 0;
  // COMPARE: safe-c-core-ne-edge.c:[[@LINE+1]]:10: error: Safe C cannot prove
  return a[x - 1];
}

int two_above(int *__counted_by(n) a, size_t n, size_t i) {
  if (i > n + 1)
    return 0;
  if (i != n)
    // COMPARE: safe-c-core-ne-edge.c:[[@LINE+1]]:12: error: Safe C cannot prove 'i < n'
    return a[i];
  return 0;
}
