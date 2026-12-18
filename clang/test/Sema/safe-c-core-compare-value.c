// A branch on a comparison's value, 1 where it holds and 0 where not, keeps the
// comparison on the edge where the value is not 0 and its negation where it is
// 0, while the comparison's operands are unchanged in the block, and through a
// conversion of the value.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=unproven --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;

int tested_not_zero(const unsigned char *__counted_by(n) p, size_t n, size_t i) {
  if ((i < n) != 0)
    return p[i];
  return 0;
}

int tested_zero(const unsigned char *__counted_by(n) p, size_t n, size_t i) {
  if ((i >= n) == 0)
    return p[i];
  return 0;
}

int flag(const unsigned char *__counted_by(n) p, size_t n, size_t i) {
  int f = (i < n);
  if (f)
    return p[i];
  return 0;
}

int flag_after_a_check(const unsigned char *__counted_by(n) p, size_t n) {
  int s = 0;
  for (size_t i = 0; i < n; i++) {
    int f = (i + 1 < n);
    s += p[i];
    if (f)
      s += p[i + 1];
  }
  return s;
}

int flag_negated(const unsigned char *__counted_by(n) p, size_t n, size_t i) {
  int f = (i >= n);
  if (!f)
    // COMPARE: safe-c-core-compare-value.c:[[@LINE+2]]:12: error: Safe C cannot prove
    // COMPARE: compare gained subscript {{.*}}safe-c-core-compare-value.c:[[@LINE+1]]:12 'p[i]'
    return p[i];
  return 0;
}

int not_not(const unsigned char *__counted_by(n) p, size_t n, size_t i) {
  if (!!(i < n))
    return p[i];
  return 0;
}

int truth_value(const unsigned char *__counted_by(n) p, size_t n, size_t i) {
  _Bool ok = i < n;
  if (ok)
    return p[i];
  return 0;
}

int expected(const unsigned char *__counted_by(n) p, size_t n, size_t i) {
  if (__builtin_expect(i < n, 1))
    return p[i];
  return 0;
}

int converted_flag(const unsigned char *__counted_by(n) p, size_t n, size_t i) {
  long f = i < n;
  if (f)
    return p[i];
  return 0;
}

int operand_written(const unsigned char *__counted_by(n) p, size_t n, size_t i,
                    size_t j) {
  int f = (i < n);
  i = j;
  if (f)
    // COMPARE: safe-c-core-compare-value.c:[[@LINE+1]]:12: error: Safe C cannot prove
    return p[i];
  return 0;
}

int operand_stepped(const unsigned char *__counted_by(n) p, size_t n,
                    size_t i) {
  int f = (i < n);
  i += 1;
  if (f)
    // COMPARE: safe-c-core-compare-value.c:[[@LINE+1]]:12: error: Safe C cannot prove
    return p[i];
  return 0;
}

int derived_operand_written(const unsigned char *__counted_by(n) p, size_t n,
                            size_t i, size_t j) {
  int f = (i + 1 < n);
  i = j;
  if (f)
    // COMPARE: safe-c-core-compare-value.c:[[@LINE+1]]:12: error: Safe C cannot prove
    return p[i + 1];
  return 0;
}

int wrong_edge(const unsigned char *__counted_by(n) p, size_t n, size_t i) {
  int f = (i < n);
  if (f)
    return 0;
  // COMPARE: safe-c-core-compare-value.c:[[@LINE+1]]:10: error: Safe C cannot prove
  return p[i];
}
