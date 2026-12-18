// A register or a name keeps the facts that hold wherever its value is not 0:
// a stored comparison's value has the state with the comparison, and a join
// gives a flag's name the hull of its arms, an arm that sets it to 0 giving
// none. A branch where the value is not 0 adds its facts. A join closes each
// arm's facts with the key's set, and keeps a key only where every arm has it.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=unproven --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;

int set_under_a_test(const unsigned char *__counted_by(n) p, size_t n,
                     const int *__counted_by(m) c, size_t m) {
  int found = 0, s = 0;
  if (n >= 4)
    found = 1;
  for (size_t i = 0; i < m; i++)
    if (found && c[i])
      s += p[3];
  return s;
}

int set_in_a_loop(const unsigned char *__counted_by(n) p, size_t n,
                  const int *__counted_by(m) c, size_t m) {
  int found = 0;
  for (size_t i = 0; i < m; i++)
    if (c[i] && n >= 4)
      found = 1;
  if (found)
    return p[3];
  return 0;
}

int cleared_on_one_branch(const unsigned char *__counted_by(n) p, size_t n,
                          size_t i, int x) {
  int f = (i < n);
  if (x)
    f = 0;
  if (f)
    return p[i];
  return 0;
}

int tested_zero_after_a_join(const unsigned char *__counted_by(n) p, size_t n,
                             int x) {
  int f = 0;
  if (n > 2 && x)
    f = 1;
  if (!f)
    return 0;
  return p[2];
}

int fact_from_the_previous_iteration(const unsigned char *__counted_by(n) p,
                                     size_t n,
                                     const size_t *__counted_by(m) v,
                                     size_t m) {
  int s = 0, f = 0;
  for (size_t i = 0; i < m; i++) {
    size_t k = v[i];
    if (f)
      // COMPARE: safe-c-core-flag-sets.c:[[@LINE+1]]:12: error: Safe C cannot prove
      s += p[k];
    f = (k < n);
  }
  return s;
}

int operand_written_after_the_join(const unsigned char *__counted_by(n) p,
                                   size_t n, size_t i, size_t j, int x) {
  int f = (i < n);
  if (x)
    f = 0;
  i = j;
  if (f)
    // COMPARE: safe-c-core-flag-sets.c:[[@LINE+1]]:12: error: Safe C cannot prove
    return p[i];
  return 0;
}

int set_on_the_other_branch(const unsigned char *__counted_by(n) p, size_t n,
                            int x) {
  int f = 0;
  if (n >= 4)
    f = 0;
  else if (x)
    f = 1;
  if (f)
    // COMPARE: safe-c-core-flag-sets.c:[[@LINE+1]]:12: error: Safe C cannot prove
    return p[3];
  return 0;
}

int set_after_the_bound_widens(const unsigned char *__counted_by(n) p, size_t n,
                               size_t m) {
  int s = 0;
  int found = 0;
  for (size_t j = 0; j < m; j++) {
    if (j == 3) {
      if (n < 4)
        return 0;
      found = 1;
    }
    if (found)
      s += p[3];
  }
  return s;
}

int stored_where_the_test_fails(const unsigned char *__counted_by(n) p,
                                size_t n, size_t i, int c) {
  int s = 0;
  int f = (i < n);
  if (i < n)
    return 0;
  if (c)
    s++;
  if (f)
    return p[i];
  return s;
}

int stored_false_on_its_only_path(const unsigned char *__counted_by(n) p,
                                  size_t n, size_t i) {
  int f = 0;
  if (i >= n)
    f = (i < n);
  if (f)
    return p[i];
  return 0;
}

int bound_closed_from_an_arm_and_the_set(const char *__counted_by(n) p,
                                         size_t n, size_t a, size_t b, int x) {
  int f = (a < b);
  if (x) {
    if (b >= n)
      return 0;
  } else {
    if (a >= n)
      return 0;
  }
  if (!f)
    return 0;
  return p[a];
}

int loop_reentered_by_a_goto(unsigned k) {
  int a[4] = {0};
  unsigned i = 0;
again:
  while (k--) {
    _Invariant(i <= 3);
    a[i] = 1;
    if (k == 5) {
      i = 2;
      goto again;
    }
  }
  return 0;
}
