// _Where states a fact where it is written; the prover proves it there and
// carries it past joins and loop heads. Nothing is reported.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s
// expected-no-diagnostics

int flag_before_a_loop(const unsigned char *__counted_by(n) p, unsigned long n,
                       const int *__counted_by(m) c, unsigned long m) {
  int found = 0, s = 0;
  if (n >= 4)
    found = 1;
  _Where(!found || n >= 4);
  for (unsigned long i = 0; i < m; i++)
    if (found && c[i])
      s += p[3];
  return s;
}

int flag_tested_after_a_loop(const unsigned char *__counted_by(n) p,
                             unsigned long n, unsigned long m) {
  int found = 0, s = 0;
  if (n >= 4)
    found = 1;
  _Where(!found || n >= 4);
  for (unsigned long i = 0; i < m; i++)
    s++;
  if (found != 0)
    s += p[3];
  return s;
}

int comparison_flag_in_a_loop(const unsigned char *__counted_by(n) p,
                              unsigned long n) {
  int s = 0;
  for (unsigned long i = 0; i < n; i++) {
    int f = (i + 1 < n);
    s += p[i];
    if (f)
      s += p[i + 1];
  }
  return s;
}

int bound_without_a_threshold(const unsigned char *__counted_by(n) p,
                              unsigned long n) {
  if (n < 8)
    return 0;
  unsigned long j = 4;
  _Where(j >= 4 && j <= 7);
  int s = 0;
  for (unsigned long i = 0; i < n; i++) {
    s += p[j];
    if (j == 7)
      j = 4;
    else
      j++;
  }
  return s;
}

int fact_proven_from_a_check(const unsigned char *__counted_by(n) p,
                             unsigned long n) {
  if (n < 2)
    return 0;
  _Where(n >= 2);
  return p[1];
}

int fact_stated_again_in_a_loop(const unsigned char *__counted_by(n) p,
                                unsigned long n,
                                const int *__counted_by(m) c,
                                unsigned long m) {
  int found = 0;
  _Where(!found || n >= 4);
  for (unsigned long i = 0; i < m; i++)
    if (c[i] && n >= 4) {
      found = 1;
      _Where(!found || n >= 4);
    }
  if (found)
    return p[3];
  return 0;
}
