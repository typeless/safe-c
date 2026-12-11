// _Where facts the prover cannot prove or must drop, and conditions Safe C
// refuses. Any other error stops the prover, so the second run holds the
// ones Sema reports.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s -DSEMA

#ifndef SEMA
int fact_not_shown(const unsigned char *__counted_by(n) p, unsigned long n) {
  _Where(n >= 4); // expected-error {{Safe C cannot prove 'n >= 4' here}}
  return p[3]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int flag_set_again_without_the_fact(const unsigned char *__counted_by(n) p,
                                    unsigned long n, const int *__counted_by(m) c,
                                    unsigned long m) {
  int found = 0, s = 0;
  if (n >= 4)
    found = 1;
  _Where(!found || n >= 4);
  for (unsigned long i = 0; i < m; i++) {
    if (c[i])
      found = 1;
    if (found)
      s += p[3]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  }
  return s;
}

int fact_outlives_its_variable(const unsigned char *__counted_by(n) p,
                               unsigned long n, unsigned long i) {
  int found = 0;
  if (i < n)
    found = 1;
  _Where(!found || i < n);
  i++;
  if (found)
    return p[i]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int comparison_flag_reads_too_far(const unsigned char *__counted_by(n) p,
                                  unsigned long n) {
  int s = 0;
  for (unsigned long i = 0; i < n; i++) {
    int f = (i + 1 < n);
    if (f)
      s += p[i + 2]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  }
  return s;
}

int comparison_flag_outlives_its_operand(const unsigned char *__counted_by(n) p,
                                         unsigned long n, unsigned long i) {
  int f = (i < n);
  i++;
  if (f)
    return p[i]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int bound_one_too_wide(const unsigned char *__counted_by(n) p, unsigned long n) {
  if (n < 8)
    return 0;
  unsigned long j = 4;
  _Where(j >= 4 && j <= 8);
  int s = 0;
  for (unsigned long i = 0; i < n; i++) {
    s += p[j]; // expected-error {{Safe C cannot prove}} expected-note {{}}
    if (j == 8)
      j = 4;
    else
      j++;
  }
  return s;
}

void set_through(unsigned long *v);

int fact_on_a_variable_whose_address_is_taken(const unsigned char *__counted_by(n) p,
                                              unsigned long n) {
  unsigned long k = n;
  set_through(&k);
  _Where(k <= n); // expected-error {{'k' is named in _Where, but its address is taken}}
  return 0;
}

int flag_rewritten_after_the_fact(const unsigned char *__counted_by(n) p,
                                  unsigned long n, int c) {
  int found = 0;
  if (n >= 4)
    found = 1;
  _Where(!found || n >= 4);
  found = (c > 0);
  if (found)
    return p[3]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int flag_shown_zero(const unsigned char *__counted_by(n) p, unsigned long n) {
  int found = 0;
  if (n >= 4)
    found = 1;
  _Where(!found || n >= 4);
  if (found == 0)
    return p[3]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int fact_from_the_previous_iteration(const unsigned char *__counted_by(n) p,
                                     unsigned long n, const unsigned long *__counted_by(m) v,
                                      unsigned long m) {
  int s = 0, f = 0;
  for (unsigned long i = 0; i < m; i++) {
    unsigned long k = v[i];
    if (f)
      s += p[k]; // expected-error {{Safe C cannot prove}} expected-note {{}}
    f = (k < n);
  }
  return s;
}

int known_gap_fact_stated_again_in_a_loop(const unsigned char *__counted_by(n) p,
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
    return p[3]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int volatile_flag_holds_nothing(const unsigned char *__counted_by(n) p,
                                unsigned long n, unsigned long i) {
  volatile int f = (i < n);
  if (f)
    return p[i]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int assume_is_not_a_fact(void) {
  int x[2] = {1};
  volatile int i = 9;
  int j = i;
  __attribute__((assume(j < 2))); // expected-error {{'assume' can switch off Safe C's checks}}
  return x[j]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
#else
int g;

void forms(const unsigned char *__counted_by(n) p, unsigned long n, int a) {
  _Where(p[0] > 1);  // expected-error {{a _Where condition compares integer locals and parameters}}
  _Where(a || n > 1); // expected-error {{a _Where condition compares integer locals and parameters}}
  _Where(g > 0);     // expected-error {{a _Where condition compares integer locals and parameters}}
  _Where(n++ > 0);   // expected-error {{a _Where condition compares integer locals and parameters}}
}
#endif
