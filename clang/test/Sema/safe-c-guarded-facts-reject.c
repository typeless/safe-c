// Facts the code does not make, or a write breaks: each access stays unproven.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s

int flag_set_in_a_loop_without_the_test(const unsigned char *__counted_by(n) p,
                                        unsigned long n, const int *__counted_by(m) c,
                                        unsigned long m) {
  int found = 0, s = 0;
  if (n >= 4)
    found = 1;
  for (unsigned long i = 0; i < m; i++) {
    if (c[i])
      found = 1;
    if (found)
      s += p[3]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  }
  return s;
}

int flag_shown_zero(const unsigned char *__counted_by(n) p, unsigned long n) {
  int found = 0;
  if (n >= 4)
    found = 1;
  if (found == 0)
    return p[3]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int flag_rewritten_from_an_unknown(const unsigned char *__counted_by(n) p,
                                   unsigned long n, int c) {
  int found = 0;
  if (n >= 4)
    found = 1;
  found = (c > 0);
  if (found)
    return p[3]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int flag_rewritten_by_a_read(const unsigned char *__counted_by(n) p,
                             unsigned long n, const int *__counted_by(m) c,
                             unsigned long m) {
  int found = 0;
  if (n >= 4)
    found = 1;
  for (unsigned long i = 0; i < m; i++)
    found = (c[i] != 0);
  if (found)
    return p[3]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int fact_shifted_one_too_far(const unsigned char *__counted_by(n) p,
                             unsigned long n, unsigned long i) {
  if (i > 1000)
    return 0;
  int f = (i + 1 < n);
  i += 1;
  if (f)
    return p[i + 1]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int fact_outlives_its_operand(const unsigned char *__counted_by(n) p,
                              unsigned long n, unsigned long i) {
  int f = (i < n);
  i++;
  if (f)
    return p[i]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int fact_lost_to_an_unknown_write(const unsigned char *__counted_by(n) p,
                                  unsigned long n, unsigned long i,
                                  const unsigned long *__counted_by(m) v,
                                  unsigned long m) {
  if (m < 1)
    return 0;
  int f = (i < n);
  i = v[0];
  if (f)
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

int bound_one_too_wide(const unsigned char *__counted_by(n) p, unsigned long n) {
  if (n < 8)
    return 0;
  unsigned long j = 4;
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

int volatile_flag_holds_nothing(const unsigned char *__counted_by(n) p,
                                unsigned long n, unsigned long i) {
  volatile int f = (i < n);
  if (f)
    return p[i]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int flag_past_the_cap_keeps_nothing(const unsigned char *__counted_by(n) p,
                                    unsigned long n,
                                    const int *__counted_by(m) c,
                                    unsigned long m) {
  int f0 = 0, f1 = 0, f2 = 0, f3 = 0, f4 = 0, f5 = 0, f6 = 0, f7 = 0, f8 = 0;
  if (n > 0)
    f0 = 1;
  if (n > 1)
    f1 = 1;
  if (n > 2)
    f2 = 1;
  if (n > 3)
    f3 = 1;
  if (n > 4)
    f4 = 1;
  if (n > 5)
    f5 = 1;
  if (n > 6)
    f6 = 1;
  if (n > 7)
    f7 = 1;
  if (n > 8)
    f8 = 1;
  int s = 0;
  for (unsigned long i = 0; i < m; i++) {
    if (f0 && c[i])
      s += p[0];
    if (f1 && c[i])
      s += p[1];
    if (f2 && c[i])
      s += p[2];
    if (f3 && c[i])
      s += p[3];
    if (f4 && c[i])
      s += p[4];
    if (f5 && c[i])
      s += p[5];
    if (f6 && c[i])
      s += p[6];
    if (f7 && c[i])
      s += p[7];
    if (f8 && c[i])
      s += p[8]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  }
  return s;
}

int fact_shifted_without_a_bound_on_i(const unsigned char *__counted_by(n) p,
                                      unsigned long n, unsigned long i) {
  int f = (i + 2 < n);
  i += 1;
  if (f)
    return p[i + 1]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int read_flag(void);

int flag_also_written_from_a_call(const unsigned char *__counted_by(n) p,
                                  unsigned long n, unsigned long i, int x) {
  int ok;
  if (x) {
    ok = read_flag();
    if (!ok)
      return 0;
    return 1;
  }
  ok = (i < n);
  if (ok)
    return p[i]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int flag_set_under_a_test_outlives_its_operand(
    const unsigned char *__counted_by(n) p, unsigned long n, unsigned long i) {
  int found = 0;
  if (i < n)
    found = 1;
  i++;
  if (found)
    return p[i]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int fact_from_the_previous_iteration(const unsigned char *__counted_by(n) p,
                                     unsigned long n,
                                     const unsigned long *__counted_by(m) v,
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

int assume_is_not_a_fact(void) {
  int x[2] = {1};
  volatile int i = 9;
  int j = i;
  __attribute__((assume(j < 2))); // expected-error {{'assume' can switch off Safe C's checks}}
  return x[j]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
