// Facts the code makes with a test or a write, carried past joins and loop
// heads with no annotation. Nothing is reported.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s
// expected-no-diagnostics

int flag_before_a_loop(const unsigned char *__counted_by(n) p, unsigned long n,
                       const int *__counted_by(m) c, unsigned long m) {
  int found = 0, s = 0;
  if (n >= 4)
    found = 1;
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
  for (unsigned long i = 0; i < m; i++)
    s++;
  if (found != 0)
    s += p[3];
  return s;
}

int flag_set_before_and_in_a_loop(const unsigned char *__counted_by(n) p,
                                  unsigned long n, const int *__counted_by(m) c,
                                  unsigned long m) {
  int found = 0;
  for (unsigned long i = 0; i < m; i++)
    if (c[i] && n >= 4)
      found = 1;
  if (found)
    return p[3];
  return 0;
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

int fact_shifted_by_a_write(const unsigned char *__counted_by(n) p,
                            unsigned long n, unsigned long i) {
  if (i > 1000)
    return 0;
  int f = (i + 2 < n);
  i += 1;
  if (f)
    return p[i + 1];
  return 0;
}

int bound_from_an_equality_test(const unsigned char *__counted_by(n) p,
                                unsigned long n) {
  if (n < 8)
    return 0;
  unsigned long j = 4;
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

int eight_flags_keep_their_facts(const unsigned char *__counted_by(n) p,
                                 unsigned long n,
                                 const int *__counted_by(m) c,
                                 unsigned long m) {
  int f0 = 0, f1 = 0, f2 = 0, f3 = 0, f4 = 0, f5 = 0, f6 = 0, f7 = 0;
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
  }
  return s;
}

int flag_cleared_on_one_branch(const unsigned char *__counted_by(n) p,
                               unsigned long n, unsigned long i, int x) {
  int f = (i < n);
  if (x)
    f = 0;
  if (f)
    return p[i];
  return 0;
}

int flag_shown_zero_leaves_no_path(const unsigned char *__counted_by(n) p,
                                   unsigned long n, unsigned long i) {
  int f = 0;
  if (f)
    return p[i];
  return 0;
}

int flag_dead_then_written_again(const unsigned char *__counted_by(n) p,
                                 unsigned long n, unsigned long i,
                                 unsigned long j) {
  int s = 0;
  int f = (i < n);
  if (f)
    s += p[i];
  for (unsigned long k = 0; k < n; k++)
    s++;
  f = (j < n);
  if (f)
    s += p[j];
  return s;
}

int dead_flags_leave_room_for_a_ninth(const unsigned char *__counted_by(n) p,
                                      unsigned long n,
                                      const int *__counted_by(m) c,
                                      unsigned long m) {
  int f0 = 0, f1 = 0, f2 = 0, f3 = 0, f4 = 0, f5 = 0, f6 = 0, f7 = 0, f8 = 0;
  int s = 0;
  if (n > 0)
    f0 = 1;
  if (f0)
    s += p[0];
  if (n > 1)
    f1 = 1;
  if (f1)
    s += p[1];
  if (n > 2)
    f2 = 1;
  if (f2)
    s += p[2];
  if (n > 3)
    f3 = 1;
  if (f3)
    s += p[3];
  if (n > 4)
    f4 = 1;
  if (f4)
    s += p[4];
  if (n > 5)
    f5 = 1;
  if (f5)
    s += p[5];
  if (n > 6)
    f6 = 1;
  if (f6)
    s += p[6];
  if (n > 7)
    f7 = 1;
  if (f7)
    s += p[7];
  if (n > 8)
    f8 = 1;
  for (unsigned long i = 0; i < m; i++)
    if (f8 && c[i])
      s += p[8];
  return s;
}
