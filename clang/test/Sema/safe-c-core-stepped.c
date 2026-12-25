// A pointer or an index that steps by a multiple of what a counter steps by stays that multiple of the counter, and a
// quotient times its divisor is at most what was divided.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

typedef __SIZE_TYPE__ size_t;

void columns(void) {
  int val[64];
  int *__indexable v = val;
  for (int i = 0; i < 8; i++) {
    v[0] = 0;
    v[7] = 1;
    v += 8;
  }
}

void columns_past(void) {
  int val[63];
  int *__indexable v = val;
  for (int i = 0; i < 8; i++) {
    v[0] = 0;
    v[7] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
    v += 8;
  }
}

void columns_one_more(void) {
  int val[64];
  int *__indexable v = val;
  for (int i = 0; i <= 8; i++) {
    v[7] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
    v += 8;
  }
}

void pairs(char *__counted_by(n) q, size_t n, size_t m) {
  if (m > 1000 || n < 2 * m)
    return;
  size_t k = 0;
  for (size_t i = 0; i < m; i++) {
    q[k] = 0;
    q[k + 1] = 0;
    k += 2;
  }
}

void pairs_past(char *__counted_by(n) q, size_t n, size_t m) {
  if (m > 1000 || n < 2 * m)
    return;
  size_t k = 0;
  for (size_t i = 0; i < m; i++) {
    q[k + 2] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
    k += 2;
  }
}

void pairs_offset(char *__counted_by(n) q, size_t n, size_t m) {
  if (m > 1000 || n < 2 * m)
    return;
  size_t k = 1;
  for (size_t i = 0; i < m; i++) {
    q[k] = 0;
    q[k + 1] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
    k += 2;
  }
}

void uneven(char *__counted_by(n) q, size_t n, size_t m, int odd) {
  if (m > 1000 || n < 2 * m)
    return;
  size_t k = 0;
  for (size_t i = 0; i < m; i++) {
    q[k + 1] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
    k += odd ? 3 : 2;
  }
}

void half(char *__counted_by(n) q, size_t n, size_t i) {
  if (i < n / 2)
    q[2 * i + 1] = 0;
}

void half_past(char *__counted_by(n) q, size_t n, size_t i) {
  if (i < n / 2)
    q[2 * i + 2] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void half_up(char *__counted_by(n) q, size_t n, size_t i) {
  if (i <= n / 2)
    q[2 * i] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void half_shift(char *__counted_by(n) q, size_t n, size_t i) {
  if (i < n >> 1)
    q[2 * i + 1] = 0;
}

void half_loop(char *__counted_by(n) q, size_t n) {
  char *__indexable p = q;
  for (size_t i = 0; i < n / 2; i++) {
    p[0] = 0;
    p[1] = 0;
    p += 2;
  }
}

void half_signed(char *__counted_by(n) q, int n, int i) {
  if (n >= 0 && i >= 0 && i < n / 2)
    q[2 * i + 1] = 0;
}

void falling(int *__counted_by(4 * n) q, int n) {
  if (n < 0 || n > 1000)
    return;
  int *__indexable p = q;
  for (int i = n - 1; i >= 0; i--) {
    p[0] = 0;
    p[3] = 0;
    p += 4;
  }
}

void falling_from_n(int *__counted_by(4 * n) q, int n) {
  if (n < 0 || n > 1000)
    return;
  int *__indexable p = q;
  for (int i = n; i > 0; i--) {
    p[3] = 0;
    p += 4;
  }
}

void falling_past(int *__counted_by(4 * n) q, int n) {
  if (n < 0 || n > 1000)
    return;
  int *__indexable p = q;
  for (int i = n; i > 0; i--) {
    p[4] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
    p += 4;
  }
}

void falling_one_more(int *__counted_by(4 * n) q, int n) {
  if (n < 0 || n > 1000)
    return;
  int *__indexable p = q;
  for (int i = n; i >= 0; i--) {
    p[0] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
    p += 4;
  }
}

void falling_two_rates(char *__counted_by(4 * n) d, const char *__counted_by(3 * n) s, int n) {
  if (n < 0 || n > 1000)
    return;
  char *__indexable p = d;
  const char *__indexable q = s;
  for (int i = n - 1; i >= 0; --i, p += 4, q += 3) {
    p[0] = q[0];
    p[3] = q[2];
  }
}

void falling_wrong_rate(char *__counted_by(3 * n) d, int n) {
  if (n < 0 || n > 1000)
    return;
  char *__indexable p = d;
  for (int i = n - 1; i >= 0; --i, p += 4)
    p[0] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void checked_before(char *__indexable out, unsigned n) {
  char *__indexable p = out;
  if (__ptr_upper_bound(p) - p < (long)n * 4)
    return;
  for (unsigned i = 0; i < n; ++i) {
    p[0] = 0;
    p[3] = 0;
    p += 4;
  }
}

void checked_short(char *__indexable out, unsigned n) {
  char *__indexable p = out;
  if (__ptr_upper_bound(p) - p < (long)n * 3)
    return;
  for (unsigned i = 0; i < n; ++i) {
    p[3] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
    p += 4;
  }
}

void count_down(int *__counted_by(n) q, size_t n) {
  int *__indexable p = q;
  size_t i = n;
  while (i--)
    *p++ = 0;
}

void count_down_past(int *__counted_by(n) q, size_t n) {
  int *__indexable p = q;
  size_t i = n;
  do
    *p++ = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
  while (i--);
}

void count_down_unrolled(int *__counted_by(n) q, size_t n) {
  int *__indexable p = q;
  size_t i = n;
  while (i >= 4) {
    p[0] = p[3] = 0;
    p += 4;
    i -= 4;
  }
  while (i) {
    *p++ = 0;
    i--;
  }
}

void count_down_unrolled_past(int *__counted_by(n) q, size_t n) {
  int *__indexable p = q;
  size_t i = n;
  while (i >= 3) {
    p[3] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
    p += 4; // expected-error {{below its start}}
    i -= 4;
  }
}

void bounded_twice(int *__counted_by(4) a) {
  unsigned d = 0;
  int tries = 0;
  for (long j = 1; j < 3 && ++tries < 60; j += 3)
    d += 3;
  if (d > 4)
    a[d] = 1;
  if (d > 3)
    a[d] = 1;
  if (d > 2)
    a[d + 1] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

int other_counters(const char *__counted_by(n) in, int n) {
  char a[200];
  int lines = 0, words = 0, tabs = 0;
  for (int j = 0, k = 0; j < 100 && j < n; j += 2, k += 4) {
    a[k] = in[j];
    lines++;
    words++;
    tabs++;
  }
  return lines + words + tabs;
}

void compared_counters(int n, int m) {
  char a[200];
  for (int j = 0, k = 0, c = 0, d = 0; c < n && d < m && j < 100; j += 2, k += 4, c++, d++)
    a[k] = 0;
}
