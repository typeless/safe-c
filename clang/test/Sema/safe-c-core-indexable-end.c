// An '__indexable' pointer may start past its upper bound, so that the size it carries is negative, and a step may
// not be so large that its bytes wrap around to an address below the start.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

typedef __SIZE_TYPE__ size_t;

void size_wraps(unsigned char *__indexable p) {
  if ((size_t)(__ptr_upper_bound(p) - p) < 4)
    return;
  p[3] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void size_compared(unsigned char *__indexable p) {
  if (__ptr_upper_bound(p) - p < 4)
    return;
  p[3] = 1;
}

void end_compared(unsigned char *__indexable p) {
  if (p > __ptr_upper_bound(p) || (size_t)(__ptr_upper_bound(p) - p) < 4)
    return;
  p[3] = 1;
}

void end_is_not_after_the_start(unsigned char *__indexable p) {
  int a[2]; // expected-note {{declared here}}
  if (p > __ptr_upper_bound(p))
    a[2] = 0; // expected-error {{past the end}} expected-error {{cannot prove}} expected-note 0+ {{}}
}

unsigned char *__indexable step(unsigned char *__indexable p, size_t n) {
  p += n; // expected-error {{below its start}}
  return p;
}

unsigned char *__indexable step_int(unsigned char *__indexable p, unsigned n) {
  p += n; // expected-error {{below its start}}
  return p;
}

unsigned char *__indexable step_checked(unsigned char *__indexable p, size_t n) {
  if (__ptr_upper_bound(p) < p || n > (size_t)(__ptr_upper_bound(p) - p))
    return p;
  p += n;
  return p;
}

long *__indexable step_long(long *__indexable p, long n) {
  if (n < 0)
    return p;
  p += n; // expected-error {{below its start}}
  return p;
}

long *__indexable step_short(long *__indexable p, long n) {
  if (n < 0 || n > 1000)
    return p;
  p += n; // expected-error {{below its start}}
  return p;
}

unsigned char *__indexable next(unsigned char *__indexable p);

unsigned char *__indexable end_of(unsigned char *__indexable p) {
  return __ptr_upper_bound(p); // expected-error {{below its start}}
}

unsigned char *__indexable end_of_either(unsigned char *__indexable p, int again) {
  if (again)
    p = next(p);
  return __ptr_upper_bound(p); // expected-error {{below its start}}
}

unsigned char *__indexable end_after_loop(unsigned char *__indexable p, int n) {
  while (n-- > 0)
    p = next(p);
  return __ptr_upper_bound(p); // expected-error {{below its start}}
}

unsigned char *__indexable end_checked(unsigned char *__indexable p, int again) {
  if (again)
    p = next(p);
  if (p > __ptr_upper_bound(p))
    return p;
  return __ptr_upper_bound(p);
}

unsigned char *__indexable one_far_step(unsigned char *__indexable p) {
  return p + 0x7fffffffffffffffL; // expected-error {{below its start}}
}

unsigned char *__indexable far_element(unsigned char *__indexable p, long n) {
  if (n < 0)
    return p;
  return &p[n]; // expected-error {{below its start}}
}

unsigned char *__indexable far_back(unsigned char *__indexable p, long n) {
  if (n > 0)
    return p;
  return p - n; // expected-error {{below its start}}
}

unsigned char *__indexable near_element(unsigned char *__indexable p, int n) {
  if (n < 0)
    return p;
  return &p[n]; // expected-error {{below its start}}
}

void fill(unsigned char *__indexable p) {
  while (p < __ptr_upper_bound(p))
    *p++ = 0;
}

void fill_past(unsigned char *__indexable p) {
  while (p <= __ptr_upper_bound(p))
    *p++ = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void records(unsigned char *__indexable p, int n) {
  for (int i = 0; i < n; i++) {
    if (__ptr_upper_bound(p) - p < 4)
      return;
    p[3] = 1;
    p += 4;
  }
}

void records_past(unsigned char *__indexable p, int n) {
  for (int i = 0; i < n; i++) {
    if (__ptr_upper_bound(p) - p < 4)
      return;
    p[4] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
    p += 4;
  }
}

void elements(int *__indexable p) {
  if (__ptr_upper_bound(p) - p >= 2)
    p[1] = 0;
}

void elements_past(int *__indexable p) {
  if (__ptr_upper_bound(p) - p >= 2)
    p[2] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void elements_unsigned(int *__indexable p) {
  if ((size_t)(__ptr_upper_bound(p) - p) >= 2)
    p[1] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void far_then_step(char *__counted_by(4) a, long n) {
  char b[8];
  char *__indexable p = b;
  if (n < 0 || n > (1L << 62))
    return;
  char *__indexable q = p + n; // expected-error {{below its start}}
  q += 0;
  if (n > (1L << 56))
    a[10] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void largest_step(char *__indexable p, long n) {
  if (n < 0 || n > (1L << 56))
    return;
  p += n; // expected-error {{below its start}}
}

void far_step(char *__indexable p, long n) {
  if (n < 0 || n > (1L << 56) + 1)
    return;
  p += n; // expected-error {{below its start}}
}

void unsafe_step(char *__counted_by(4) a, long n) {
  char b[8];
  char *__indexable p = b;
  __unsafe { p += n; }
  if (n > 8 + (1L << 61))
    a[11] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void untyped(void *__indexable p, int n) {
  if (n >= 0)
    p += n; // expected-error {{below its start}}
}

void short_after_far(long n) {
  char b[8];
  if (n < 0 || n > (1L << 62) - 100)
    return;
  char *r = b + n;
  char *__indexable q = r + 1; // expected-error {{below its start}}
}

char *__indexable short_step(char *__indexable p) {
  char *r = p + 1;
  char *__indexable q = r + 1; // expected-error {{below its start}}
  return q;
}

void far_argument(char *__indexable r, char *__counted_by(4) a) {
  if (__ptr_upper_bound(r) - r < -(1L << 56))
    a[10] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

char *__indexable skip_spaces(char *__indexable p) {
  char *q = p;
  while (q < __ptr_upper_bound(p) && *q == ' ')
    q++;
  return q;
}

char *__indexable either(char *__indexable p, int n, int c) {
  if (n < 0)
    return p;
  return c ? p + n : p; // expected-error {{below its start}}
}

void chunks(void) {
  char b[256];
  char *__indexable p = b;
  size_t left = 256;
  while (left) {
    size_t k = left > 64 ? 64 : left;
    p += k; // expected-error {{below its start}}
    left -= k;
  }
}

void growing_steps(void) {
  int b[64];
  int *__indexable p = b;
  for (size_t i = 0; i < 8; i++)
    p += i; // expected-error {{below its start}}
}

void parts(char *__counted_by(len) buf, size_t len, size_t k) {
  char *__indexable p = buf;
  size_t left = len;
  while (left >= k) {
    p += k; // expected-error {{below its start}}
    left -= k;
  }
}

void parts_tested(char *__counted_by(len) buf, size_t len, size_t k) {
  char *__indexable p = buf;
  size_t left = len;
  while (left >= k) {
    if (__ptr_upper_bound(p) - p < 0 ||
        k > (size_t)(__ptr_upper_bound(p) - p))
      return;
    p += k;
    left -= k;
  }
}

void wraps_around(char *__indexable p, long n, int times) {
  if (n < 0 || n > (1L << 56))
    return;
  for (int i = 0; i < times; i++)
    p += n; // expected-error {{below its start}}
  if (p < __ptr_upper_bound(p))
    *p = 0;
}

void wraps_around_by_ones(char *__indexable p, size_t times) {
  for (size_t i = 0; i < times; i++)
    p++; // expected-error {{below its start}}
  if (p < __ptr_upper_bound(p))
    *p = 0;
}

void wraps_around_assigned(char *__indexable p, long n, int times) {
  if (n < 0 || n > (1L << 56))
    return;
  for (int i = 0; i < times; i++)
    p = p + n; // expected-error {{below its start}}
  for (int i = 0; i < times; i++)
    p = &p[n]; // expected-error {{below its start}}
}

void wraps_around_into(char *__indexable p, long n, int times) {
  if (n < 0 || n > (1L << 56))
    return;
  for (int i = 0; i < times; i++)
    p += n; // expected-error {{below its start}}
  fill((unsigned char *__indexable)p);
}

char *__indexable largest_from_parameter(char *__indexable p, long n) {
  if (n < 0 || n > (1L << 56))
    return p;
  return p + n; // expected-error {{below its start}}
}

char *__indexable far_from_parameter(char *__indexable p, long n) {
  if (n < 0 || n > (1L << 56) + 1)
    return p;
  return p + n; // expected-error {{below its start}}
}

struct huge {
  char x[(1UL << 56) + 1];
};

void huge_step(struct huge *__indexable p) {
  p++; // expected-error {{below its start}}
}

void counted_steps(char *__counted_by(len) buf, size_t len) {
  char *__indexable p = buf;
  for (size_t i = 0; i < len; i++)
    p++;
}

void tested_steps(char *__indexable p, long n, int times) {
  for (int i = 0; i < times; i++) {
    if (n < 0 || n > __ptr_upper_bound(p) - p)
      return;
    p += n;
  }
}

unsigned char *__indexable near_element_tested(unsigned char *__indexable p,
                                               int n) {
  if (n < 0 || n > __ptr_upper_bound(p) - p)
    return p;
  return &p[n];
}

char *__indexable either_tested(char *__indexable p, int n, int c) {
  if (n < 0 || n > __ptr_upper_bound(p) - p)
    return p;
  return c ? p + n : p;
}

void through_memory(char *__indexable p, long n, int times) {
  if (n < 0 || n > (1L << 56))
    return;
  char *__indexable a[2] = {p, p};
  char *__indexable *q = &p;
  for (int i = 0; i < times; i++)
    a[0] += n; // expected-error {{below its start}}
  for (int i = 0; i < times; i++)
    *q += n; // expected-error {{below its start}}
}

void through_memory_tested(char *__indexable p, long n, int times) {
  char *__indexable a[2] = {p, p};
  for (int i = 0; i < times; i++) {
    char *__indexable at = a[0];
    if (n < 0 || n > __ptr_upper_bound(at) - at)
      return;
    a[0] = at + n;
  }
}

void take_byte(void *__sized_by(1) p);

void untyped_steps(char *__counted_by(8) b, int n) {
  if (n < 0 || n > 100)
    return;
  void *__bidi_indexable v = b;
  v += n;
  take_byte(v); // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void untyped_step_inside(char *__counted_by(8) b, int n) {
  if (n < 0 || n > 7)
    return;
  void *__bidi_indexable v = b;
  v += n;
  take_byte(v);
}

void int_steps(int *__indexable p) {
  while (p < __ptr_upper_bound(p))
    p++;
}

void int_fill(int *__indexable p) {
  while (__ptr_upper_bound(p) - p >= 1) {
    *p = 0;
    p++;
  }
}

void int_fill_past(int *__indexable p) {
  while (__ptr_upper_bound(p) - p >= 1) {
    p[1] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
    p++;
  }
}

void int_fill_part(int *__indexable p) {
  while (p < __ptr_upper_bound(p)) {
    *p = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
    p++;
  }
}

void int_joined(int *__indexable p, int c) {
  if (c && p < __ptr_upper_bound(p))
    p++;
  if (__ptr_upper_bound(p) - p >= 2)
    p[1] = 0;
  if (__ptr_upper_bound(p) - p >= 2)
    p[2] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
}
