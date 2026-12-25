// A product of up to eight variables is one product however it is grouped or
// ordered, where no part of it wraps: by the parts' ranges, by tests of factors
// against quotients, or since a larger product by the same factors does not.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;
typedef unsigned char u8;
#define INT_MAX __INT_MAX__
#define UINT_MAX (__INT_MAX__ * 2u + 1)
#define SIZE_MAX __SIZE_MAX__

void three(u8 *__counted_by(n) q, int n, int h, int w, int c) {
  if (h <= 0 || w <= 0 || c <= 0 || w > INT_MAX / c || h > INT_MAX / (w * c) || n < h * (w * c))
    return;
  for (int j = 0; j < h; ++j)
    for (int i = 0; i < w * c; ++i)
      q[j * w * c + i] = 0;
}

void pixels(u8 *__counted_by(n) q, int n, int h, int w) {
  if (h <= 0 || w <= 0 || w > INT_MAX / 4 || h > INT_MAX / (w * 4) || n < h * w * 4)
    return;
  for (int j = 0; j < h; ++j)
    for (int i = 0; i < w; ++i)
      q[(j * w + i) * 4 + 3] = 0;
}

void nested(u8 *__counted_by(n) q, unsigned n, unsigned short h, unsigned char w, unsigned char c,
            unsigned j, unsigned i, unsigned k) {
  if (n < (unsigned)h * w * c || j >= h || i >= w || k >= c)
    return;
  q[(j * w + i) * c + k] = 0;
}

void grouped(u8 *__counted_by(n) q, unsigned n, unsigned h, unsigned w, unsigned j) {
  if (w == 0 || w > UINT_MAX / 4 || h > n / (w * 4) || j >= h)
    return;
  q[j * w * 4 + 3] = 0;
}

void four(u8 *__counted_by(n) q, int n, int x, int y, int on, int by, int j, int i) {
  if (x <= 0 || y <= 0 || on <= 0 || by <= 0 || on > INT_MAX / by || x > INT_MAX / (on * by) ||
      y > INT_MAX / (x * (on * by)) || n < x * y * (on * by) || j < 0 || j >= y || i < 0 ||
      i >= x * on * by)
    return;
  q[(x * on * by) * j + i] = 0;
}

void row_pointer(u8 *__counted_by(n) q, int n, int x, int y, int c, int j) {
  if (x <= 0 || y <= 0 || c <= 0 || x > INT_MAX / c || y > INT_MAX / (c * x) || n < c * x * y ||
      j < 0 || j >= y)
    return;
  u8 *__indexable r = q + j * x * c;
  for (int i = 0; i < x * c; ++i)
    r[i] = 0;
}

void total(u8 *__counted_by(n) q, int n, int h, int w) {
  if (h <= 0 || w <= 0 || w > INT_MAX / 4 || h > INT_MAX / (4 * w) || n < 4 * w * h)
    return;
  for (int i = 0; i < h * (w * 4); ++i)
    q[i] = 0;
}

int prod3(u8 *__counted_by(a * b * c) q, unsigned a, unsigned b, unsigned c);
int regroup(u8 *__counted_by(a *(b *c)) q, unsigned a, unsigned b, unsigned c) {
  if (!a || !b || !c)
    return 0;
  return prod3(q, a, b, c);
}

void stb(u8 *__counted_by(n) q, int n, int x, int y, int comp) {
  if (x <= 0 || y <= 0 || comp <= 0 || x > INT_MAX / y || x * y > INT_MAX / comp ||
      n < x * y * comp)
    return;
  for (int j = 0; j < y; ++j)
    for (int i = 0; i < x; ++i)
      for (int k = 0; k < comp; ++k)
        q[(j * x + i) * comp + k] = 0;
}

void cast(u8 *__counted_by(n) q, int n, int h, int w, int c) {
  if (h <= 0 || w <= 0 || c <= 0 || w > INT_MAX / c || h > INT_MAX / (w * c) || n < h * w * c)
    return;
  for (int j = 0; j < h; ++j)
    for (int i = 0; i < w; ++i)
      for (int k = 0; k < c; ++k)
        q[((size_t)j * (size_t)w + (size_t)i) * (size_t)c + (size_t)k] = 0;
}

void mirrored(u8 *__counted_by(n) q, int n, int h, int w) {
  if (h <= 0 || w <= 0 || h > INT_MAX / w || n < h * w)
    return;
  for (int j = 0; j < h; ++j)
    for (int i = 0; i < w; ++i)
      q[(h - 1 - j) * w + i] = 0;
}

void order(u8 *__counted_by(n) q, int n, int h, int w, int c) {
  if (h <= 0 || w <= 0 || c <= 0 || w > INT_MAX / c || h > INT_MAX / (w * c) || n < c * w * h)
    return;
  for (int j = 0; j < h; ++j)
    for (int i = 0; i < w; ++i)
      for (int k = 0; k < c; ++k)
        q[(j * w + i) * c + k] = 0;
}

void plane(u8 *__counted_by(n) q, int n, int h, int w, int c) {
  if (h <= 0 || w <= 0 || c <= 0 || w > INT_MAX / c || h > INT_MAX / (w * c) || n < h * w * c)
    return;
  for (int k = 0; k < c; ++k)
    for (int j = 0; j < h; ++j)
      for (int i = 0; i < w; ++i)
        q[(k * h + j) * w + i] = 0;
}

void last(u8 *__counted_by(n) q, int n, int h, int w) {
  if (h <= 0 || w <= 0 || h > INT_MAX / w || n < h * w)
    return;
  q[h * w - 1] = 0;
  q[(h - 1) * w] = 0;
  q[w - 1] = 0;
}

void fold(u8 *__counted_by(n) q, int n, int pc, int on) {
  if (pc <= 0 || pc > INT_MAX / 4 || on != 4 || n < pc * on)
    return;
  u8 *__indexable p = q;
  for (int i = 0; i < pc; ++i) {
    p[3] = 0;
    p += 4;
  }
}

void width_wraps(u8 *__counted_by(n) q, size_t n, size_t h, size_t w, size_t c) {
  size_t s = w * c;
  if (s == 0 || h > n / s)
    return;
  for (size_t j = 0; j < h; ++j)
    for (size_t i = 0; i < s; ++i)
      q[j * s + i] = 0;
}

void constant_size(u8 *__counted_by(100) q, int h, int w, int j, int i) {
  if (h < 0 || w <= 0 || h > INT_MAX / w || h * w > 100 || j < 0 || j >= h || i < 0 || i >= w)
    return;
  q[j * w + i] = 0;
}

void bounded_by_product(size_t h, size_t w, size_t c) {
  int b[24] = {0};
  if (h == 0 || w == 0 || c == 0 || w > SIZE_MAX / c || h > SIZE_MAX / (w * c) || c * w * h > 24)
    return;
  for (size_t j = 0; j < h; ++j)
    for (size_t i = 0; i < w * c; ++i)
      b[i * h + j] = 1;
}

void sign_of_product(signed char h, signed char w, signed char v) {
  int b[24] = {0};
  if (h * (w * v) > 24)
    return;
  for (signed char j = 0; j < h; ++j)
    for (signed char i = 0; i < w * v; ++i)
      b[j * (w * v) + i] = 1;
}

void least_of_product(u8 *__counted_by(n) q, unsigned n, unsigned a, unsigned b, unsigned d,
                      unsigned e) {
  if (a > 9 || b > 60000 || e > 9 || e >= a || d >= b * e || n < b * a)
    return;
  q[b * a - 1] = 0;
}

void bounded_by_multiple(u8 *__counted_by(n) q, unsigned n, unsigned h, unsigned w, unsigned j,
                         unsigned i) {
  if (w == 0 || w > UINT_MAX / 4 || h > n / (w * 4) || j >= h || i >= w * 4)
    return;
  q[i * h + j] = 0;
}

void factors_below_zero(u8 *__counted_by(n) q, int n, int h, int w, int c, int j, int i) {
  if (w >= 0 || c >= 0 || w < -1000 || c < -1000 || h <= 0 || h > INT_MAX / (w * c) ||
      n < h * (w * c) || j < 0 || j >= h || i < 0 || i >= w * c)
    return;
  q[j * (w * c) + i] = 0;
}

void bounded_by_multiple_of_product(u8 *__counted_by(n) q, size_t n, unsigned h, unsigned w,
                                    unsigned c, unsigned j, unsigned i) {
  if (w == 0 || c < 1 || w > UINT_MAX / 8000 || c > 255)
    return;
  unsigned s = 8 * (w * c);
  if (h > UINT_MAX / s || n < h * s || j >= h || i >= s)
    return;
  q[i * h + j] = 0;
}

void five_factors(u8 *__counted_by(n) q, unsigned n, unsigned h, unsigned a, unsigned b, unsigned c,
                  unsigned d, unsigned j, unsigned i) {
  if (a > 100 || b > 100 || c > 100 || d > 100 || a * b * c * d == 0 || h > n / (a * b * c * d) ||
      j >= h || i >= a * b * c * d)
    return;
  q[j * (a * b * c * d) + i] = 0;
}

void seven_factors(u8 *__counted_by(n) q, unsigned n, unsigned h, unsigned a, unsigned b, unsigned c,
                   unsigned d, unsigned e, unsigned f, unsigned j, unsigned i) {
  if (a > 9 || b > 9 || c > 9 || d > 9 || e > 9 || f > 9 || a * b * c * d * e * f == 0 ||
      h > n / (a * b * c * d * e * f) || j >= h || i >= a * b * c * d * e * f)
    return;
  q[j * (a * b * c * d * e * f) + i] = 0;
}

void product_above_zero(u8 *__counted_by(n) q, int n, int h, int c, int d, int j, int i) {
  if (c < 0 || c > 1000 || d < -9 || d > 9 || d * c <= 0 || h <= 0 || h > INT_MAX / (d * c) ||
      n < (d * c) * h || j < 0 || j >= h || i < 0 || i >= d * c)
    return;
  q[j * (d * c) + i] = 0;
}

size_t input(void);
char *_Nullable __sized_by_or_null(n) resize(size_t n);

int dead_edge(void) {
  int n = 300;
  char *b = resize(n);
  if (!b)
    return 0;
  int a[24] = {0};
  char *p = b, *q = b + n;
  size_t m = input(), h = input();
  size_t i = 0, j = 0;
  int k = 0, d = 0;
  int fuel = 0;
  for (i = 7; i > 1 && ++fuel < 60; --i) {
    k -= 2;
    p -= 8;
  }
  p = b + (i << 1);
  while (n >= d * 7 + h && ++fuel < 40)
    if (m >= 0 && n >= m * 3 + k)
      a[h / 128] = 1;
  return a[23];
}

void one_factor_below_zero(u8 *__counted_by(n) q, int n, int h, int w, int c, int j, int i) {
  if (w >= 0 || w < -1000 || c < -1000 || c > 1000 || h <= 0 || h > 1000 || n < h * (w * c) ||
      j < 0 || j >= h || i < 0 || i >= 5)
    return;
  q[j * (w * c) + i] = 0;
  // CHECK: :[[@LINE-1]]:3: error: Safe C cannot prove
}

void wrap256(u8 *__counted_by(n) q, size_t n, size_t v, size_t w, size_t a, size_t b, size_t c) {
  if (a == 0 || b == 0)
    return;
  if (w > 0x3fffffffffffffffu)
    return;
  size_t t = w + 0xc000000000000000u;
  if (v > t)
    return;
  if (w > SIZE_MAX / a)
    return;
  size_t wa = w * a;
  if (wa > SIZE_MAX / b)
    return;
  size_t wab = wa * b;
  if (wab == 0)
    return;
  if (c > SIZE_MAX / wab)
    return;
  size_t wabc = wab * c;
  if (v > SIZE_MAX / a)
    return;
  size_t va = v * a;
  if (va > SIZE_MAX / b)
    return;
  size_t vab = va * b;
  if (vab == 0)
    return;
  if (c > SIZE_MAX / vab)
    return;
  size_t vabc = vab * c;
  q[vabc] = 0;
  // CHECK: :[[@LINE-1]]:3: error: Safe C cannot prove
  (void)wabc;
}

void inner_wraps(u8 *__counted_by(n) q, size_t n, size_t h, size_t w, size_t c) {
  if (w * c == 0 || h > n / (w * c))
    return;
  for (size_t j = 0; j < h; ++j)
    for (size_t i = 0; i < w; ++i)
      for (size_t k = 0; k < c; ++k)
        q[(j * w + i) * c + k] = 0;
        // CHECK: :[[@LINE-1]]:9: error: Safe C cannot prove
}

void zero_factor(u8 *__counted_by(n) q, unsigned n, unsigned h, unsigned w, unsigned c,
                 unsigned i) {
  if (w * c == 0 || h > n / (w * c) || n < w * c || i >= w)
    return;
  q[i * c] = 0;
  // CHECK: :[[@LINE-1]]:3: error: Safe C cannot prove
}

void outer_wraps(u8 *__counted_by(n) q, unsigned n, unsigned h, unsigned w) {
  if (n < h * w * 4)
    return;
  for (unsigned j = 0; j < h; ++j)
    for (unsigned i = 0; i < w; ++i)
      q[((size_t)j * w + i) * 4] = 0;
      // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove
}

void cast_inner_wraps(u8 *__counted_by(n) q, size_t n, unsigned h, unsigned w, unsigned short c,
                      unsigned j, unsigned i) {
  if (n < (size_t)(h * w) * c || j >= h || i >= w || !c)
    return;
  q[((size_t)j * w + i) * c] = 0;
  // CHECK: :[[@LINE-1]]:3: error: Safe C cannot prove
}

void sign_cast(u8 *__counted_by(n) q, size_t n, int h, int w, int j, int i) {
  if (n < (size_t)(h * w) || j >= h || i >= w || i < 0 || w <= 0)
    return;
  q[(size_t)j * (size_t)w + (size_t)i] = 0;
  // CHECK: :[[@LINE-1]]:3: error: Safe C cannot prove
}

void diff_wraps(u8 *__counted_by(n) q, size_t n, unsigned a, unsigned b, unsigned c) {
  if (c == 0 || n <= (size_t)a * c)
    return;
  q[(size_t)(a - b) * c] = 0;
  // CHECK: :[[@LINE-1]]:3: error: Safe C cannot prove
}

void may_be_zero(u8 *__counted_by(n) q, int n, int h, int w, int c, int j, int i) {
  if (h < 0 || w < 0 || c < 0 || (w && c && h > INT_MAX / w / c) || n < h * w * c || j < 0 ||
      j >= h || i < 0 || i >= w)
    return;
  q[j * w + i] = 0;
  // CHECK: :[[@LINE-1]]:3: error: Safe C cannot prove
}

void four_past(u8 *__counted_by(n) q, int n, int x, int y, int on, int by, int j, int i) {
  if (x <= 0 || y <= 0 || on <= 0 || by <= 0 || on > INT_MAX / by || x > INT_MAX / (on * by) ||
      y > INT_MAX / (x * (on * by)) || n < x * y * (on * by) || j < 0 || j > y || i < 0 ||
      i >= x * on * by)
    return;
  q[(x * on * by) * j + i] = 0;
  // CHECK: :[[@LINE-1]]:3: error: Safe C cannot prove
}

void grows(u8 *__counted_by(n) q, int n, int h, int w, int c) {
  if (h <= 0 || w <= 0 || c <= 0 || w > INT_MAX / c || h > INT_MAX / (w * c) || n < h * (w * c))
    return;
  for (int j = 0; j < h; ++j) {
    for (int i = 0; i < w * c; ++i)
      q[j * w * c + i] = 0;
      // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove
    if (h < 1000)
      h++;
  }
}

void pixels_past(u8 *__counted_by(n) q, int n, int h, int w) {
  if (h <= 0 || w <= 0 || w > INT_MAX / 4 || h > INT_MAX / (w * 4) || n < h * w * 4)
    return;
  for (int j = 0; j < h; ++j)
    for (int i = 0; i < w; ++i)
      q[(j * w + i) * 4 + 4] = 0;
      // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove
}
