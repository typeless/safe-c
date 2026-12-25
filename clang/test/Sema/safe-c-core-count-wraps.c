// The run-time check of a size or count traps where its arithmetic wraps, so a
// proof asks that it does not. A test of the same expression against the
// buffer's size says nothing of that: h * w is 0 for h == w == 65536.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;
typedef unsigned char u8;
#define UINT_MAX (__INT_MAX__ * 2U + 1U)

int product(u8 *__counted_by(rows * cols) q, unsigned rows, unsigned cols);
int scaled(u8 *__counted_by(k * 4) q, unsigned k);
int sum(u8 *__counted_by(a + b) q, unsigned a, unsigned b);
int elements(int *__counted_by(n) q, size_t n);
int one(u8 *__counted_by(n) q, unsigned n);

int product_wraps(u8 *__counted_by(n) q, unsigned n, unsigned h, unsigned w) {
  if (h * w > n)
    return 0;
  return product(q, h, w);
  // CHECK: :[[@LINE-1]]:10: error: Safe C cannot prove 'h * w', which a buffer's size or count is made of, fits its type 'unsigned int'
}

int product_tested(u8 *__counted_by(n) q, unsigned n, unsigned h, unsigned w) {
  if (w == 0 || h > UINT_MAX / w || h * w > n)
    return 0;
  return product(q, h, w);
}

int product_by_ranges(u8 *__counted_by(n) q, unsigned n, u8 h, u8 w) {
  if ((unsigned)h * w > n)
    return 0;
  return product(q, h, w);
}

int scaled_wraps(u8 *__counted_by(n) q, unsigned n, unsigned k) {
  if (k * 4 > n)
    return 0;
  return scaled(q, k);
  // CHECK: :[[@LINE-1]]:10: error: Safe C cannot prove 'k * 4', which a buffer's
}

int scaled_tested(u8 *__counted_by(n) q, unsigned n, unsigned k) {
  if (k > n / 4)
    return 0;
  return scaled(q, k);
}

int sum_wraps(u8 *__counted_by(n) q, unsigned n, unsigned a, unsigned b) {
  if (a + b > n)
    return 0;
  return sum(q, a, b);
  // CHECK: :[[@LINE-1]]:10: error: Safe C cannot prove 'a + b', which a buffer's
}

int sum_tested(u8 *__counted_by(n) q, unsigned n, unsigned a, unsigned b) {
  if (a > n || b > n - a)
    return 0;
  return sum(q, a, b);
}

int bytes_wrap(int *__counted_by(m) q, size_t m, size_t n) {
  if (n * sizeof(int) > m * sizeof(int))
    return 0;
  return elements(q, n);
  // CHECK: :[[@LINE-1]]:10: error: Safe C cannot prove the buffer passed to 'elements'
}

int bytes_tested(int *__counted_by(m) q, size_t m, size_t n) {
  if (n > m)
    return 0;
  return elements(q, n);
}

int elements_of_a_count(int *__counted_by(n) q, size_t n) {
  return elements(q, n);
}

int argument_may_wrap(u8 *__counted_by(n) q, unsigned n, unsigned h, unsigned w) {
  if (h * w > n)
    return 0;
  return one(q, h * w);
}

int local_count_wraps(u8 *__counted_by(n) q, unsigned n, unsigned h, unsigned w) {
  if (h * w > n)
    return 0;
  unsigned a = h, b = w;
  u8 *__counted_by(a * b) p = q;
  // CHECK: :[[@LINE-1]]:31: error: Safe C cannot prove 'a * b', which a buffer's
  return p != 0;
}
