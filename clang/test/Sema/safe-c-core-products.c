// A product of two variables is a term of its own. Row j of width w ends at or
// before the end of the h rows where j < h and neither product wraps: by their
// ranges, by a test of a factor against a quotient, or since a larger product
// by the same factor does not.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;
typedef unsigned char u8;
#define INT_MAX __INT_MAX__

void by_ranges(u8 *__counted_by(n) q, size_t n, unsigned h, unsigned w) {
  if (n < (size_t)h * w)
    return;
  for (unsigned j = 0; j < h; ++j)
    for (unsigned i = 0; i < w; ++i)
      q[(size_t)j * w + i] = 0;
}

void by_a_quotient(u8 *__counted_by(n) q, int n, int h, int w) {
  if (h < 0 || w <= 0 || h > INT_MAX / w || n < h * w)
    return;
  for (int j = 0; j < h; ++j)
    for (int i = 0; i < w; ++i)
      q[j * w + i] = 0;
}

void by_a_quotient_unless_zero(u8 *__counted_by(n) q, size_t n, size_t h, size_t w) {
  if (w != 0 && h > __SIZE_MAX__ / w)
    return;
  if (n < h * w)
    return;
  for (size_t j = 0; j < h; ++j)
    for (size_t i = 0; i < w; ++i)
      q[j * w + i] = 0;
}

void quotient_of_the_count(u8 *__counted_by(n) q, size_t n, size_t h, size_t w) {
  if (w == 0 || h > n / w)
    return;
  for (size_t j = h; j-- > 0;)
    for (size_t i = 0; i < w; ++i)
      q[j * w + i] = 0;
}

void column_first(u8 *__counted_by(n) q, size_t n, size_t h, size_t w) {
  if (w == 0 || h > n / w)
    return;
  for (size_t i = 0; i < w; ++i)
    for (size_t j = 0; j < h; ++j)
      q[j * w + i] = 0;
}

void row_pointer(u8 *__indexable q, unsigned short h, unsigned short w) {
  if (__ptr_upper_bound(q) - q < (__PTRDIFF_TYPE__)h * w)
    return;
  for (unsigned j = 0; j < h; ++j) {
    u8 *__indexable r = q + (__PTRDIFF_TYPE__)j * w;
    for (unsigned i = 0; i < w; ++i)
      r[i] = 0;
  }
}

void width_is_a_product(u8 *__counted_by(n) q, int n, int h, int w, int c) {
  if (h <= 0 || w <= 0 || c <= 0 || w > INT_MAX / c || h > INT_MAX / (w * c) || n < h * (w * c))
    return;
  for (int j = 0; j < h; ++j)
    for (int i = 0; i < w * c; ++i)
      q[j * (w * c) + i] = 0;
}

void index_of_another_type(u8 *__counted_by(n) q, int n, int h, int w) {
  if (h < 0 || w <= 0 || h > INT_MAX / w || n < h * w)
    return;
  for (int j = 0; j < h; ++j)
    for (int i = 0; i < w; ++i)
      q[(size_t)j * (size_t)w + (size_t)i] = 0;
}

void size_wraps_in_its_type(u8 *__counted_by(n) q, unsigned n, unsigned h, unsigned w) {
  if (n < h * w)
    return;
  for (unsigned j = 0; j < h; ++j)
    for (unsigned i = 0; i < w; ++i)
      q[(size_t)j * w + i] = 0;
  // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove '(size_t)j * w + i < n'
}

void index_wraps_in_its_type(u8 *__counted_by(n) q, size_t n, unsigned h, unsigned w) {
  if (n < (size_t)h * w)
    return;
  for (unsigned j = 0; j < h; ++j)
    for (unsigned i = 0; i < w; ++i)
      q[(int)(j * w) + i] = 0;
  // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove '(int)(j * w) + i < n'
}

void may_wrap(u8 *__counted_by(n) q, unsigned n, unsigned h, unsigned w) {
  if (n < h * w)
    return;
  for (unsigned j = 0; j < h; ++j)
    for (unsigned i = 0; i < w; ++i)
      q[j * w + i] = 0;
  // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove 'j * w + i < n'
}

void one_row_past(u8 *__counted_by(n) q, size_t n, unsigned h, unsigned w, unsigned j, unsigned i) {
  if (n < (size_t)h * w || j > h || i >= w)
    return;
  q[(size_t)j * w + i] = 0;
  // CHECK: :[[@LINE-1]]:3: error: Safe C cannot prove '(size_t)j * w + i < n'
}

void negative_row(u8 *__counted_by(n) q, int n, int h, int w, int j, int i) {
  if (w <= 0 || h > INT_MAX / w || n < h * w || j >= h || i < 0 || i >= w)
    return;
  q[j * w + i] = 0;
  // CHECK: :[[@LINE-1]]:3: error: Safe C cannot prove '0 <= j * w + i && j * w + i < n'
}

void tests_another_width(u8 *__counted_by(n) q, unsigned n, unsigned h, unsigned w, unsigned v) {
  if (v == 0 || h > n / v)
    return;
  for (unsigned j = 0; j < h; ++j)
    for (unsigned i = 0; i < w; ++i)
      q[j * w + i] = 0;
  // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove 'j * w + i < n'
}

void width_grows(u8 *__counted_by(n) q, size_t n, size_t h, size_t w) {
  if (w == 0 || h > n / w)
    return;
  for (size_t j = 0; j < h; ++j) {
    for (size_t i = 0; i < w; ++i)
      q[j * w + i] = 0;
    // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove 'j * w + i < n'
    ++w;
  }
}

void swapped(u8 *__counted_by(n) q, size_t n, size_t h, size_t w) {
  if (w == 0 || h > n / w)
    return;
  for (size_t j = 0; j < h; ++j)
    for (size_t i = 0; i < w; ++i)
      q[j * h + i] = 0;
  // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove 'j * h + i < n'
}

// Each test 'x <= y + BIG' weighs the next product by BIG. Three of them pass
// the 256 bits the prover counts in, and its sum must not wrap there.
#define BIG 0xF000000000000000u
#define LOW 0x0fffffffffffffffu
void large_bounds(u8 *__counted_by(n) q, size_t n, size_t v, size_t w, size_t a,
                  size_t a2, size_t b, size_t b2, size_t c) {
  if (c == 0 || w > LOW || a2 > LOW || b2 > LOW)
    return;
  size_t tw = w + BIG, ta = a2 + BIG, tb = b2 + BIG;
  if (v > tw || a > ta || b > tb)
    return;
  if (b > __SIZE_MAX__ / c)
    return;
  size_t bc = b * c;
  if (b2 > __SIZE_MAX__ / c)
    return;
  size_t b2c = b2 * c;
  if (bc == 0 || a > __SIZE_MAX__ / bc)
    return;
  size_t abc = a * bc;
  if (a2 > __SIZE_MAX__ / bc)
    return;
  size_t a2bc = a2 * bc;
  if (abc == 0 || v > __SIZE_MAX__ / abc)
    return;
  size_t vabc = v * abc;
  if (w > __SIZE_MAX__ / abc)
    return;
  size_t wabc = w * abc;
  q[vabc] = 0;
  // CHECK: :[[@LINE-1]]:3: error: Safe C cannot prove 'vabc < n'
  (void)wabc;
  (void)a2bc;
  (void)b2c;
}
