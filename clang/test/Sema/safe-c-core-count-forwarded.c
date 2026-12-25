// The arithmetic of a count does not wrap where a pointer already has that
// count: whoever gave the pointer its count has checked it. A value that is
// only an argument of a call may wrap, and gives no such fact.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;
typedef unsigned char u8;

int product(u8 *__counted_by(rows * cols) q, unsigned rows, unsigned cols);
int scaled(u8 *__counted_by(k * 4) q, unsigned k);
int sum(u8 *__counted_by(a + b) q, unsigned a, unsigned b);
int affine(u8 *__counted_by(a * 4 + b) q, unsigned a, unsigned b);
int bytes(void *__sized_by(n * size) q, size_t n, size_t size);
int signed_sum(u8 *__counted_by(a + b) q, int a, int b);
int signed_scaled(u8 *__counted_by(k * 4) q, int k);
int signed_product(u8 *__counted_by(h * w) q, int h, int w);
u8 *__counted_by(n) window(unsigned n);
u8 *__counted_by(h * w) grid(unsigned h, unsigned w);
u8 *__counted_by(a + b) two(unsigned a, unsigned b);

struct part {
  unsigned head, body;
  u8 *_Owned __counted_by(head + body) p;
};

int same_product(u8 *__counted_by(h * w) q, unsigned h, unsigned w) {
  return product(q, h, w);
}
int same_scaled(u8 *__counted_by(k * 4) q, unsigned k) { return scaled(q, k); }
int same_sum(u8 *__counted_by(a + b) q, unsigned a, unsigned b) {
  return sum(q, a, b);
}
int same_affine(u8 *__counted_by(a * 4 + b) q, unsigned a, unsigned b) {
  return affine(q, a, b);
}
int same_bytes(void *__sized_by(n * 8) q, size_t n) { return bytes(q, n, 8); }
int same_signed_sum(u8 *__counted_by(a + b) q, int a, int b) {
  return signed_sum(q, a, b);
}
int same_signed_scaled(u8 *__counted_by(k * 4) q, int k) {
  return signed_scaled(q, k);
}
int same_signed_product(u8 *__counted_by(h * w) q, int h, int w) {
  return signed_product(q, h, w);
}
int of_a_field(struct part *s) { return sum(s->p, s->head, s->body); }

int not_null(u8 *__counted_by_or_null(k * 4) q, unsigned k) {
  return q ? scaled(q, k) : 0;
}
int sum_not_below(u8 *__counted_by(n) q, unsigned n, unsigned a, unsigned b) {
  if (a + b < a || a + b > n)
    return 0;
  return sum(q, a, b);
}

int signed_sum_tested(u8 *__counted_by(n) q, int n, int a, int b) {
  if (a < 0 || b < 0 || a + b < 0 || a + b > n)
    return 0;
  return signed_sum(q, a, b);
}

int signed_sum_one_side(u8 *__counted_by(n) q, int n, int a, int b) {
  if (a < 0 || a + b < 0 || a + b > n)
    return 0;
  return signed_sum(q, a, b);
}
int signed_sum_wraps(u8 *__counted_by(n) q, int n, int a, int b) {
  if (a + b < 0 || a + b > n)
    return 0;
  return signed_sum(q, a, b);
  // CHECK: :[[@LINE-1]]:10: error: Safe C cannot prove 'a + b', which a buffer's
}
int returned_by_a_library(unsigned h, unsigned w, unsigned j, unsigned i) {
  u8 *t = grid(h, w);
  if (j < h && i < w)
    return t[j * w + i];
  // CHECK: :[[@LINE-1]]:12: error: Safe C cannot prove 't[j * w + i]'
  return 0;
}
int changed(u8 *__counted_by(k * 4) q, unsigned k, unsigned j) {
  if (j * 4 > k * 4)
    return 0;
  return scaled(q, j);
  // CHECK: :[[@LINE-1]]:10: error: Safe C cannot prove 'j * 4', which a buffer's
}
int count_was_an_argument(unsigned h, unsigned w) {
  return product(window(h * w), h, w);
  // CHECK: :[[@LINE-1]]:10: error: Safe C cannot prove 'h * w', which a buffer's
}
int count_was_made_of_arguments(unsigned h, unsigned w) {
  return product(two(h * w, h * w), h, w);
  // CHECK: :[[@LINE-1]]:10: error: Safe C cannot prove 'h * w', which a buffer's
}
int signed_wraps(u8 *__counted_by(n) q, int n, int k) {
  if (k < 0 || k * 4 < 0 || k * 4 > n)
    return 0;
  return signed_scaled(q, k);
  // CHECK: :[[@LINE-1]]:10: error: Safe C cannot prove 'k * 4', which a buffer's size or count is made of, fits its type 'int'
}
int signed_product_wraps(u8 *__counted_by(n) q, int n, int h, int w) {
  if (h < 0 || w < 0 || h * w < 0 || h * w > n)
    return 0;
  return signed_product(q, h, w);
  // CHECK: :[[@LINE-1]]:10: error: Safe C cannot prove 'h * w', which a buffer's size or count is made of, fits its type 'int'
}
int argument_sum(u8 *__counted_by(n) q, unsigned n, unsigned h, unsigned w) {
  return product(q, h + 1, w);
  // CHECK: :[[@LINE-1]]:10: error: Safe C cannot prove '(h + 1) * w', which a buffer's
}
