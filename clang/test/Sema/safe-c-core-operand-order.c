// 'a + b' and 'b + a' are one term, as 'a * b' and 'b * a' are: what is known of
// one is known of the other. A difference keeps its order.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not=error:

typedef unsigned char u8;

int sum(u8 *__counted_by(a + b) q, unsigned a, unsigned b);
int product(u8 *__counted_by(a * b) q, unsigned a, unsigned b);

void index_of_sum(u8 *__counted_by(n) q, unsigned n, unsigned a, unsigned b) {
  if (a + b >= n)
    return;
  q[b + a] = 0;
}

int count_of_sum(u8 *__counted_by(a + b) q, unsigned a, unsigned b) {
  return sum(q, b, a);
}

int count_of_product(u8 *__counted_by(a * b) q, unsigned a, unsigned b) {
  return product(q, b, a);
}

int sum_wraps(u8 *__counted_by(n) q, unsigned n, unsigned a, unsigned b) {
  if (a + b > n)
    return 0;
  return sum(q, b, a);
  // CHECK: :[[@LINE-1]]:10: error: Safe C cannot prove 'b + a', which a buffer's
}

int difference(u8 *__counted_by(n) q, int n, int a, int b) {
  if (a - b >= n || a < b || b < 0)
    return 0;
  return q[b - a];
  // CHECK: :[[@LINE-1]]:10: error: Safe C cannot prove 'b - a >= 0'
}

int index_first(int *__counted_by(n) q, unsigned n, unsigned a, unsigned b) {
  if (a + b >= n)
    return 0;
  return *(q + (b + a)) + (b + a)[q];
}

int joined(int *__counted_by(n) q, unsigned n, unsigned a, unsigned b, int c) {
  unsigned k;
  if (a + b >= n)
    return 0;
  if (c)
    k = a + b;
  else
    k = b + a;
  return q[k];
}
