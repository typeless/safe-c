// The prover knows nothing of an integer wider than 128 bits: the products and
// sums of such integers would not fit the numbers it counts in.
// RUN: not %clang_cc1 -triple x86_64-unknown-linux-gnu -fsyntax-only -fsafe-c -fsafe-c-bounds=proven \
// RUN:   -fbounds-safety -fnullability-safety -fnullability-default=nonnull -include safec.h %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not=error:

typedef unsigned char u8;
typedef unsigned _BitInt(255) u255;
typedef unsigned _BitInt(200) u200;
typedef unsigned _BitInt(129) u129;
typedef unsigned _BitInt(128) u128;

int product_wraps(int *__counted_by(n) p, unsigned n, u200 x) {
  int a = p[4];
  // CHECK: :[[@LINE-1]]:11: error: Safe C cannot prove '4 < n'
  u200 y = x * ((u200)1 << 60);
  return p[5] + a + (y > 1);
  // CHECK: :[[@LINE-1]]:10: error: Safe C cannot prove '5 < n'
}

int sum_wraps(int *__counted_by(n) p, unsigned n, u255 x) {
  u255 y = x + 1;
  if (y > x)
    return 0;
  return p[5];
  // CHECK: :[[@LINE-1]]:10: error: Safe C cannot prove '5 < n'
}

void proof_wraps(u8 *__counted_by(n) q, unsigned long n, u255 s, u255 a,
                 u255 b) {
  if (s > 1)
    return;
  u255 w = s + (((u255)1 << 200) - 1);
  if (b > 0xffffffff)
    return;
  u255 t = b + ((u255)1 << 56);
  if (a > t || a > ~(u255)0 / w || b > ~(u255)0 / w)
    return;
  u255 v = a * w;
  u255 m = b * w;
  if (m >= n)
    return;
  q[v] = 0;
  // CHECK: :[[@LINE-1]]:3: error: Safe C cannot prove
}

int one_bit_more(int *__counted_by(n) p, unsigned n, u129 i) {
  if (i >= n)
    return 0;
  return p[i];
  // CHECK: :[[@LINE-1]]:10: error: Safe C cannot prove
}

int as_wide_as_counted(int *__counted_by(n) p, unsigned n, u128 i) {
  if (i >= n)
    return 0;
  return p[i];
}

int narrowed(int *__counted_by(n) p, unsigned n, u255 x) {
  unsigned i = (unsigned)x;
  if (i >= n)
    return 0;
  return p[i];
}
