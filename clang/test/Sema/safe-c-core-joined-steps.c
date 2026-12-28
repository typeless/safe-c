// Two pointers that one counter steps by different amounts, in rows whose
// strides are products: each keeps its own relation to the counter.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

typedef unsigned char u8;

void pairs(u8 *__counted_by(b * x * y) d,
           const u8 *__counted_by((int)x * (int)y * a) s, unsigned x,
           unsigned y, int a, int b) {
  int i, j;
  if (x < 1 || x > 1000 || y < 1 || y > 1000 || a < 1 || a > 4 || b < 1 ||
      b > 4)
    return;
  for (j = 0; j < (int)y; ++j) {
    const u8 *__indexable q = s + j * x * a;
    u8 *__indexable p = d + j * x * b;
    if (a == 2 && b == 1)
      for (i = x - 1; i >= 0; --i, q += 2, p += 1)
        p[0] = q[0];
  }
}

void too_far(u8 *__counted_by(b * x * y) d,
             const u8 *__counted_by((int)x * (int)y * a) s, unsigned x,
             unsigned y, int a, int b) {
  int i, j;
  if (x < 1 || x > 1000 || y < 1 || y > 1000 || a < 1 || a > 4 || b < 1 ||
      b > 4)
    return;
  for (j = 0; j < (int)y; ++j) {
    const u8 *__indexable q = s + j * x * a;
    u8 *__indexable p = d + j * x * b;
    if (a == 2 && b == 1)
      for (i = x - 1; i >= 0; --i, q += 2, p += 1)
        p[1] = q[0]; // expected-error {{cannot prove}} expected-note 0+{{}}
  }
}
