// The bounds of a product by a constant say what its factor can be, and those of
// a sum what an operand can be, where the product or the sum does not wrap.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not=error:

void equal(int *__counted_by(4) t, int n, int r) {
  if (n < 0 || n > 9 || r < 1 || r > 4 || n * 8 + r != 25)
    return;
  t[n] = 1;
}

void at_most(int *__counted_by(4) t, int n) {
  if (n < 0 || n > 9 || n * 8 > 31)
    return;
  t[n] = 1;
}

void at_least(int *__counted_by(4) t, int n) {
  if (n < 0 || n > 9 || n * 8 < 41)
    return;
  t[n - 6] = 1;
}

void one_more(int *__counted_by(4) t, int n) {
  if (n < 0 || n > 9 || n * 8 > 32)
    return;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'n < 4' for 't[n]'
  t[n] = 1;
}

void one_less(int *__counted_by(4) t, int n) {
  if (n < 0 || n > 9 || n * 8 < 40)
    return;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'n - 6 >= 0' for 't[n - 6]'
  t[n - 6] = 1;
}

void may_wrap(int *__counted_by(4) t, unsigned n) {
  if (n * 8 > 31)
    return;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'n < 4' for 't[n]'
  t[n] = 1;
}

void sum_least(int *__counted_by(3) t, int m, int r) {
  if (m < 8 || m > 32 || r < 1 || r > 4 || m + r != 10 || m > 8)
    return;
  t[4 - r] = 1;
}

void sum_least_wide(int *__counted_by(3) t, int m, int r) {
  if (m < 8 || m > 32 || r < 1 || r > 4 || m + r != 10 || m > 9)
    return;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '4 - r < 3' for 't[4 - r]'
  t[4 - r] = 1;
}

void sum_may_wrap(int *__counted_by(3) t, int m, int r) {
  if (r > 4 || m + r != 10 || m > 8)
    return;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= 4 - r && 4 - r < 3' for 't[4 - r]'
  t[4 - r] = 1;
}

void both(int *__counted_by(3) t, int n, int r) {
  if (n < 1 || n > 4 || r < 1 || r > 4)
    return;
  switch (n * 8 + r) {
  case 10:
    t[4 - r] = 1;
    t[r] = 1;
    break;
  case 11:
    // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'r < 3' for 't[r]'
    t[r] = 1;
    break;
  }
}

void row(char *__counted_by(r * x * y) g, int n, int r, int x, int y) {
  if (x < 1 || x > 1000 || y < 1 || y > 1000 || n < 1 || n > 4 || r < 1 || r > 4)
    return;
  for (int j = 0; j < y; ++j) {
    char *__indexable d = g + j * x * r;
    switch (n * 8 + r) {
    case 10:
      for (int i = x - 1; i >= 0; --i, d += 2)
        d[1] = 1;
      break;
    case 11:
      for (int i = x - 1; i >= 0; --i, d += 3)
        // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'd[3]' is in bounds
        d[3] = 1;
      break;
    }
  }
}

void once(char *__counted_by(200) b, int h) {
  if (h <= 0 || h >= 64 || 200 < 128 * h)
    return;
  char *__indexable p = b;
  for (int i = h - 1; i >= 0; --i, p += 128)
    p[8] = 1;
}

void once_from_constant(char *__counted_by(200) b) {
  char *__indexable p = b;
  for (int i = 0; i >= 0; --i, p += 128)
    p[8] = 1;
}

void once_past(char *__counted_by(200) b) {
  char *__indexable p = b + 192;
  for (int i = 0; i >= 0; --i, p += 1)
    // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[8]' is in bounds
    p[8] = 1;
}

void twice(char *__counted_by(200) b, int h) {
  if (h <= 0 || h >= 64 || 256 < 128 * h)
    return;
  char *__indexable p = b;
  for (int i = h - 1; i >= 0; --i, p += 128)
    // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[100]' is in bounds
    p[100] = 1;
}
