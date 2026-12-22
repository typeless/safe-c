// A loop that moves one of two integers up and the other down keeps their sum,
// and a limit tested on the sum before the loop bounds an index inside it.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare -mllvm -safe-c-ownership=false %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

int bits(void);

int fill(int t, int i, int s) {
  short l[316] = {0};
  if (t < 0 || t > 316 || i < 0 || i > t || s < 0 || s > 90)
    return 0;
  if (i + s > t)
    return 1;
  while (s--)
    l[i++] = 0;
  return l[0];
}

int two_each_turn(int t, int i, int s) {
  short l[316] = {0};
  if (t < 0 || t > 316 || i < 0 || i > t || s < 0 || s > 90 || i + s > t)
    return 0;
  while (s >= 2) {
    l[i] = 0;
    l[i + 1] = 0;
    i += 2;
    s -= 2;
  }
  return l[0];
}

int stored_on_one_arm(int t, int i, int s) {
  short l[316] = {0};
  if (t < 0 || t > 316 || i < 0 || i > t || s < 0 || s > 90 || i + s > t)
    return 0;
  while (s > 0) {
    if (bits())
      l[i++] = 0;
    s--;
  }
  return l[0];
}

int no_loop(int t, int i, int s) {
  char l[316] = {0};
  if (t < 0 || t > 316 || i < 0 || i > t || s < 0 || s > 138)
    return 0;
  if (i + s > t)
    return 0;
  if (s < 1)
    return 0;
  return l[i];
}

int room_left(const char *__counted_by(n) m, unsigned long n, unsigned long c,
              unsigned len) {
  if (c > n || n - c < len || len < 1)
    return 0;
  return m[c];
}

int run_lengths(int n, int d) {
  short l[316] = {0};
  if (n < 0 || n > 286 || d < 0 || d > 30)
    return 0;
  int i = 0;
  while (i < n + d) {
    int s = bits();
    if (s < 0)
      return s;
    if (s < 16) {
      l[i++] = (short)s;
      continue;
    }
    int k = 0;
    if (s == 16) {
      if (i == 0)
        return -5;
      k = l[i - 1];
      s = 3 + (bits() & 3);
    } else {
      s = 11 + (bits() & 127);
    }
    if (i + s > n + d)
      return 1;
    while (s--)
      l[i++] = (short)k;
  }
  return 0;
}

int past_the_limit(int t, int i, int s) {
  char l[316] = {0};
  if (t < 0 || t > 316 || i < 0 || i > t || s < 0 || s > 9 || i + s > t) return 0;
  // CHECK: safe-c-core-sum.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  while (s >= 0) { l[i++] = 0; s--; }
  return 0;
}

int one_more_each_turn(int t, int i, int s) {
  char l[316] = {0};
  if (t < 0 || t > 316 || i < 0 || i > t || s < 0 || s > 9 || i + s > t) return 0;
  // CHECK: safe-c-core-sum.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  while (s > 0) { l[i] = 0; i += 2; s--; }
  return 0;
}

int only_on_one_arm(int t, int i, int s) {
  char l[316] = {0};
  if (t < 0 || t > 316 || i < 0 || i > t || s < 0 || s > 9 || i + s > t) return 0;
  // CHECK: safe-c-core-sum.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  while (s > 0) { l[i++] = 0; if (bits()) s--; }
  return 0;
}

int wraps(unsigned char *__counted_by(t) l, unsigned t, unsigned i, unsigned s) {
  if (i + s > t) return 0;
  // CHECK: safe-c-core-sum.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  while (s > 0) { l[i++] = 0; s--; }
  return 0;
}

int wraps_down(unsigned char *__counted_by(t) l, unsigned t, unsigned i, unsigned s) {
  if (t - i < s) return 0;
  // CHECK: safe-c-core-sum.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  while (s > 0) { l[i++] = 0; s--; }
  return 0;
}

int limit_moves(int t, int i, int s) {
  char l[316] = {0};
  if (t < 0 || t > 316 || i < 0 || i > t || s < 0 || s > 9 || i + s > t) return 0;
  // CHECK: safe-c-core-sum.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  while (s > 0) { l[i++] = 0; s--; if (bits()) s = 9; }
  return 0;
}

int swapped(int t, int i, int s) {
  char l[316] = {0};
  if (t < 0 || t > 316 || i < 0 || i > t || s < 0 || s > 9 || i + s > t) return 0;
  // CHECK: safe-c-core-sum.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  while (s > 0) { int k = i; i = s; s = k; l[i + 1] = 0; }
  return 0;
}

int narrow(unsigned char i, unsigned char s, int t) {
  char l[200] = {0};
  if (t < 0 || t > 200 || (unsigned char)(i + s) > t) return 0;
  // CHECK: safe-c-core-sum.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  while (s > 0) { l[i++] = 0; s--; }
  return 0;
}

int sum_from_another_turn(int t, int i, int s) {
  char l[316] = {0};
  if (t < 0 || t > 316 || i < 0 || s < 0 || s > 9 || i > t) return 0;
  int e = i + s;
  if (e > t) return 0;
  while (bits()) { s = bits(); if (s < 0 || s > 9) return 0; }
  // CHECK: safe-c-core-sum.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  if (s > 0) l[i] = 0;
  return 0;
}
