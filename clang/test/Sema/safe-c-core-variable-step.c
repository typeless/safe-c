// A pointer or an index that a loop steps by a variable is related to the
// loop's counter: `p - n * i` keeps the value `p` enters with.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not=error:

typedef unsigned char u8;
#define SMALL(n, w) ((n) >= 1 && (n) <= 4 && (w) >= 1 && (w) <= 4096)

void row(u8 *__counted_by(n * w) q, int n, int w) {
  if (!SMALL(n, w))
    return;
  u8 *__indexable p = q;
  for (int i = 0; i < w; ++i) {
    p[0] = 1;
    p[n - 1] = 1;
    p += n;
  }
}
void in_header(u8 *__counted_by(n * w) q, int n, int w) {
  if (!SMALL(n, w))
    return;
  u8 *__indexable p = q;
  for (int i = 0; i < w; ++i, p += n)
    p[0] = 1;
}
void fixed_part(u8 *__counted_by(n * w) q, int n, int w) {
  if (!SMALL(n, w) || n < 3)
    return;
  u8 *__indexable p = q;
  for (int i = 0; i < w; ++i, p += n)
    p[2] = 1;
}
void rows(u8 *__counted_by(n * w * h) q, int n, int w, int h) {
  if (!SMALL(n, w) || h < 1 || h > 4096)
    return;
  for (int j = 0; j < h; ++j) {
    u8 *__indexable p = q + n * w * j;
    for (int i = 0; i < w; ++i) {
      p[0] = 1;
      p += n;
    }
  }
}
void index_steps(u8 *__counted_by(n * w) q, int n, int w) {
  if (!SMALL(n, w))
    return;
  int k = 0;
  for (int i = 0; i < w; ++i) {
    q[k] = 1;
    k += n;
  }
}
void two_edges(u8 *__counted_by(n * w) q, int n, int w, int c) {
  if (!SMALL(n, w))
    return;
  u8 *__indexable p = q;
  for (int i = 0; i < w; ++i, p += n) {
    if (i == c)
      continue;
    p[0] = 1;
  }
}
void ints(int *__counted_by(n * w) q, int n, int w) {
  if (!SMALL(n, w))
    return;
  int *__indexable p = q;
  for (int i = 0; i < w; ++i, p += n)
    p[0] = 1;
}
void from_constant(u8 *__counted_by(n * w + 5) q, int n, int w) {
  if (!SMALL(n, w))
    return;
  int k = 5, five = 5;
  for (int i = 0; i < w; ++i) {
    q[k] = 1;
    k = five + k;
  }
  // CHECK: [[@LINE-3]]:{{[0-9]+}}: error: Safe C cannot prove 'k < n * w + 5'
}

void one_past(u8 *__counted_by(n * w) q, int n, int w) {
  if (!SMALL(n, w))
    return;
  u8 *__indexable p = q;
  for (int i = 0; i < w; ++i, p += n)
    p[n] = 1;
    // CHECK: [[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[n]'
}
void row_too_many(u8 *__counted_by(n * w) q, int n, int w) {
  if (!SMALL(n, w))
    return;
  u8 *__indexable p = q;
  for (int i = 0; i <= w; ++i) {
    p[0] = 1;
    // CHECK: [[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[0]'
    p += n;
  }
}
void step_changes(u8 *__counted_by(n * w) q, int n, int w) {
  if (!SMALL(n, w))
    return;
  u8 *__indexable p = q;
  int s = n;
  for (int i = 0; i < w; ++i) {
    p[0] = 1;
    // CHECK: [[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[0]'
    p += s;
    // CHECK: [[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove 'p += s'
    s = 4;
  }
}
void counter_skips(u8 *__counted_by(n * w) q, int n, int w, int c) {
  if (!SMALL(n, w))
    return;
  u8 *__indexable p = q;
  for (int i = 0; i < w;) {
    p[0] = 1;
    // CHECK: [[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[0]'
    p += n;
    // CHECK: [[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove 'p += n'
    if (i != c)
      ++i;
  }
}
void other_step(u8 *__counted_by(n * w) q, int n, int m, int w, int c) {
  if (!SMALL(n, w) || m < 0 || m > 4)
    return;
  u8 *__indexable p = q;
  for (int i = 0; i < w; ++i) {
    p[0] = 1;
    // CHECK: [[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[0]'
    if (i == c)
      p += m;
      // CHECK: [[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove 'p += m'
    else
      p += n;
      // CHECK: [[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove 'p += n'
  }
}
void starts_at_one(u8 *__counted_by(n * w) q, int n, int w) {
  if (!SMALL(n, w))
    return;
  u8 *__indexable p = q + n;
  for (int i = 0; i < w; ++i) {
    p[0] = 1;
    // CHECK: [[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[0]'
    p += n;
  }
}
void narrow_counter(u8 *__counted_by(n * w) q, int n, int w) {
  if (!SMALL(n, w))
    return;
  u8 *__indexable p = q;
  for (u8 i = 0; i < w; ++i) {
    p[0] = 1;
    // CHECK: [[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[0]'
    p += n;
    // CHECK: [[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove 'p += n'
  }
}
void narrow_index(u8 *__counted_by(n * w) q, int n, int w) {
  if (!SMALL(n, w))
    return;
  signed char k = 0;
  for (int i = 0; i < w; ++i) {
    q[k] = 1;
    // CHECK: [[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove
    k += n;
  }
}
