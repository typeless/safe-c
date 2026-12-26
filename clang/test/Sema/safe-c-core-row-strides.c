// The rows of a buffer: a row number at most a constant, rows of `w + 1`
// elements, and a parameter's range that a nested loop keeps.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not=error:

typedef unsigned char u8;
typedef unsigned int u32;
#define SMALL(w) ((w) >= 1 && (w) <= 100000000)

void two_rows(u8 *__counted_by(2 * w) q, u32 w, u32 h) {
  if (!SMALL(w))
    return;
  for (u32 j = 0; j < h; ++j) {
    u8 *__indexable now = q + (j & 1) * w;
    u8 *__indexable then = q + (~j & 1) * w;
    for (u32 k = 0; k < w; ++k)
      now[k] = then[k];
  }
}
void row_at_most_1(u8 *__counted_by(2 * w) q, u32 w, u32 b) {
  if (!SMALL(w) || b > 1)
    return;
  for (u32 k = 0; k < w; ++k)
    q[b * w + k] = 1;
}
int rows_with_a_header(const u8 *__counted_by((w + 1) * h) q, u32 w, u32 h) {
  if (!SMALL(w) || h > 4)
    return 0;
  int t = 0;
  for (u32 j = 0; j < h; ++j) {
    const u8 *__indexable row = q + (w + 1) * j;
    t += row[0];
    for (u32 k = 0; k < w; ++k)
      t += row[k + 1];
  }
  return t;
}
static void at_most(int a, int b) _Pre(a <= b) {
  (void)a;
  (void)b;
}
void range_from_a_pre(int d, u32 h, u32 m) _Pre(1 <= d) {
  int b = d == 16 ? 2 : 1;
  for (u32 j = 0; j < h; ++j) {
    at_most(b, 2);
    if (d == 1)
      for (u32 i = 0; i < m; ++i)
        ;
  }
}
void range_from_a_test(int d, u32 h, u32 m) {
  if (d < 1)
    return;
  int b = d == 16 ? 2 : 1;
  for (u32 j = 0; j < h; ++j) {
    at_most(b, 2);
    if (d == 1)
      for (u32 i = 0; i < m; ++i)
        ;
  }
}

void third_row(u8 *__counted_by(2 * w) q, u32 w, u32 b) {
  if (!SMALL(w) || b > 2)
    return;
  for (u32 k = 0; k < w; ++k)
    // CHECK: :[[#@LINE+1]]:5: error:
    q[b * w + k] = 1;
}
void one_past_the_row(u8 *__counted_by(2 * w) q, u32 w, u32 b) {
  if (!SMALL(w) || b > 1)
    return;
  for (u32 k = 0; k <= w; ++k)
    // CHECK: :[[#@LINE+1]]:5: error:
    q[b * w + k] = 1;
}
int past_the_header_rows(const u8 *__counted_by((w + 1) * h) q, u32 w, u32 h) {
  if (!SMALL(w) || h > 4)
    return 0;
  int t = 0;
  for (u32 j = 0; j < h; ++j)
    for (u32 k = 0; k < w; ++k)
      // CHECK: :[[#@LINE+1]]:12: error:
      t += q[(w + 1) * j + k + 2];
  return t;
}
int row_size_wraps(const u8 *__counted_by((w + 1) * h) q, u32 w, u32 h) {
  if (w < 1 || h > 4)
    return 0;
  int t = 0;
  for (u32 j = 0; j < h; ++j)
    for (u32 k = 0; k < w; ++k)
      // CHECK: :[[#@LINE+1]]:12: error:
      t += q[(w + 1) * j + k];
  return t;
}
void range_too_small(int d, u32 h, u32 m) _Pre(1 <= d) {
  int b = d == 16 ? 2 : 1;
  for (u32 j = 0; j < h; ++j) {
    // CHECK: :[[#@LINE+1]]:5: error:
    at_most(b, 1);
    if (d == 1)
      for (u32 i = 0; i < m; ++i)
        ;
  }
}
void shifted_factor_alone(int w, int x) {
  if (w < 1 || w > 6 || x < 0 || x > 1)
    return;
  char b[12];
  // CHECK: :[[#@LINE+1]]:3: error:
  b[(1 - x) * (w + 20)] = 1;
}
void shifted_down_alone(int w, int x) {
  if (w < 1 || w > 6 || x < 0 || x > 1)
    return;
  char b[12];
  // CHECK: :[[#@LINE+1]]:3: error:
  b[(1 - x) * (w - 255)] = 1;
}
