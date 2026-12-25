// The count of what a function returns does not wrap where the function is
// defined here and each of its returns is checked: the check of a return's size
// covers the arithmetic of its count.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;
typedef unsigned char u8;
#define INT_MAX __INT_MAX__
#define UINT_MAX (__INT_MAX__ * 2u + 1)
u8 *_Nullable __sized_by_or_null(n) take(size_t n);

static u8 *_Nullable __sized_by_or_null(a * b * c + add) inlined(int a, int b, int c, int add) {
  if (a < 0 || b < 0 || c < 0 || add < 0)
    return 0;
  if (b != 0 && a > INT_MAX / b)
    return 0;
  if (c != 0 && a * b > INT_MAX / c)
    return 0;
  if (a * b * c > INT_MAX - add)
    return 0;
  return take(a * b * c + add);
}

static u8 *_Nullable __sized_by_or_null(a * b * c + add) positive(int a, int b, int c, int add) {
  if (a <= 0 || b <= 0 || c <= 0 || add < 0)
    return 0;
  if (a > INT_MAX / b)
    return 0;
  if (a * b > INT_MAX / c)
    return 0;
  if (a * b * c > INT_MAX - add)
    return 0;
  return take(a * b * c + add);
}

void signs_known(int x, int y, int n) {
  if (x <= 0 || y <= 0 || n <= 0)
    return;
  u8 *_Nullable __indexable p = positive(x, y, n, 0);
  if (!p)
    return;
  for (int j = 0; j < y; ++j)
    for (int i = 0; i < x; ++i)
      for (int k = 0; k < n; ++k)
        p[(j * x + i) * n + k] = 0;
}

void limits_known(int x, int y, int n) {
  if (x <= 0 || y <= 0 || n <= 0 || x > INT_MAX / y || x * y > INT_MAX / n)
    return;
  u8 *_Nullable __indexable p = positive(x, y, n, 0);
  if (!p)
    return;
  for (int j = 0; j < y; ++j)
    for (int i = 0; i < x; ++i)
      for (int k = 0; k < n; ++k)
        p[(j * x + i) * n + k] = 0;
}

static u8 *_Nullable __sized_by_or_null(a *b) two(int a, int b) {
  if (a <= 0 || b <= 0 || a > INT_MAX / b)
    return 0;
  return take(a * b);
}

void two_signs(int x, int y) {
  if (x <= 0 || y <= 0)
    return;
  u8 *_Nullable __indexable p = two(x, y);
  if (!p)
    return;
  for (int j = 0; j < y; ++j)
    for (int i = 0; i < x; ++i)
      p[j * x + i] = 0;
}

void three_c4(int x, int y) {
  if (x <= 0 || y <= 0)
    return;
  u8 *_Nullable __indexable p = positive(x, y, 4, 0);
  if (!p)
    return;
  for (int j = 0; j < y; ++j)
    for (int i = 0; i < x; ++i)
      p[(j * x + i) * 4 + 3] = 0;
}

static u8 *_Nullable __sized_by_or_null(a *b) checked(unsigned a, unsigned b) {
  if (a == 0 || b == 0 || a > UINT_MAX / b)
    return 0;
  return take(a * b);
}

void use_checked(unsigned x, unsigned y) {
  if (x <= 0 || y <= 0)
    return;
  u8 *_Nullable __indexable p = checked(x, y);
  if (!p)
    return;
  for (unsigned j = 0; j < y; ++j)
    for (unsigned i = 0; i < x; ++i)
      p[j * x + i] = 0;
}

void not_tested(unsigned x, unsigned y) {
  if (x <= 0 || y <= 0)
    return;
  u8 *_Nullable __indexable p = checked(x, y);
  u8 *_Nullable __indexable r = take(x * y);
  if (!r)
    return;
  for (unsigned j = 0; j < y; ++j)
    for (unsigned i = 0; i < x; ++i)
      r[j * x + i] = 0;
      // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove
}

void null_there(unsigned x, unsigned y) {
  if (x <= 0 || y <= 0)
    return;
  u8 *_Nullable __indexable p = checked(x, y);
  u8 *_Nullable __indexable r = take(x * y);
  if (!r)
    return;
  if (p)
    return;
  for (unsigned j = 0; j < y; ++j)
    for (unsigned i = 0; i < x; ++i)
      r[j * x + i] = 0;
      // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove
}

void pointer_changed(unsigned x, unsigned y) {
  if (x <= 0 || y <= 0)
    return;
  u8 *_Nullable __indexable p = checked(x, y);
  u8 *_Nullable __indexable r = take(x * y);
  if (!r)
    return;
  p = r;
  if (!p)
    return;
  for (unsigned j = 0; j < y; ++j)
    for (unsigned i = 0; i < x; ++i)
      r[j * x + i] = 0;
      // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove
}

void operand_changed(unsigned x, unsigned y, unsigned z) {
  if (x <= 0 || y <= 0)
    return;
  u8 *_Nullable __indexable p = checked(x, y);
  x = z;
  u8 *_Nullable __indexable r = take(x * y);
  if (!r)
    return;
  if (!p)
    return;
  for (unsigned j = 0; j < y; ++j)
    for (unsigned i = 0; i < x; ++i)
      r[j * x + i] = 0;
      // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove
}

void one_path(unsigned x, unsigned y, unsigned z) {
  if (x <= 0 || y <= 0)
    return;
  u8 *_Nullable __indexable p = take(16);
  if (z > 5)
    p = checked(x, y);
  u8 *_Nullable __indexable r = take(x * y);
  if (!r)
    return;
  if (!p)
    return;
  for (unsigned j = 0; j < y; ++j)
    for (unsigned i = 0; i < x; ++i)
      r[j * x + i] = 0;
      // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove
}

void tested(unsigned x, unsigned y) {
  if (x <= 0 || y <= 0)
    return;
  u8 *_Nullable __indexable p = checked(x, y);
  u8 *_Nullable __indexable r = take(x * y);
  if (!r)
    return;
  if (!p)
    return;
  for (unsigned j = 0; j < y; ++j)
    for (unsigned i = 0; i < x; ++i)
      r[j * x + i] = 0;
}

__unsafe static u8 *_Nullable __sized_by_or_null(a *b) raw(int a, int b) {
  return take(16);
}

void use(int x, int y) {
  if (x <= 0 || y <= 0)
    return;
  u8 *_Nullable __indexable p = raw(x, y);
  if (!p)
    return;
  for (int j = 0; j < y; ++j)
    for (int i = 0; i < x; ++i)
      p[j * x + i] = 0;
      // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove
}

static u8 *_Nullable __sized_by_or_null(a *b) block(unsigned a, unsigned b) {
  __unsafe {
    return take(a * b);
  }
}

void use_block(unsigned x, unsigned y) {
  if (x <= 0 || y <= 0)
    return;
  u8 *_Nullable __indexable p = block(x, y);
  if (!p)
    return;
  for (unsigned j = 0; j < y; ++j)
    for (unsigned i = 0; i < x; ++i)
      p[j * x + i] = 0;
      // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove
}

static u8 *_Nullable __sized_by_or_null(a *b) later(unsigned a, unsigned b);
void use_later(unsigned x, unsigned y) {
  if (x <= 0 || y <= 0)
    return;
  u8 *_Nullable __indexable p = later(x, y);
  if (!p)
    return;
  for (unsigned j = 0; j < y; ++j)
    for (unsigned i = 0; i < x; ++i)
      p[j * x + i] = 0;
      // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove
}
static u8 *_Nullable __sized_by_or_null(a *b) later(unsigned a, unsigned b) {
  if (a == 0 || b == 0 || a > UINT_MAX / b)
    return 0;
  return take(a * b);
}
static u8 *_Nullable __sized_by_or_null(a *b) wraps(unsigned a, unsigned b) {
  return take(a * b);
  // CHECK: :[[@LINE-1]]:10: error: Safe C cannot prove
}

static u8 *_Nullable __sized_by_or_null(a *b) legacy_body(unsigned a, unsigned b)
#include "Inputs/safe-c-returned-size-body.h"

void use_legacy_body(unsigned x, unsigned y) {
  if (x <= 0 || y <= 0)
    return;
  u8 *_Nullable __indexable p = legacy_body(x, y);
  if (!p)
    return;
  for (unsigned j = 0; j < y; ++j)
    for (unsigned i = 0; i < x; ++i)
      p[j * x + i] = 0;
      // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove
}
