// The count of what a function returns does not wrap where that function's bounds are checked at run time either: the
// check of a return traps where the arithmetic of its count wraps.
// RUN: %clang_cc1 -fsyntax-only -verify -fsafe-c -fbounds-safety -fnullability-safety -fnullability-default=nonnull \
// RUN:   -include safec.h %s
// expected-no-diagnostics

typedef __SIZE_TYPE__ size_t;
typedef unsigned char u8;
#define UINT_MAX (__INT_MAX__ * 2u + 1)
u8 *_Nullable __sized_by_or_null(n) take(size_t n);

static u8 *_Nullable __sized_by_or_null(a *b) at_run_time(unsigned a, unsigned b) {
  return take(a * b);
}

__bounds_proven static u8 *_Nullable __sized_by_or_null(a *b) proven(unsigned a, unsigned b) {
  if (a == 0 || b == 0 || a > UINT_MAX / b)
    return 0;
  return take(a * b);
}

__bounds_proven void use_at_run_time(unsigned x, unsigned y) {
  if (x <= 0 || y <= 0)
    return;
  u8 *_Nullable __indexable p = at_run_time(x, y);
  if (!p)
    return;
  for (unsigned j = 0; j < y; ++j)
    for (unsigned i = 0; i < x; ++i)
      p[j * x + i] = 0;
}

__bounds_proven void use_proven(unsigned x, unsigned y) {
  if (x <= 0 || y <= 0)
    return;
  u8 *_Nullable __indexable p = proven(x, y);
  if (!p)
    return;
  for (unsigned j = 0; j < y; ++j)
    for (unsigned i = 0; i < x; ++i)
      p[j * x + i] = 0;
}
