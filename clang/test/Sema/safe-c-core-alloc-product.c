// A C library allocator with alloc_size(n, m) returns null when n * m bytes
// do not fit, so a result that is not null holds the whole product: with m a
// constant, n is at most the largest object's bytes over m.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=unproven --implicit-check-not=error:

#include "Inputs/safe-c-core-call-row-types.h"

typedef __SIZE_TYPE__ size_t;

struct span {
  size_t at, len;
};

void get(size_t i, struct span *out);

int filled(size_t n) {
  struct span *_Owned _Nullable a = calloc(n, sizeof(struct span));
  if (a)
    for (size_t i = 0; i < n; i++)
      a[i].at = 0;
  free(a);
  return 0;
}

int copied(size_t n) {
  struct span *_Owned _Nullable a = calloc(n, sizeof(struct span));
  struct span *_Owned _Nullable b = calloc(n, sizeof(struct span));
  if (a && b)
    for (size_t i = 0; i < n; i++)
      get(i, &a[i]), b[i] = a[i];
  free(a);
  free(b);
  return 0;
}

int size_unknown(size_t n, size_t m) {
  unsigned char *_Owned _Nullable a = calloc(n, m);
  if (a)
    for (size_t i = 0; i < n; i++)
      // COMPARE: safe-c-core-alloc-product.c:[[@LINE+1]]:7: error: Safe C cannot prove
      a[i] = 0;
  free(a);
  return 0;
}
