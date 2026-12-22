// A pointer to a struct that ends in a counted array, given bounds by its
// count, spans the struct up to the array, and is null or does.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

#include "Inputs/safe-c-static-bounds-libc-types.h"

struct f {
  int n;
  int a[__counted_by(n)];
};
struct f *_Owned _Nullable mk(int n);

int count_of_made(void) {
  struct f *_Owned _Nullable p = mk(4);
  if (!p)
    return 0;
  int r = p->n;
  free(p);
  return r;
}

int element_tested(struct f *p) { return p->n > 2 ? p->a[2] : 0; }

void count_set(void) {
  struct f *_Owned _Nullable p = mk(4);
  if (!p)
    return;
  p->n = 1;
  free(p);
}

int count_of_another(struct f *p, struct f *q) {
  int m = q->n;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '2 < p->n' for 'p->a[2]' ('p->a' holds 'p->n' elements)
  return m > 2 ? p->a[2] : 0;
}
