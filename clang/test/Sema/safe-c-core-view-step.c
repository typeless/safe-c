// A counted pointer advances by k while its count drops by k.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare -mllvm -safe-c-ownership=false %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

typedef long unsigned int size_t;
struct _View sp {
  int *__counted_by(n) p;
  size_t n;
};
struct _View sb {
  char *__counted_by(n) p;
  size_t n;
};

void advance_dbk_a1(struct sp *s, size_t k) {
  if (k > s->n)
    return;
  s->p = s->p + k;
  s->n = s->n - k;
}

void advance_dbk_a2(struct sb *s, size_t k) {
  if (k > s->n)
    return;
  s->p = s->p + k;
  s->n = s->n - k;
}

void advance_dbk_a3(struct sp *s, size_t k) {
  size_t n = s->n;
  if (k > n)
    return;
  s->p = s->p + k;
  s->n = n - k;
}

void advance_dbk_a4(struct sp *s, unsigned k) {
  if (k > s->n)
    return;
  s->p = s->p + k;
  s->n = s->n - k;
}

int advance_dbk_a5(int *__counted_by(n) p, size_t n, size_t k) {
  if (k >= n)
    return 0;
  int *__bidi_indexable q = p + k;
  return *q;
}

void advance_dbk_a6(struct sp *s, size_t k) {
  if (k > s->n || k > 1000)
    return;
  s->p = s->p + k;
  s->n = s->n - k;
}

void advance_dbk_n1(struct sp *s, size_t k) {
  s->p = s->p + k;
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove
  s->n = s->n - k;
}
