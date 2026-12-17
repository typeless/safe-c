// A counted pointer read again: its count annotation's assume records the
// bytes it holds under its held term, and a narrow to exactly those bytes
// passes, null or in bounds as its source is, where the pointer's own value
// cannot show it (a second read before the null test, a join of a grown and
// an old buffer).
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=unproven --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;
void *_Owned _Nullable calloc(size_t n, size_t k);
void free(void *_Owned _Nullable p);

struct vec {
  size_t cap;
  int *_Owned _Nullable __counted_by(cap) p;
  size_t len;
} _Invariant(len <= cap);

int read_then_test(struct vec *v, size_t i) {
  int *_Nullable first = v->p;
  (void)first;
  if (!v->p || i >= v->cap)
    return 0;
  return v->p[i];
}

int tested_in_sequence(struct vec *v, int x) {
  if (!v->p || v->len >= v->cap) {
    if (v->len > 100)
      return 0;
  }
  if (!v->p || v->len >= v->cap)
    return 0;
  size_t i = v->len;
  v->p[i] = x;
  return 1;
}

int grow_then_store(struct vec *v, int x) {
  if (!v->p || v->len >= v->cap) {
    size_t cap = 8;
    int *_Owned _Nullable bigger = calloc(cap, sizeof(int));
    if (!bigger)
      return 0;
    size_t len = v->len;
    v->len = 0;
    free(_Take(v->p));
    // COMPARE: safe-c-core-held-narrow.c:[[@LINE+1]]:5: error: Safe C cannot prove 'v->len <= (cap)'
    _Set(v->p, v->cap, bigger, cap);
    v->len = len < cap ? len : 0;
  }
  if (!v->p || v->len >= v->cap)
    return 0;
  size_t i = v->len;
  v->p[i] = x;
  return 1;
}

int param_signed(int *_Nullable __counted_by(n) p, int n, int i) {
  if (!p || i < 0 || i >= n)
    return 0;
  return p[i];
}

int read_then_test_past(struct vec *v, size_t i) {
  int *_Nullable first = v->p;
  (void)first;
  if (!v->p || i > v->cap)
    return 0;
  // COMPARE: safe-c-core-held-narrow.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  return v->p[i];
}

int grow_then_store_other(struct vec *v, struct vec *o, int x) {
  if (!v->p || v->len >= v->cap) {
    if (v->len > 100)
      return 0;
  }
  if (!v->p || v->len >= v->cap)
    return 0;
  size_t i = v->len;
  if (!o->p)
    return 0;
  // COMPARE: safe-c-core-held-narrow.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  o->p[i] = x;
  return 1;
}

struct str {
  const char *__counted_by(n) p;
  size_t n;
};

int own_bytes_first(size_t i) {
  char buf[8] = {0};
  const char *w = buf;
  struct str c = {w, 4};
  int k = c.n ? c.p[0] : 0;
  if (i < 8)
    k += w[i];
  return k;
}
