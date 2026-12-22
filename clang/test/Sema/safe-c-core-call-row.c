// A call's row: the library's free, calloc, abs and the rest of the old
// prover's list write at most a block they allocate or free, their own state
// and errno, so a place kept across one stays unless it may be errno's bytes
// (a place whose base has no known bounds wider than an int).
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=unproven --implicit-check-not=error:

#include "Inputs/safe-c-core-call-row-types.h"

typedef __SIZE_TYPE__ size_t;

void my_free(void *_Owned _Nullable p);

struct vec {
  size_t cap;
  int *_Owned _Nullable __counted_by(cap) p;
  size_t len;
} _Invariant(len <= cap);

// CHECK-LABEL: core replace
// CHECK: call free({{%[0-9]+}}) writes errno library-fact{{$}}
int replace(struct vec *v, int *_Owned _Nullable __counted_by(cap) fresh,
            size_t cap) {
  v->len = 0;
  free(_Take(v->p));
  _Set(v->p, v->cap, fresh, cap);
  return 1;
}

struct pool {
  int *_Owned _Nullable __counted_by(cap) slots;
  unsigned cap, used;
} _Invariant(used <= cap);

int narrow_fields(struct pool *p, int *_Owned _Nullable __counted_by(cap) fresh,
                  unsigned cap) {
  p->used = 0;
  free(_Take(p->slots));
  _Set(p->slots, p->cap, fresh, cap);
  return 1;
}

// CHECK-LABEL: core program_free
// CHECK: call my_free({{%[0-9]+}}){{$}}
int program_free(struct vec *v, int *_Owned _Nullable __counted_by(cap) fresh,
                 size_t cap) {
  v->len = 0;
  my_free(_Take(v->p));
  // COMPARE: safe-c-core-call-row.c:[[@LINE+1]]:3: error: Safe C cannot prove 'v->len <= (cap)'
  _Set(v->p, v->cap, fresh, cap);
  return 1;
}

int errno_kept(int *__counted_by(8) a, int *_Owned _Nullable q) {
  int *e = __error();
  *e = 3;
  free(q);
  // COMPARE: safe-c-core-call-row.c:[[@LINE+1]]:10: error: Safe C cannot prove
  return a[*e];
}

int errno_bytes(int *__counted_by(8) a, int *_Owned _Nullable q) {
  unsigned char *c = (unsigned char *)__error();
  c[0] = 3;
  free(q);
  // COMPARE: safe-c-core-call-row.c:[[@LINE+1]]:10: error: Safe C cannot prove
  return a[c[0]];
}

struct word {
  int v;
};

int same_size_struct(int *__counted_by(8) a, int *_Owned _Nullable q) {
  struct word *s = (struct word *)__error();
  s->v = 3;
  free(q);
  // COMPARE: compare lost subscript {{.*}}safe-c-core-call-row.c:[[@LINE+1]]:10 'a[s->v]'
  return a[s->v];
}

struct pair {
  int a;
  int b;
};

int wide_base(int *__counted_by(8) a, struct pair *s, int *_Owned _Nullable q) {
  s->a = 3;
  free(q);
  return a[s->a];
}

int wide_cast(int *__counted_by(8) a, int *_Owned _Nullable q) {
  // COMPARE: safe-c-core-call-row.c:[[@LINE+2]]:13: error: converting 'int *__single _Nonnull' to 'long *'
  // COMPARE: safe-c-core-call-row.c:[[@LINE+1]]:13: error: 'long' needs stricter alignment than 'int' has
  long *w = (long *)__error();
  // COMPARE: safe-c-core-call-row.c:[[@LINE+1]]:3: error: Safe C cannot prove '*w' is in bounds
  *w = 3;
  free(q);
  // COMPARE: safe-c-core-call-row.c:[[@LINE+4]]:10: error: Safe C cannot prove '0 <= *w && *w < 8'
  // COMPARE: safe-c-core-call-row.c:[[@LINE+3]]:12: error: Safe C cannot prove '*w' is in bounds
  // COMPARE: compare gained subscript {{.*}}safe-c-core-call-row.c:[[@LINE+2]]:10 'a[*w]'
  // COMPARE: compare gained deref {{.*}}safe-c-core-call-row.c:[[@LINE+1]]:12 '*w'
  return a[*w];
}

struct one {
  unsigned used;
};

int one_word_param(int *__counted_by(8) a, struct one *p,
                   int *_Owned _Nullable q) {
  p->used = 3;
  free(q);
  // COMPARE: compare lost subscript {{.*}}safe-c-core-call-row.c:[[@LINE+1]]:10 'a[p->used]'
  return a[p->used];
}

// CHECK-LABEL: core grow
// CHECK: call calloc({{%[0-9]+}}, 4) writes errno library-fact{{$}}
int grow(struct vec *v) {
  if (v->len > 1000)
    return 0;
  size_t cap = v->len * 2 + 8;
  int *_Owned _Nullable bigger = calloc(cap, sizeof(int));
  if (!bigger)
    return 0;
  size_t len = v->len;
  v->len = 0;
  free(_Take(v->p));
  _Set(v->p, v->cap, bigger, cap);
  v->len = len;
  return 1;
}

int grow_unbounded(struct vec *v) {
  size_t cap = v->len * 2 + 8;
  int *_Owned _Nullable bigger = calloc(cap, sizeof(int));
  if (!bigger)
    return 0;
  size_t len = v->len;
  v->len = 0;
  free(_Take(v->p));
  _Set(v->p, v->cap, bigger, cap);
  // COMPARE: safe-c-core-call-row.c:[[@LINE+1]]:10: error: Safe C cannot prove 'len <= v->cap'
  v->len = len;
  return 1;
}

// CHECK-LABEL: core across_abs
// CHECK: call abs({{%[0-9]+}}) writes errno library-fact{{$}}
int across_abs(struct pair *s, int *__counted_by(8) a, int c) {
  if (c < -100 || c > 100)
    return 0;
  s->a = 3;
  int d = abs(c);
  return a[s->a] + d;
}

int left_factor(struct vec *v) {
  if (v->len > 1000)
    return 0;
  size_t len = v->len;
  size_t cap = 2 * len + 8;
  int *_Owned _Nullable bigger = calloc(cap, sizeof(int));
  if (!bigger)
    return 0;
  bigger[len] = 1;
  free(bigger);
  return 1;
}

int negative_factor(int *__counted_by(n) a, long n, long x) {
  if (x < -1000 || x > -1)
    return 0;
  long r = x * 2;
  if (r >= x)
    return 0;
  // COMPARE: safe-c-core-call-row.c:[[@LINE+1]]:10: error: Safe C cannot prove
  return a[n + 5];
}
