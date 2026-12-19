// A copy of a struct that holds a union writes only objects of its type,
// outside __unsafe code: a field an _Invariant names keeps its value unless
// the copied type may hold the field's struct.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=unproven --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;

struct value {
  int kind;
  union {
    int truth;
    double number;
  };
};

struct values {
  size_t cap;
  struct value *_Owned _Nullable __counted_by(cap) p;
  size_t len;
} _Invariant(len <= cap);

int pop(struct values *v, struct value *out) {
  if (!v->p || v->len == 0)
    return 0;
  struct value x = v->p[v->len - 1];
  v->len--;
  *out = x;
  return 1;
}

struct holder {
  struct values v;
  union {
    int a;
    float b;
  } u;
};

void copied_over(struct holder *h, struct holder *other) {
  if (h->v.len == 0)
    return;
  *h = *other;
  // COMPARE: safe-c-core-union-copy.c:[[@LINE+1]]:11: error: Safe C cannot prove
  h->v.len--;
}
