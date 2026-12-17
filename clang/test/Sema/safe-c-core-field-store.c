// A store through a pointer to a field place sets that place to the stored
// operand, keeps a place of the same base at a disjoint byte range and every
// slot's cell, and drops the rest. A fact holds a 64-bit type's range, so a
// size_t place's bound survives a join.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=unproven --implicit-check-not=error:

struct pair {
  int n;
  int k;
};

void touch(void);

int readback(struct pair *p) {
  int a[4] = {0};
  p->n = 2;
  return a[p->n];
}

int readback_past(struct pair *p) {
  int a[4] = {0};
  p->n = 4;
  // COMPARE: safe-c-core-field-store.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  return a[p->n];
}

int across_slot(struct pair *p) {
  int a[4] = {0};
  int i;
  p->n = 2;
  i = 1;
  return a[p->n] + i;
}

int other_field(struct pair *p) {
  int a[4] = {0};
  if (p->n >= 0 && p->n < 4) {
    p->k = 9;
    return a[p->n];
  }
  return 0;
}

int across_call(struct pair *p) {
  int a[4] = {0};
  p->n = 2;
  touch();
  // COMPARE: safe-c-core-field-store.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  return a[p->n];
}

union bytes {
  int n;
  unsigned char c[4];
};

struct holder {
  int n;
  union bytes u;
};

int overlap(struct holder *q) {
  int a[4] = {0};
  if (q->u.n >= 0 && q->u.n < 4) {
    q->u.c[1] = 9;
    // COMPARE: safe-c-core-field-store.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
    return a[q->u.n];
  }
  return 0;
}

struct ordered {
  unsigned a;
  unsigned b;
} _Invariant(a <= b);

void raise(struct ordered *t) {
  if (t->a < t->b)
    t->a++;
}

void reset(struct ordered *t) { t->a = 0; }

struct wide {
  __SIZE_TYPE__ cap;
  __SIZE_TYPE__ len;
} _Invariant(len <= cap);

int grow(struct wide *v) {
  if (v->len >= v->cap)
    return 0;
  v->len++;
  return 1;
}

struct signed_wide {
  long cap;
  long len;
} _Invariant(len <= cap);

int grow_signed(struct signed_wide *v) {
  if (v->len >= v->cap)
    return 0;
  v->len++;
  return 1;
}

struct cursor {
  const unsigned char *_Static __counted_by(length) content;
  __SIZE_TYPE__ length;
  __SIZE_TYPE__ offset;
};

void skip(struct cursor *const b) {
  if (!(b->offset + 0 < b->length))
    return;
  while (b->offset + 0 < b->length && b->content[b->offset] <= 32)
    b->offset++;
}

void skip_through_pointer(struct cursor *const b) {
  if (!(b->offset + 0 < b->length))
    return;
  while (b->offset + 0 < b->length && (b->content + b->offset)[0] <= 32)
    b->offset++;
}
