// A store through a pointer to a field place sets that place to the stored
// operand, keeps a place of the same base at a disjoint byte range, every
// slot's cell, and a pointer place of another base when the stored type
// cannot hold the place's struct and is not a pointer, and drops the rest; a
// call whose _Writes names such types keeps the place too; an incomplete type
// may hold anything. A fact holds a 64-bit type's range, so a size_t place's
// bound survives a join.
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

struct owner {
  unsigned cap;
  int *_Nullable __counted_by(cap) items;
};

int keeps_pointer(struct owner *o, unsigned *__counted_by(1) out, unsigned i) {
  if (!o->items)
    return 0;
  out[0] = 1;
  if (i >= o->cap)
    return 0;
  return o->items[i];
}

int drops_pointer(struct owner *o, struct owner *other, unsigned i) {
  if (!o->items)
    return 0;
  other->cap = 0;
  other->items = 0;
  if (i >= o->cap)
    return 0;
  // COMPARE: compare lost subscript {{.*}}safe-c-core-field-store.c:[[#DROPS:@LINE+1]]:10 'o->items[i]'
  return o->items[i];
}

struct mixed {
  unsigned char buf[8];
  int *_Nullable __counted_by(cap) items;
  unsigned cap;
};

int keeps_pointer_past_bytes(struct mixed *m, unsigned i, unsigned j) {
  if (!m->items)
    return 0;
  unsigned char *__counted_by(8) b = m->buf;
  if (j < 8)
    b[j] = 0xff;
  if (i >= m->cap)
    return 0;
  return m->items[i];
}

int keeps_pointer_bool_store(struct owner *o, _Bool *__counted_by(1) flag,
                             unsigned i) {
  if (!o->items)
    return 0;
  flag[0] = 1;
  if (i >= o->cap)
    return 0;
  return o->items[i];
}

struct other {
  char *_Nullable label;
};
void relabel(struct other *x) _Writes(x);

int keeps_pointer_other_struct(struct owner *o, struct other *x, unsigned i) {
  if (!o->items)
    return 0;
  relabel(x);
  if (i >= o->cap)
    return 0;
  return o->items[i];
}

struct opaque;
void reset_opaque(struct opaque *x) _Writes(x);

int drops_pointer_incomplete(struct owner *o, struct opaque *x, unsigned i) {
  if (!o->items)
    return 0;
  reset_opaque(x);
  if (i >= o->cap)
    return 0;
  // COMPARE: compare lost subscript {{.*}}safe-c-core-field-store.c:[[#OPAQUE:@LINE+1]]:10 'o->items[i]'
  return o->items[i];
}

struct link {
  int *_Nullable next;
};

unsigned long *_Nullable as_integer(struct link *l) {
  return (unsigned long *)&l->next;
}
// COMPARE: [[@LINE-2]]:{{[0-9]+}}: error: converting {{.*}} can treat memory as the wrong type

unsigned *_Nullable count_of(struct owner *o) {
  return &o->cap;
}
// COMPARE: [[@LINE-2]]:10: error: field referred to by '__counted_by_or_null' cannot be pointed to
// COMPARE: [[@LINE-3]]:14: error: 'cap' is the count of another field
// COMPARE: safe-c-core-field-store.c:[[#DROPS]]:10: error: dereference of nullable pointer
// COMPARE: safe-c-core-field-store.c:[[#OPAQUE]]:10: error: dereference of nullable pointer
