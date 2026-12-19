// A store through a pointer whose type cannot hold a struct with an invariant
// is not unsequenced with an increment of one of the struct's invariant
// fields, outside __unsafe code: no such pointer reaches the field.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=unproven --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;

typedef struct _View {
  unsigned char *__counted_by(cap) buf;
  size_t cap;
  size_t n;
} _Invariant(n <= cap) out;

void push(out *o, unsigned char c) {
  if (o->n < o->cap)
    o->buf[o->n++] = c;
}

void count_stored(size_t *__counted_by(1) q, out *o) {
  if (o->n < o->cap)
    q[0] = o->n++;
}

struct plain {
  size_t n;
};

int plain_field(struct plain *p, unsigned char *__counted_by(1) b,
                const int *__counted_by(4) a) {
  if (p->n < 3) {
    b[0 * p->n++] = 1;
    // COMPARE: safe-c-core-unsequenced-invariant.c:[[@LINE+1]]:12: error: Safe C cannot prove
    return a[p->n];
  }
  return 0;
}

__unsafe size_t byte_view(out *o, unsigned char c) {
  unsigned char *q = (unsigned char *)&o->n;
  if (o->n >= o->cap)
    return 0;
  // COMPARE: compare lost inv-write {{.*}}safe-c-core-unsequenced-invariant.c:[[@LINE+1]]:10 'o->n++'
  return o->n++ + (q[0] = c);
}
