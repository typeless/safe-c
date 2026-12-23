// A store keeps the place of a field an _Invariant names unless the object it
// writes within, the struct whose member its lvalue names or else the
// lvalue's type, may hold the field's struct; in an __unsafe region it keeps
// none.
// A pointer stored into a local struct keeps the struct's numbers.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h %s 2>&1 | FileCheck %s \
// RUN:   --check-prefix=COMPARE --implicit-check-not=error:

struct v {
  unsigned len, cap;
  int *_Nullable __counted_by(cap) p;
} _Invariant(len <= cap);

int copy(struct v *v, int *__counted_by(n) out, unsigned n) {
  if (v->len > n)
    return 0;
  for (unsigned i = 0; v->p && i < v->len; i++)
    out[i] = v->p[i];
  return 1;
}

int copy_unsafe(struct v *v, int *__counted_by(n) out, unsigned n,
                unsigned i) {
  if (!v->p || i >= v->len || i >= n)
    return 0;
  __unsafe { out[0] = 1; }
  if (!v->p)
    return 0;
  return v->p[i];
}
// COMPARE: [[@LINE-2]]:10: error: Safe C cannot prove

struct ring {
  unsigned head;
  int tag;
  int buf[8];
} _Invariant(head < 8);

int same_field(struct ring *a, struct ring *__counted_by(n) arr, unsigned n,
               unsigned k, int *__counted_by(4) small) {
  if (k >= n || a->head >= 4)
    return 0;
  arr[k].head = 7;
  return small[a->head];
}
// COMPARE: :[[@LINE-2]]:{{[0-9]+}}: error:

int through_deref(struct ring *a, struct ring *b, int *__counted_by(4) small) {
  if (a->head >= 4)
    return 0;
  (*b).head = 7;
  return small[a->head];
}
// COMPARE: :[[@LINE-2]]:{{[0-9]+}}: error:

int whole_copy(struct ring *a, struct ring *b, struct ring *c,
               int *__counted_by(4) small) {
  if (a->head >= 4)
    return 0;
  *b = *c;
  return small[a->head];
}
// COMPARE: [[@LINE-2]]:10: error: Safe C cannot prove

int other_type(struct ring *a, int *__counted_by(n) t, unsigned n,
               int *__counted_by(4) small) {
  if (a->head >= 4 || n < 1)
    return 0;
  t[0] = 7;
  return small[a->head];
}

int member_element(struct ring *a, struct ring *b, int *__counted_by(4) small) {
  if (a->head >= 4)
    return 0;
  b->buf[2] = 7;
  return small[a->head];
}

int member_element_past(struct ring *a, struct ring *b,
                        int *__counted_by(4) small) {
  if (a->head >= 4)
    return 0;
  b->buf[8] = 7;
  return small[a->head];
}
// COMPARE: [[@LINE-3]]:3: error: Safe C cannot prove '8 < 8'

int increment(struct ring *a, struct ring *b, int *__counted_by(4) small) {
  if (a->head >= 4 || b->head >= 7)
    return 0;
  b->head++;
  return small[a->head];
}
// COMPARE: [[@LINE-2]]:10: error: Safe C cannot prove

struct jpeg {
  int order[4];
  int scan_n;
} _Invariant(0 <= scan_n && scan_n <= 4 && 0 <= order[] && order[] < 4);

int element_invariant(struct jpeg *x, struct jpeg *y, unsigned j,
                      int *__counted_by(2) two) {
  if (j >= 4 || x->order[j] >= 2)
    return 0;
  y->order[j] = 3;
  return two[x->order[j]];
}
// COMPARE: [[@LINE-2]]:10: error: Safe C cannot prove

struct table {
  int n;
  const char *_Static items[4];
};

int pointer_into_local(int *__counted_by(8) a, int i) {
  struct table t = {3, {"a", "b", "c", "d"}};
  if (i < 0 || i >= 4)
    return 0;
  t.items[i] = "e";
  return a[t.n];
}

struct counts {
  int n;
  int items[4];
};

int number_into_local(int *__counted_by(8) a, int i) {
  struct counts t = {3, {1, 2, 3, 4}};
  if (i < 0 || i >= 4)
    return 0;
  t.items[i] = 7;
  return a[t.n];
}
// COMPARE: [[@LINE-2]]:10: error: Safe C cannot prove
