// A call's row from the callee's _Writes, as on the library's memcpy, memmove
// and memset: the call writes only what the arguments _Writes and _WritesZero
// name point to, as the types written there, so a field an invariant names
// stays across one unless a written type may hold its struct, and a pointer
// field stays unless a written type holds pointers. A library's _Writes is
// believed; a program's is checked where its function is defined, except in
// __unsafe code, where it is believed too, and a function pointer's where a
// function is converted to its type.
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

struct text {
  size_t cap;
  char *_Owned _Nullable __counted_by(cap) p;
  size_t len;
} _Invariant(len <= cap);

struct pair {
  int a;
  long b;
};

struct pairs {
  size_t cap;
  struct pair *_Owned _Nullable __counted_by(cap) p;
  size_t len;
} _Invariant(len <= cap);

struct ring {
  size_t pos;
  size_t n;
  unsigned char buf[64];
} _Invariant(pos < 64);

struct span {
  size_t len;
  size_t cap;
} _Invariant(len <= cap);

struct outer {
  struct ring r;
  int z;
};

struct holder {
  struct ring rs[2];
};

// CHECK-LABEL: core grow_text
// CHECK: call memcpy({{.*}}) writes args(char) library-fact
int grow_text(struct text *t, size_t n) {
  if (n > 1024 || t->len > 1024)
    return 0;
  size_t need = t->len + n;
  if (!t->p || need > t->cap) {
    size_t cap = need * 2 + 16;
    char *_Owned _Nullable bigger = calloc(cap, 1);
    if (!bigger)
      return 0;
    if (t->p && t->len <= t->cap)
      memcpy(bigger, t->p, t->len);
    size_t len = t->len;
    t->len = 0;
    free(_Take(t->p));
    _Set(t->p, t->cap, bigger, cap);
    t->len = len;
  }
  return 1;
}

int grow_pairs(struct pairs *v) {
  if (v->len > 1024)
    return 0;
  size_t cap = v->len * 2 + 8;
  struct pair *_Owned _Nullable bigger = calloc(cap, sizeof(struct pair));
  if (!bigger)
    return 0;
  if (v->p && v->len <= v->cap)
    memcpy(bigger, v->p, v->len * sizeof(struct pair));
  size_t len = v->len;
  v->len = 0;
  free(_Take(v->p));
  _Set(v->p, v->cap, bigger, cap);
  v->len = len;
  return 1;
}

int put(struct text *t, size_t at, const char *__counted_by(n) s, size_t n) {
  if (!t->p || at > t->len || n > t->len - at)
    return 0;
  memmove(t->p + at, s, n);
  t->len = at + n;
  return 1;
}

int other_struct(struct ring *r, struct span *o, const struct span *c) {
  int a[4] = {0};
  if (r->pos >= 4)
    return 0;
  memcpy(o, c, sizeof *o);
  return a[r->pos];
}

int nested_kept(struct outer *o, char *__counted_by(k) b,
                const char *__counted_by(k) c, size_t k) {
  int a[4] = {0};
  if (o->r.pos >= 4)
    return 0;
  memcpy(b, c, k);
  return a[o->r.pos];
}

int cleared(struct ring *r, char *__counted_by(k) b, size_t k) {
  int a[4] = {0};
  if (r->pos >= 4)
    return 0;
  memset(b, 0, k);
  return a[r->pos];
}

int field_written(struct ring *r, const unsigned char *__counted_by(k) src,
                  size_t k) {
  int a[4] = {0};
  if (r->n >= 4 || k < sizeof r->n)
    return 0;
  memcpy(&r->n, src, sizeof r->n);
  // COMPARE: safe-c-core-call-args.c:[[@LINE+1]]:10: error: Safe C cannot prove
  return a[r->n];
}

int whole_written(struct ring *r, const struct ring *c) {
  int a[4] = {0};
  if (r->pos >= 4)
    return 0;
  memcpy(r, c, sizeof *r);
  // COMPARE: safe-c-core-call-args.c:[[@LINE+1]]:10: error: Safe C cannot prove
  return a[r->pos];
}

int nested_written(struct outer *o, const struct ring *c) {
  int a[4] = {0};
  if (o->r.pos >= 4)
    return 0;
  memcpy(&o->r, c, sizeof o->r);
  // COMPARE: safe-c-core-call-args.c:[[@LINE+1]]:10: error: Safe C cannot prove
  return a[o->r.pos];
}

int array_written(struct holder *h, const struct holder *c) {
  int a[4] = {0};
  if (h->rs[0].pos >= 4)
    return 0;
  memcpy(h->rs, c->rs, sizeof h->rs);
  // COMPARE: safe-c-core-call-args.c:[[@LINE+1]]:10: error: Safe C cannot prove
  return a[h->rs[0].pos];
}

int moved_then_copied(struct text *t, size_t at, const char *__counted_by(n) s,
                      size_t n) {
  if (!t->p || at > t->len || n > t->len - at)
    return 0;
  memmove(t->p + at + n, t->p + at, 0);
  memcpy(t->p + at, s, n);
  return 1;
}

struct view {
  char *_Nullable __counted_by(n) p;
  size_t n;
} _Invariant(n >= 1);

int pointer_copied_over(struct view *v, const struct view *c) {
  if (!v->p)
    return 0;
  memcpy(v, c, sizeof *v);
  // COMPARE: compare lost subscript {{.*}}safe-c-core-call-args.c:[[#COPIED:@LINE+1]]:10 'v->p[0]'
  return v->p[0];
}

__unsafe int bytes_written(struct ring *r,
                           const unsigned char *__counted_by(k) src, size_t k) {
  int a[4] = {0};
  if (r->pos >= 4 || k < 1)
    return 0;
  unsigned char *q = (unsigned char *)r;
  memcpy(q, src, 1);
  return a[r->pos];
}

void program_fill(char *__counted_by(n) d, size_t n, int *_Nullable seen)
    _Writes(d);

// CHECK-LABEL: core library_writes
// CHECK: call fill_text({{.*}}) writes args(char) library-fact
int library_writes(struct span *s, char *__counted_by(n) d, size_t n,
                   int *__counted_by(4) small) {
  if (s->len >= 4)
    return 0;
  fill_text(d, n, 0);
  return small[s->len];
}

// CHECK-LABEL: core library_clears
// CHECK: call clear_tail({{.*}}) writes args(char) library-fact
int library_clears(struct span *s, char *__counted_by(n) d, size_t n,
                   int *__counted_by(4) small) {
  if (s->len >= 4)
    return 0;
  clear_tail(0, d, n);
  return small[s->len];
}

// CHECK-LABEL: core program_writes
// CHECK: call program_fill({{.*}}) writes args(char) post-after-call
int program_writes(struct span *s, char *__counted_by(n) d, size_t n,
                   int *__counted_by(4) small) {
  if (s->len >= 4)
    return 0;
  program_fill(d, n, 0);
  return small[s->len];
}
// COMPARE: [[@LINE-2]]:10: error: Safe C cannot prove
// COMPARE: compare gained subscript {{.*}}safe-c-core-call-args.c:[[@LINE-3]]:10 'small[s->len]'

static void clear_front(char *__counted_by(n) d, size_t n) _WritesZero(d) {
  if (n > 0)
    d[0] = 0;
}

// CHECK-LABEL: core defined_writes
// CHECK: call clear_front({{.*}}) writes args(char) post-after-call
int defined_writes(struct span *s, char *__counted_by(n) d, size_t n,
                   int *__counted_by(4) small) {
  if (s->len >= 4)
    return 0;
  clear_front(d, n);
  return small[s->len];
}
// COMPARE: [[@LINE-2]]:10: error: Safe C cannot prove
// COMPARE: compare gained subscript {{.*}}safe-c-core-call-args.c:[[@LINE-3]]:10 'small[s->len]'

static void trusted_fill(char *__counted_by(n) d, size_t n) _Writes(d) {
  __unsafe {
    if (n > 0)
      d[0] = 'x';
  }
}

// CHECK-LABEL: core trusted_writes
// CHECK: call trusted_fill({{.*}}) writes args(char) post-after-call
int trusted_writes(struct span *s, char *__counted_by(n) d, size_t n,
                   int *__counted_by(4) small) {
  if (s->len >= 4)
    return 0;
  trusted_fill(d, n);
  return small[s->len];
}
// COMPARE: [[@LINE-2]]:10: error: Safe C cannot prove
// COMPARE: compare gained subscript {{.*}}safe-c-core-call-args.c:[[@LINE-3]]:10 'small[s->len]'

// CHECK-LABEL: core pointer_writes
// CHECK: call indirect<{{.*}}>({{.*}}) writes args(char) post-after-call
int pointer_writes(struct span *s, char *__counted_by(n) d, size_t n,
                   int *__counted_by(4) small,
                   void (*fill)(char *__counted_by(m) e, size_t m) _Writes(e)) {
  if (s->len >= 4)
    return 0;
  fill(d, n);
  return small[s->len];
}
// COMPARE: [[@LINE-2]]:10: error: Safe C cannot prove
// COMPARE: compare gained subscript {{.*}}safe-c-core-call-args.c:[[@LINE-3]]:10 'small[s->len]'

size_t count_up(size_t k) _Writes();

// CHECK-LABEL: core writes_nothing
// CHECK: call count_up(3) writes errno post-after-call{{$}}
int writes_nothing(struct pair *p, int *__counted_by(4) small) {
  if (p->a < 0 || p->a >= 4)
    return 0;
  count_up(3);
  return small[p->a];
}
// COMPARE: [[@LINE-2]]:10: error: Safe C cannot prove
// COMPARE: compare gained subscript {{.*}}safe-c-core-call-args.c:[[@LINE-3]]:10 'small[p->a]'

// CHECK-LABEL: core pointer_writes_nothing
// CHECK: call indirect<{{.*}}>({{.*}}) writes errno post-after-call{{$}}
int pointer_writes_nothing(struct pair *p, int *__counted_by(4) small,
                           size_t (*count)(size_t k) _Writes()) {
  if (p->a < 0 || p->a >= 4)
    return 0;
  count(3);
  return small[p->a];
}
// COMPARE: [[@LINE-2]]:10: error: Safe C cannot prove
// COMPARE: compare gained subscript {{.*}}safe-c-core-call-args.c:[[@LINE-3]]:10 'small[p->a]'

// CHECK-LABEL: core pointer_writes_nothing_unsafe
// CHECK: call indirect<{{.*}}>({{.*}}) writes errno post-after-call{{$}}
int pointer_writes_nothing_unsafe(size_t (*count)(size_t k) _Writes()) {
  __unsafe { count(3); }
  return 0;
}

long parse_number(const char *__null_terminated s,
                  char *__null_terminated _Nullable *_Nullable end)
    _Writes(end);

// CHECK-LABEL: core null_end_writes_nothing
// CHECK: call parse_number({{.*}}, 0) writes errno post-after-call{{$}}
int null_end_writes_nothing(struct pair *p, int *__counted_by(4) small,
                            const char *__null_terminated s) {
  if (p->a < 0 || p->a >= 4)
    return 0;
  parse_number(s, 0);
  return small[p->a];
}
// COMPARE: [[@LINE-2]]:10: error: Safe C cannot prove
// COMPARE: compare gained subscript {{.*}}safe-c-core-call-args.c:[[@LINE-3]]:10 'small[p->a]'
// COMPARE: safe-c-core-call-args.c:[[#COPIED]]:10: error: dereference of nullable pointer
