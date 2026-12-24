// A place read twice holds one value until something may write it: a local
// whose address went to a call, a field through a pointer into a local, an
// element at a constant or a variable index. A struct's _Invariant is known
// however the struct is reached.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s

struct wide { unsigned v[4]; unsigned k; };
struct pair { unsigned n, m; };
#define CODES 4
struct tree {
  int n, elems, heap[2 * CODES + 1];
} _Invariant(0 <= n && n < 2 * CODES && 0 <= elems && elems < (1 << 3) &&
             0 <= heap[] && heap[] < 16 / 2);
struct holder { struct tree *desc; struct tree in[2]; };

void set(int *p);
void other(void);
struct tree shared;

int pl_local(int *__counted_by(8) a) {
  int n = 0;
  set(&n);
  if (n < 0 || n > 7)
    return 0;
  return a[n];
}
int pl_local_call(int *__counted_by(8) a) {
  int n = 0;
  set(&n);
  if (n < 0 || n > 7)
    return 0;
  other();
  return a[n]; // expected-error {{Safe C cannot prove '0 <= n && n < 8' for 'a[n]' ('a' holds 8 elements)}} expected-note {{check it}}
}
int pl_local_set(int *__counted_by(8) a) {
  int n = 0;
  if (n < 0 || n > 7)
    return 0;
  set(&n);
  return a[n]; // expected-error {{Safe C cannot prove '0 <= n && n < 8' for 'a[n]' ('a' holds 8 elements)}} expected-note {{check it}}
}

int pl_constant(int *__counted_by(8) a, struct wide *s) {
  unsigned v[4] = {0};
  if (s->v[1] > 7 || v[2] > 7)
    return 0;
  s->v[2] = 99;
  s->k = 99;
  return a[s->v[1]] + a[v[2]];
}
int pl_constant_alias(int *__counted_by(8) a, struct wide *s, struct wide *t) {
  if (s->v[1] > 7)
    return 0;
  t->v[1] = 99;
  return a[s->v[1]]; // expected-error {{Safe C cannot prove 's->v[1] < 8' for 'a[s->v[1]]' ('a' holds 8 elements)}} expected-note {{check it}}
}
int pl_constant_variable(int *__counted_by(8) a, int i) {
  unsigned v[4] = {0};
  if (i < 0 || i > 3 || v[1] > 7)
    return 0;
  v[i] = 99;
  return a[v[1]]; // expected-error {{Safe C cannot prove 'v[1] < 8' for 'a[v[1]]' ('a' holds 8 elements)}} expected-note {{check it}}
}

int pl_index(int *__counted_by(8) a, unsigned *__counted_by(4) v, int i) {
  if (i < 0 || i > 3 || v[i] > 7)
    return 0;
  return a[v[i]];
}
int pl_index_field(int *__counted_by(8) a, struct pair *__counted_by(4) v, unsigned i) {
  if (i > 3 || v[i].n > 7)
    return 0;
  v[i].m = 99;
  return a[v[i].n];
}
int pl_index_loop(int *__counted_by(8) a, unsigned *__counted_by(n) v, unsigned n) {
  int s = 0;
  for (unsigned i = 0; i < n; i++)
    if (v[i] < 8)
      s += a[v[i]];
  return s;
}
int pl_index_other(int *__counted_by(8) a, unsigned *__counted_by(4) v, unsigned i, unsigned j) {
  if (i > 3 || j > 3 || v[i] > 7)
    return 0;
  v[j] = 99;
  return a[v[i]]; // expected-error {{Safe C cannot prove 'v[i] < 8' for 'a[v[i]]' ('a' holds 8 elements)}} expected-note {{check it}}
}
int pl_index_moved(int *__counted_by(8) a, unsigned *__counted_by(4) v, unsigned i) {
  if (i > 2 || v[i] > 7)
    return 0;
  i++;
  return a[v[i]]; // expected-error {{Safe C cannot prove 'v[i] < 8' for 'a[v[i]]' ('a' holds 8 elements)}} expected-note {{check it}}
}
int pl_index_joined(int *__counted_by(8) a, unsigned *__counted_by(4) v, unsigned i, unsigned j, int c) {
  if (i > 3 || j > 3 || v[i] > 7)
    return 0;
  if (c)
    i = j;
  return a[v[i]]; // expected-error {{Safe C cannot prove 'v[i] < 8' for 'a[v[i]]' ('a' holds 8 elements)}} expected-note {{check it}}
}
int pl_index_first(int *__counted_by(8) a, unsigned *__counted_by(9) v) {
  int s = 0;
  for (unsigned i = 0; i < 9; i++) {
    if (i == 0 && v[i] > 7)
      return 0;
    s += a[v[i]]; // expected-error {{Safe C cannot prove 'v[i] < 8' for 'a[v[i]]' ('a' holds 8 elements)}} expected-note {{check it}}
  }
  return s;
}

int pl_slot_index(int *__counted_by(8) a, int i, int j) {
  struct pair v[4][4] = {0};
  if (i < 0 || i > 3 || j < 0 || j > 3 || v[i][j].n > 7)
    return 0;
  v[i][j].m = 99;
  return a[v[i][j].n];
}
int pl_slot_index_other(int *__counted_by(8) a, int i, int j) {
  struct pair v[4][4] = {0};
  if (i < 0 || i > 3 || j < 0 || j > 3 || v[i][j].n > 7)
    return 0;
  v[j][i].n = 99;
  return a[v[i][j].n]; // expected-error {{Safe C cannot prove 'v[i][j].n < 8' for 'a[v[i][j].n]' ('a' holds 8 elements)}} expected-note {{check it}}
}
int pl_slot_index_constant(int *__counted_by(8) a, int i) {
  unsigned v[4] = {0};
  if (i < 0 || i > 3 || v[i] > 7)
    return 0;
  v[2] = 99;
  return a[v[i]]; // expected-error {{Safe C cannot prove 'v[i] < 8' for 'a[v[i]]' ('a' holds 8 elements)}} expected-note {{check it}}
}
int pl_slot_index_loop(int *__counted_by(8) a) {
  unsigned v[4] = {1, 2, 99};
  int s = 0;
  for (int i = 0; i < 4; i++) {
    if (i == 0 && v[i] > 7)
      return 0;
    s += a[v[i]]; // expected-error {{Safe C cannot prove 'v[i] < 8' for 'a[v[i]]' ('a' holds 8 elements)}} expected-note {{check it}}
  }
  return s;
}
void pl_fill(unsigned *__counted_by(4) v) _Writes(v);
int pl_slot_index_callee(int *__counted_by(8) a, int i) {
  unsigned v[4] = {0};
  if (i < 0 || i > 3 || v[i] > 7)
    return 0;
  pl_fill(v);
  return a[v[i]]; // expected-error {{Safe C cannot prove 'v[i] < 8' for 'a[v[i]]' ('a' holds 8 elements)}} expected-note {{check it}}
}
int pl_slot_index_pointer(int *__counted_by(8) a, int i, int j) {
  unsigned v[4] = {0};
  if (i < 0 || i > 3 || j < 0 || j > 3)
    return 0;
  unsigned *p = &v[j];
  if (v[i] > 7)
    return 0;
  *p = 99;
  return a[v[i]]; // expected-error {{Safe C cannot prove 'v[i] < 8' for 'a[v[i]]' ('a' holds 8 elements)}} expected-note {{check it}}
}
int pl_slot_index_union(int *__counted_by(8) a, int i) {
  union { unsigned n[2]; unsigned char c[8]; } u = {0};
  if (i < 0 || i > 1 || u.n[i] > 7)
    return 0;
  u.c[i * 4 + 1] = 9;
  return a[u.n[i]]; // expected-error {{Safe C cannot prove 'u.n[i] < 8' for 'a[u.n[i]]' ('a' holds 8 elements)}} expected-note {{check it}}
}
void pl_slot_index_invariant(int i) {
  struct tree t[2] = {0};
  t[i & 1].n = 3;
}

int pl_invariant(int *__counted_by(8) a, struct holder *h, struct tree *__counted_by(4) t, unsigned k) {
  if (k > 3)
    return 0;
  return a[h->desc->elems] + a[t[k].n] + a[(*t).n] + a[t[2].elems] + a[h->in[1].n] + a[shared.n] +
         a[h->desc->heap[k]] + a[shared.heap[k]];
}
int pl_invariant_volatile(int *__counted_by(8) a, volatile struct tree *t) {
  return a[t->n]; // expected-error {{Safe C cannot prove '0 <= t->n && t->n < 8' for 'a[t->n]' ('a' holds 8 elements)}} expected-note {{check it}}
}
