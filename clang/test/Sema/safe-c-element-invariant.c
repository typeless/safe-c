// An _Invariant may bound every element of an array field: 'order[]' in the
// condition stands for each element. Each store is checked, each read knows
// the bound, and the array's address is never taken. Any other error stops
// the prover, so the second run holds the ones Sema reports.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s -DSEMA

#include "Inputs/safe-c-contracts-libc-types.h"

typedef __SIZE_TYPE__ size_t;

struct jpeg {
  int scan_n;
  int order[4];
} _Invariant(0 <= scan_n && scan_n <= 4 && 0 <= order[] && order[] < 4); // expected-note 0+ {{the invariant is written here}}

int comp[4];

int el_read(const struct jpeg *z, int k) {
  if (k < 0 || k >= 4)
    return 0;
  int n = z->order[k];
  return comp[n];
}
int el_read_value(struct jpeg z) { return comp[z.order[3]]; }
void el_store(struct jpeg *z, int i, int which) {
  if (i < 0 || i >= 4 || which < 0 || which >= 4)
    return;
  z->order[i] = which;
  z->order[0] = 3;
  z->scan_n = 4;
}
void el_store_local(void) {
  struct jpeg s = {0};
  s.order[1] = 2;
  comp[s.order[1]] = 0;
}
struct jpeg el_init(void) {
  struct jpeg a = {.scan_n = 1, .order = {3, 2, 1, 0}};
  struct jpeg b = {.order[2] = 3};
  struct jpeg c = {0};
  comp[b.order[2]] = comp[c.order[0]];
  return a;
}
struct jpeg *_Nullable el_alloc(void) { return calloc(1, sizeof(struct jpeg)); }
size_t el_size(const struct jpeg *z) { return sizeof z->order; }

struct plain {
  int order[4];
};

#ifndef SEMA
int plain_read(const struct plain *p) {
  return comp[p->order[0]]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
void el_store_above(struct jpeg *z, int i, int v) {
  if (i < 0 || i >= 4)
    return;
  z->order[i] = 4;  // expected-error {{Safe C cannot prove '4 < 4' after this write to 'z->order[i]', as the invariant of 'struct jpeg' requires}} expected-note 0+ {{check the new value first}}
}
void el_store_below(struct jpeg *z, int i, int v) {
  if (i < 0 || i >= 4)
    return;
  z->order[i] = -1; // expected-error {{Safe C cannot prove '0 <= (-1)' after this write}} expected-note 0+ {{check the new value first}}
}
void el_store_unknown(struct jpeg *z, int i, int v) {
  if (i < 0 || i >= 4)
    return;
  z->order[i] = v;  // expected-error {{Safe C cannot prove '0 <= v' after this write}} expected-note 0+ {{check the new value first}}
}
void el_store_step(struct jpeg *z, int i, int v) {
  if (i < 0 || i >= 4)
    return;
  z->order[i]++;    // expected-error {{after this write to 'z->order[i]'}} expected-note 0+ {{check the new value first}}
}
void el_store_add(struct jpeg *z, int i, int v) {
  if (i < 0 || i >= 4)
    return;
  z->order[i] += 1; // expected-error {{after this write to 'z->order[i]'}} expected-note 0+ {{check the new value first}}
}
struct outer {
  struct jpeg in;
  struct jpeg all[2];
};
void el_store_paths(struct outer *o) {
  o->in.order[0] = 4;     // expected-error {{Safe C cannot prove '4 < 4' after this write}} expected-note 0+ {{check the new value first}}
  o->all[1].order[2] = 4; // expected-error {{Safe C cannot prove '4 < 4' after this write}} expected-note 0+ {{check the new value first}}
  struct jpeg arr[2] = {0};
  arr[1].order[3] = 4;    // expected-error {{Safe C cannot prove '4 < 4' after this write}} expected-note 0+ {{check the new value first}}
}
void el_init_bad(void) {
  struct jpeg a = {.order = {1, 4}}; // expected-error {{Safe C cannot prove '4 < 4' for this initializer of 'struct jpeg', as its invariant requires}}
  struct jpeg b = {.order[2] = -1};  // expected-error {{Safe C cannot prove '0 <= (-1)' for this initializer of 'struct jpeg', as its invariant requires}}
  (void)a;
  (void)b;
}

#else
void el_take(int *__counted_by(n) p, int n);
void el_address(struct jpeg *z) {
  int *p = &z->order[1];          // expected-error {{the address of 'order' would let it change}}
  int(*q)[4] = &z->order;         // expected-error {{the address of 'order' would let it change}}
  int *r = z->order;              // expected-error {{the address of 'order' would let it change}}
  int *s = z->order + 1;          // expected-error {{the address of 'order' would let it change}}
  el_take(z->order, 4);           // expected-error {{the address of 'order' would let it change}}
  memset(z->order, 0, sizeof z->order); // expected-error {{the address of 'order' would let it change}}
  (void)p;
  (void)q;
  (void)r;
  (void)s;
}
void el_uninit(void) {
  struct jpeg c; // expected-error {{'c' holds 'struct jpeg', which has an invariant}}
  (void)c;
}
struct one_el {
  int o[2];
} _Invariant(1 <= o[]); // expected-note 0+ {{the invariant is written here}}
_Thread_local struct one_el zero_el; // expected-error {{'struct one_el' starts as zero bytes here, which break its invariant '1 <= o[]'}}
union holds_el {
  struct jpeg j; // expected-error {{'j' holds 'struct jpeg', which has an invariant, so it cannot be in a union}}
  int i;
};

struct c1 {
  int n;
  int o[4];
} _Invariant(o[] < n); // expected-error {{'o[]' bounds every element of 'o', so it may be compared only with integer constants}}
struct c2 {
  int a[2];
  int b[2];
} _Invariant(a[] < b[]); // expected-error {{'a[]' bounds every element of 'a', so it may be compared only with integer constants}}
struct c3 {
  int o[4];
} _Invariant(o[0] < 4); // expected-error {{'o[0]' cannot be in an '_Invariant'}}
struct c5 {
  struct {
    int v;
  } e[2];
} _Invariant(e[] < 1); // expected-error {{'e[]' is not an integer: contracts compare integers}}
struct c6 {
  int m[2][2];
} _Invariant(m[] < 1); // expected-error {{'m[]' is not an integer: contracts compare integers}}
struct c7 {
  int n;
  int f[];
} _Invariant(f[] < 1); // expected-error {{'f' cannot be in an '_Invariant': it is a flexible array member, whose length the struct does not fix}}
struct c8 {
  volatile int v[2];
} _Invariant(v[] < 1); // expected-error {{'v' cannot be in an '_Invariant': it is volatile or atomic, so it can change between reads}}
int pre_el(int *__counted_by(4) a) _Pre(a[] < 4); // expected-error {{expected expression}}
struct c9 {
  int o[2];
} _Invariant(o[o[]] < 4); // expected-error {{'o[o[]]' cannot be in an '_Invariant'}}
struct c10 {
  int o[2];
} _Invariant(o[] + o[0] < 4); // expected-error {{'o[0]' cannot be in an '_Invariant'}}
struct c11 {
  int o[2];
} _Invariant(-o[] < 4 && (o[]) < 4 && o[] / 1 < 4); // expected-error {{'o[] / 1' cannot be in an '_Invariant'}}
#endif
