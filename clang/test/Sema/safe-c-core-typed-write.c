// A write through a pointer to one type changes only what that type may hold
// (design 27): an int stays across a pointer's store, a pointer across an
// int's.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

#include <safec.h>
struct in {
  int *_Static _Nullable q;
};
struct out {
  int n;
  int *_Static _Nullable __counted_by(n) p;
  struct in i;
};
struct mix {
  int k;
  int *_Static _Nullable q;
};
struct plain {
  int n;
  int *_Static _Nullable q;
};

int counted_kept(struct out *a, struct in *b, struct in *c) {
  if (!a->p || a->n < 1)
    return 0;
  *b = *c;
  return a->p[0];
}

int counted_kept_by_field(struct out *a, struct in *b, struct in *c) {
  if (!a->p || a->n < 1)
    return 0;
  b->q = c->q;
  return a->p[0];
}

int same_type(struct out *a, struct out *b, struct out *c) {
  if (!a->p || a->n < 1)
    return 0;
  *b = *c;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 < a->n' for 'a->p[0]' ('a->p' holds 'a->n' elements)
  return a->p[0];
}

int inner_field(struct in *a, struct out *b, struct out *c) {
  if (!a->q)
    return 0;
  b->i = c->i;
  return *a->q;
}

int same_field(struct in *a, struct in *b, struct in *c) {
  if (!a->q)
    return 0;
  b->q = c->q;
  return *a->q;
}

int struct_with_int(struct out *a, struct mix *b, struct mix *c, int i) {
  int t[4] = {0};
  if (a->n < 0 || a->n > 3)
    return 0;
  *b = *c;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= a->n && a->n < 4' for 't[a->n]' ('t' holds 4 elements)
  return t[a->n];
}

int int_through_int(struct out *a, int *b) {
  int t[4] = {0};
  if (a->n < 0 || a->n > 3)
    return 0;
  *b = 9;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= a->n && a->n < 4' for 't[a->n]' ('t' holds 4 elements)
  return t[a->n];
}

int struct_of_pointer(struct out *a, struct in *b, struct in *c) {
  int t[4] = {0};
  if (a->n < 0 || a->n > 3)
    return 0;
  *b = *c;
  return t[a->n];
}

int byte_write(struct out *a, unsigned char *b) {
  int t[4] = {0};
  if (a->n < 0 || a->n > 3)
    return 0;
  *b = 200;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= a->n && a->n < 4' for 't[a->n]' ('t' holds 4 elements)
  return t[a->n];
}
