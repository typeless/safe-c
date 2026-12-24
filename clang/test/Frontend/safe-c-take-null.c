// '_Take(p)' stores null into 'p', so a null test before it says nothing after
// it, whether or not the function's bounds are proven.
// REQUIRES: system-darwin
// RUN: %clang -fsafe-c -fsyntax-only -Xclang -verify -Xclang -verify-ignore-unexpected=note %s
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -fsyntax-only -Xclang -verify -Xclang -verify-ignore-unexpected=note %s
#include <safec.h>
#include <stdlib.h>
struct box {
  int *_Owned _Nullable p;
  int *_Owned _Nullable q;
};
int parameter(int *_Owned _Nullable p) {
  if (!p)
    return 0;
  free(_Take(p));
  return *p; // expected-error {{dereference of nullable pointer}}
}
int field(struct box *b) {
  if (!b->p)
    return 0;
  free(_Take(b->p));
  return *b->p; // expected-error {{dereference of nullable pointer}}
}
int flag(struct box *b) {
  int has = b->p != NULL;
  free(_Take(b->p));
  return has ? *b->p : 0; // expected-error {{dereference of nullable pointer}}
}
int one_branch(struct box *b, int c) {
  if (!b->p)
    return 0;
  if (c)
    free(_Take(b->p));
  return *b->p; // expected-error {{dereference of nullable pointer}}
}

int tested_again(struct box *b) {
  if (!b->p)
    return 0;
  free(_Take(b->p));
  return b->p ? *b->p : 0;
}
int stored_again(struct box *b) {
  free(_Take(b->p));
  b->p = malloc(sizeof *b->p);
  if (!b->p)
    return 0;
  *b->p = 1;
  return *b->p;
}
int taken(struct box *b) {
  int *_Owned _Nullable t = _Take(b->p);
  if (!t)
    return 0;
  int v = *t;
  free(t);
  return v;
}
int emptied(struct box *b) {
  while (b->p) {
    int v = *b->p;
    free(_Take(b->p));
    if (v)
      return v;
  }
  return 0;
}
int other_field(struct box *b) {
  if (!b->q)
    return 0;
  free(_Take(b->p));
  return *b->q;
}
