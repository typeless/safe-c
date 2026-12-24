// The ownership check runs when the only errors are an access, a contract or a nonnull pointer that is not proven. Any
// other error stops it, such as a wrong type or a lock that is not held, which the ownership check would report again.
// REQUIRES: system-darwin
// RUN: %clang -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -Xclang -verify=both,proven %s
// RUN: %clang -fsyntax-only -fsafe-c -Xclang -verify=both,checked %s
// RUN: %clang -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -DTYPE_ERROR -Xclang -verify=both,proven,stopped %s
#include <safec.h>
struct node {
  int v;
};
void drop(struct node *_Owned n);
int positive(int n) _Pre(n > 0); // both-note {{the '_Pre' is here}}

#ifndef TYPE_ERROR
int after_drop(struct node *_Owned n) {
  drop(n);     // both-note {{'n' is passed to 'drop' here}}
  return n->v; // both-error {{'n' is used after it was passed to 'drop'}}
}
#else
int after_drop(struct node *_Owned n) {
  drop(n);
  return n->v;
}
int *wrong(void) { return 5; } // stopped-error {{non-pointer to safe pointer conversion}}
#endif

__unsafe void unneeded(struct node *_Owned n) { drop(n); }

int unproven(int *__counted_by(n) a, int n) {
  return a[n]; // proven-error {{cannot prove}} proven-note {{have every caller prove it}}
}

int contract(int n) {
  return positive(n); // both-error {{cannot prove}} both-note {{check it before the call}}
}

int null(struct node *_Nullable n) {
  return n->v; // both-error {{dereference of nullable pointer}} both-note {{add a null check}}
}
// stopped-note@* {{1 error above stopped the ownership check}}
