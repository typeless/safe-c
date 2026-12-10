// Under -fsafe-c a function marked alloc_size counts as a fresh allocation
// (its void * result may be given a type), and its body is checked to return
// only fresh memory or null.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=runtime -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s
// RUN: %clang_cc1 -fsyntax-only -include safec.h -isystem %S/Inputs -verify=plain %s
// plain-no-diagnostics

typedef __SIZE_TYPE__ size_t;
void *_Nullable malloc(size_t);
#include <safe-c-unannotated-libc.h>

static _Thread_local int counter;
struct node { int v; struct node *_Nullable next; };

__attribute__((alloc_size(1))) void *_Nullable my_alloc(size_t n) {
  void *_Nullable p = malloc(n);
  if (!p)
    return 0;
  counter++;
  return p;
}

__attribute__((alloc_size(1))) void *_Nullable wraps(size_t n) {
  return my_alloc(n);
}

static _Thread_local long pool[64];
__attribute__((alloc_size(1))) void *_Nullable lies(size_t n) {
  (void)n;
  return pool; // expected-error {{'lies' is marked 'alloc_size', so callers take its result as fresh memory of the size they passed, but this returns something else}}
}

 struct node *_Nullable make(void) {
  struct node *_Nullable n = wraps(sizeof(struct node));
  return n;
}
