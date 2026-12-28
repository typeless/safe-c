// No write changes a string literal, so a call or a store through a pointer
// that may point anywhere leaves its terminator where it is. A buffer that
// starts as a literal's copy is a variable, and keeps nothing.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s

#include "Inputs/safe-c-static-bounds-libc-types.h"

typedef __SIZE_TYPE__ size_t;
void other(int *p);
int use(const char *__counted_by(n) s, size_t n);

int after_call(void) {
  const char *js = "abc";
  int k;
  other(&k);
  return use(js, strlen(js));
}

int in_loop(void) {
  const char *js = "abc";
  int r = 0;
  for (int i = 0; i < 6; i++)
    r += use(js, strlen(js));
  return r;
}

int two_literals(void) {
  const char *js = "{}";
  if (use(js, strlen(js)) == 1)
    return 1;
  js = "[]";
  return use(js, strlen(js));
}

int past_it(void) {
  const char *js = "abc";
  int k;
  other(&k);
  return use(js, strlen(js) + 2); // expected-error {{holds as much as the size or count passed with it}} expected-note {{compare the size}}
}

int changed_copy(void) {
  char b[4] = "abc";
  const char *js = b;
  b[3] = 'x';
  return use(js, strlen(js)); // expected-error {{cannot prove a terminator}} expected-note 0+{{}}
}

int either(int c) {
  char b[4] = "abc";
  const char *js = c ? b : "xyz";
  other(&c);
  b[3] = 'x';
  return use(js, strlen(js)); // expected-error {{cannot prove a terminator}} expected-error {{holds as much as the size or count passed with it}} expected-note 0+{{}}
}
