// The arithmetic of a signed count is read where the pointer is assigned, so a
// variable in it that has no value yet is an error.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

int sum(int *__counted_by(n) q, int n) {
  int len; // expected-note {{}}
  int *__counted_by(len + 1) p = q; // expected-error {{variable 'len' is uninitialized when used here}}
  return p[0];
}
