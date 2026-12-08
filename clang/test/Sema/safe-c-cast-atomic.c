// A cast yields the value's non-atomic type (C23 6.5.4), so a cast to an
// '_Atomic' type is an error in Safe C.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -include safec.h -verify %s

int use(int *p) {
  int *q = (_Atomic(int *))p; // expected-error {{a cast converts to the non-atomic type; cast to 'int *' instead of '_Atomic(int *)'}}
  return *q;
}

long widen(int n) {
  return (_Atomic long)n; // expected-error {{a cast converts to the non-atomic type; cast to 'long' instead of '_Atomic(long)'}}
}
