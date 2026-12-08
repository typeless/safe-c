// A Safe C declaration that gives a C library function another type is an
// error: the program's declarations of a name share one type, which the
// contracts and the link check read.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -include safec.h -verify %s

typedef __SIZE_TYPE__ size_t;

int index(int *__counted_by(n) p, size_t n, size_t i) _Pre(i < n); // expected-error {{'index' is a C library function of type 'char *(const char *, int)'; a Safe C declaration cannot give it another type}} expected-note {{'index' is a builtin with type 'char *(const char *, int)'}}
