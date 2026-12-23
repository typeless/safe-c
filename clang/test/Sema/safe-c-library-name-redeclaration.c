// A Safe C declaration that gives a C library function another type is an
// error, in a system header as well: the program's declarations of a name
// share one type, which the contracts and the link check read.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -include safec.h -verify %t/own.c
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -include safec.h -isystem %t/sys -verify %t/sys.c

//--- own.c
typedef __SIZE_TYPE__ size_t;

int index(int *__counted_by(n) p, size_t n, size_t i) _Pre(i < n); // expected-error {{'index' is a C library function of type 'char *(const char *, int)'; a Safe C declaration cannot give it another type}} expected-note {{'index' is a builtin with type 'char *(const char *, int)'}}

//--- sys/odd.h
int rindex(int n);

//--- sys.c
#include <odd.h> // expected-error@odd.h:1 {{'rindex' is a C library function of type 'char *(const char *, int)'; a Safe C declaration cannot give it another type}} expected-note@odd.h:1 {{'rindex' is a builtin with type 'char *(const char *, int)'}}
