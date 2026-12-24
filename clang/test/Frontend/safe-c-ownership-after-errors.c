// Issue 351: an error elsewhere in a file never hides the ownership errors
// silently. The ownership check's own declaration errors (a global two threads
// could race on) leave the AST as it was, so every function is still checked;
// so do a bound and a pointer that are not proven (nullable.c). Any other error
// from Sema stops the check, and a note says so.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -fsyntax-only -Xclang -verify %t/race.c
// RUN: %clang -fsafe-c -fsyntax-only -Xclang -verify %t/nullable.c
// RUN: %clang -fsafe-c -fsyntax-only -Xclang -verify %t/plain.c

//--- race.c
#include <stdlib.h>
void f(char *_Owned _Nullable p) {
  free(p); // expected-note {{'p' is freed here}}
  free(p); // expected-error {{'p' is freed after it was freed on line 3}}
}
void h(void) {
  char *_Owned _Nullable p = malloc(4);
  free(p); // expected-note {{'p' is freed here}}
  free(p); // expected-error {{'p' is freed after it was freed on line 8}}
}
static int k[2]; // expected-error {{'k' can be changed by any thread}}
int g(int i) { return k[i]; }

//--- nullable.c
#include <stdlib.h>
void f(char *_Owned _Nullable p) {
  free(p); // expected-note {{'p' is freed here}}
  free(p); // expected-error {{'p' is freed after it was freed on line 3}}
}
int g(int *_Nullable q) { return *q; } // expected-error {{dereference of nullable pointer}} expected-note {{add a null check}}

//--- plain.c
#include <stdlib.h>
void f(char *_Owned _Nullable p) { free(p); free(p); }
int g(void) { return undeclared; } // expected-error {{use of undeclared identifier 'undeclared'}}
// expected-note@* {{1 function body with errors was not checked}}
// expected-note@* {{1 error above stopped the ownership check}}
