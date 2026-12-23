// On a C library that does not annotate itself (glibc, musl, Emscripten), the
// driver's safec.h redeclares strlen and friends with __null_terminated. It is
// included by full path, so it is not a system header, and Safe C rejected its
// own redeclarations: every Linux or browser compile failed with 8 errors. Only
// the resource-directory safec.h is exempt; a project's own one is not.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c --target=x86_64-unknown-linux-gnu -nostdlibinc -isystem %t/usr/include -fsyntax-only -Xclang -verify %t/main.c
// RUN: %clang -fsafe-c --target=x86_64-unknown-linux-gnu -nostdlibinc -fsyntax-only -Xclang -verify -I %t %t/spoof.c
// RUN: %clang -fsafe-c --target=x86_64-unknown-linux-gnu -nostdlibinc -fsyntax-only -Xclang -verify %t/define.c
// RUN: %clang -fsafe-c --target=x86_64-unknown-linux-gnu -nostdlibinc -fsyntax-only -Xclang -verify %t/contract.c

//--- usr/include/stdlib.h
typedef __SIZE_TYPE__ size_t;
typedef __WCHAR_TYPE__ wchar_t;
typedef struct { int quot, rem; } div_t;
typedef struct { long quot, rem; } ldiv_t;
void *malloc(size_t);
void free(void *);

//--- main.c
#include <stdlib.h>
int main(void) {
  int *_Owned _Nullable p = malloc(4);
  if (!p)
    return 1;
  free(p); // expected-note {{'p' is freed here}}
  free(p); // expected-error {{'p' is freed after it was freed on line 6}}
  return 0;
}

//--- own/safec.h
char *strcpy(char *, const char *__null_terminated); // expected-error {{'strcpy' is a library function; include its header, whose declaration says what it accesses}}

//--- spoof.c
#include "own/safec.h"
int f(void) { return 0; }
// expected-note@* {{above stopped the ownership check}}

//--- define.c
// expected-note@* 0+ {{above stopped the ownership check}}
int mkstemp(char *__null_terminated t) { return t[0]; } // expected-error {{'mkstemp' is declared by a system or legacy header or a types file, so it is not compiled as Safe C; declare a Safe C function in a Safe C header}}
// expected-note@safec.h:* {{declared here}}

//--- contract.c
// expected-note@* 0+ {{above stopped the ownership check}}
int mkstemp(char *__null_terminated t) _Post(return >= 0); // expected-error {{this contract on 'mkstemp' here is believed as the library's contract, and nothing checks it; put it in a types file, a header that starts with '#pragma clang safe_c types' (types.md)}}
