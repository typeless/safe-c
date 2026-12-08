// A types file describes functions not compiled as Safe C: it holds no
// function bodies, and a Safe C file does not define a function one
// describes. A Safe C definition does not add a contract to a function a
// system header declares, since callers that see only that header would not
// prove it.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/body.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/defined.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/library.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/plain.c

//--- sys/lib.h
int lib(int n);
int plain(int n);

//--- body_types.h
#pragma clang safe_c types
static int inl(int n) { return n; } // expected-error {{a types file describes functions that are not compiled as Safe C; 'inl' has a body}}

//--- body.c
#include "body_types.h"
int use(void) { return inl(1); }

//--- ext_types.h
#pragma clang safe_c types
int ext(int n) _Pre(n >= 1); // expected-note {{described here}}

//--- defined.c
#include "ext_types.h"
int ext(int n) _Pre(n >= 1) { return n; } // expected-error {{'ext' is described by a types file, so it is not compiled as Safe C; give a Safe C function its contract on its own declaration}}

//--- library.c
#include <lib.h>
int lib(int n) _Pre(n >= 1) { return n; } // expected-error {{'lib' is declared by a system header, whose callers would not prove this contract}} \
    // expected-note@lib.h:1 {{declared here}}

//--- plain.c
// expected-no-diagnostics
#include <lib.h>
int plain(int n) { return n; }
