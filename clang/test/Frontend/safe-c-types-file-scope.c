// A system or legacy header declares functions that are not compiled as Safe
// C, and a types file adds contracts to those declarations: it declares no
// function such a header does not, and holds no function bodies. A Safe C file
// does not define a function such a header declares, since callers that see
// only that header would not meet what the definition assumes. Only a types
// file gives such a function a contract.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/body.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/defined.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/library.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/plain.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/bounds.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/alone.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/program.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/post.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/builtin.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/typeof.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/builtin_types.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/early.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/builtin_def.c

//--- sys/lib.h
int lib(int n);
int plain(int n);
int ext(int n);
int buf(char *p, int n);
int post(int n);

//--- sys/late.h
int late(int n);

//--- body_types.h
#pragma clang safe_c types
static int inl(int n) { return n; } // expected-error {{'inl' is declared by a system or legacy header or a types file, so it is not compiled as Safe C; declare a Safe C function in a Safe C header}}

//--- body.c
#include "body_types.h"
int use(void) { return inl(1); }

//--- ext_types.h
#include <lib.h>
#pragma clang safe_c types
int ext(int n) _Pre(n >= 1);

//--- defined.c
#include "ext_types.h"
int ext(int n) _Pre(n >= 1) { return n; } // expected-error {{'ext' is declared by a system or legacy header or a types file, so it is not compiled as Safe C; declare a Safe C function in a Safe C header}} \
    // expected-note@lib.h:3 {{declared here}}

//--- library.c
#include <lib.h>
int lib(int n) _Pre(n >= 1) { return n; } // expected-error {{'lib' is declared by a system or legacy header or a types file, so it is not compiled as Safe C; declare a Safe C function in a Safe C header}} \
    // expected-note@lib.h:1 {{declared here}}

//--- plain.c
#include <lib.h>
int plain(int n) { return n; } // expected-error {{'plain' is declared by a system or legacy header or a types file, so it is not compiled as Safe C; declare a Safe C function in a Safe C header}} \
    // expected-note@lib.h:2 {{declared here}}

//--- bounds.c
#include <lib.h>
int buf(char *__counted_by(n) p, int n) { return n > 0 ? p[n - 1] : 0; } // expected-error {{'buf' is declared by a system or legacy header or a types file, so it is not compiled as Safe C; declare a Safe C function in a Safe C header}} \
    // expected-note@lib.h:4 {{declared here}}

//--- alone_types.h
#pragma clang safe_c types
int alone(int n) _Pre(n >= 1); // expected-error {{a types file adds contracts to a system or legacy header's declarations; no such header declares 'alone' before here}}

//--- alone.c
#include "alone_types.h"
int use(void) { return alone(1); }

//--- own.h
int own(int n);

//--- own_types.h
#include "own.h"
#pragma clang safe_c types
int own(int n) _Pre(n >= 1); // expected-error {{a types file adds contracts to a system or legacy header's declarations; no such header declares 'own' before here}}

//--- program.c
#include "own_types.h"
int use(void) { return own(1); }

//--- post.c
#include <lib.h>
int post(int n) _Post(return >= 0); // expected-error {{this contract on 'post' here is believed as the library's contract, and nothing checks it; put it in a types file}}

//--- builtin.c
int abs(int n) _Post(return >= 0); // expected-error {{this contract on 'abs' here is believed as the library's contract, and nothing checks it; put it in a types file}}

//--- early.c
int late(int n) _Post(return >= 0);
#include <late.h> // expected-error@late.h:1 {{this contract on 'late' here is believed as the library's contract, and nothing checks it; put it in a types file}}

//--- builtin_def.c
int abs(int n) { return n < 0 ? -n : n; } // expected-error {{'abs' is declared by a system or legacy header or a types file, so it is not compiled as Safe C; declare a Safe C function in a Safe C header}} \
    // expected-note {{declared here}}

//--- typeof.c
int tmpl(int n) _Post(return >= 0);
__typeof__(tmpl) abs; // expected-error {{this contract on 'abs' here is believed as the library's contract, and nothing checks it; put it in a types file}}

//--- abs_types.h
#pragma clang safe_c types
int abs(int n) _Post(return >= 0);

//--- builtin_types.c
// expected-no-diagnostics
#include "abs_types.h"
int use(int n) { return abs(n); }
