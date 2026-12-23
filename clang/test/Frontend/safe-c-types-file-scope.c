// A system or legacy header declares functions that are not compiled as Safe
// C, and a types file adds contracts to those declarations: it declares no
// function such a header does not (one no header declares before it declares
// nothing), and holds no function bodies. A Safe C file
// does not define a function such a header declares, since callers that see
// only that header would not meet what the definition assumes. Only a types
// file gives such a function a contract.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/body.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/defined.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/library.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/plain.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/bounds.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/alone.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/before.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/via_system.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/operator.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/block_extern.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/system_block_extern.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/program.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/post.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/builtin.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/typeof.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/builtin_types.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/early.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/builtin_def.c

//--- sys/lib.h
int lib(int n);
int plain(int n);
int ext(int n);
int buf(char *p, int n);
int post(int n);

//--- sys/late.h
int late(int n);

//--- sys/outer.h
#include <inner.h>
int outer(int n);

//--- sys/inner.h
#ifndef SYS_INNER_H
#define SYS_INNER_H
int inner(int n);
#endif

//--- inner.h
#pragma once
#pragma clang safe_c types
#include_next <inner.h>
int inner(int n) _Pre(n >= 1); // expected-note {{the '_Pre' is here}}
int absent(int n);

//--- via_system.c
// expected-note@* 0+ {{1 function body with errors was not checked}}
// expected-note@* 0+ {{above stopped the ownership check}}
#include <outer.h>
int use(void) { return inner(0); } // expected-error {{Safe C cannot prove '0 >= 1', which 'inner' requires of every caller}} \
    // expected-note {{check it before the call}}
int use_absent(void) { return absent(1); } // expected-error {{call to undeclared function 'absent'}}

//--- operator_types.h
#include <lib.h>
_Pragma("clang safe_c types")
int post(int n) _Pre(n >= 1); // expected-note {{the '_Pre' is here}}

//--- operator.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include "operator_types.h"
int use(void) { return post(0); } // expected-error {{Safe C cannot prove '0 >= 1', which 'post' requires of every caller}} \
    // expected-note {{check it before the call}}

//--- block_types.h
#pragma clang safe_c types
int block(int n) _Post(return >= 0); // expected-error {{a types file adds contracts to a system or legacy header's declarations; no such header declares 'block' before here}}

//--- block_extern.c
// expected-note@* 0+ {{above stopped the ownership check}}
void caller(void) { extern int block(int n); }
#include "block_types.h"

//--- sys/inline_extern.h
static inline int wrapper(int n) { extern int hidden(int n); return hidden(n); }

//--- sys/hidden.h
int hidden(int n);

//--- hidden_types.h
#include <inline_extern.h>
#pragma clang safe_c types
int hidden(int n) _Pre(n >= 1); // expected-note {{the '_Pre' is here}}

//--- system_block_extern.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include "hidden_types.h"
#include <hidden.h>
int use(void) { return hidden(0); } // expected-error {{Safe C cannot prove '0 >= 1', which 'hidden' requires of every caller}} \
    // expected-note {{check it before the call}}

//--- body_types.h
#pragma clang safe_c types
static int inl(int n) { return n; } // expected-error {{'inl' is declared by a system or legacy header or a types file, so it is not compiled as Safe C; declare a Safe C function in a Safe C header}}

//--- body.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include "body_types.h"
int use(void) { return inl(1); }

//--- ext_types.h
#include <lib.h>
#pragma clang safe_c types
int ext(int n) _Pre(n >= 1);

//--- defined.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include "ext_types.h"
int ext(int n) _Pre(n >= 1) { return n; } // expected-error {{'ext' is declared by a system or legacy header or a types file, so it is not compiled as Safe C; declare a Safe C function in a Safe C header}} \
    // expected-note@lib.h:3 {{declared here}}

//--- library.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include <lib.h>
int lib(int n) _Pre(n >= 1) { return n; } // expected-error {{'lib' is declared by a system or legacy header or a types file, so it is not compiled as Safe C; declare a Safe C function in a Safe C header}} \
    // expected-note@lib.h:1 {{declared here}}

//--- plain.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include <lib.h>
int plain(int n) { return n; } // expected-error {{'plain' is declared by a system or legacy header or a types file, so it is not compiled as Safe C; declare a Safe C function in a Safe C header}} \
    // expected-note@lib.h:2 {{declared here}}

//--- bounds.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include <lib.h>
int buf(char *__counted_by(n) p, int n) { return n > 0 ? p[n - 1] : 0; } // expected-error {{'buf' is declared by a system or legacy header or a types file, so it is not compiled as Safe C; declare a Safe C function in a Safe C header}} \
    // expected-note@lib.h:4 {{declared here}}

//--- alone_types.h
#pragma clang safe_c types
int alone(int n) _Pre(n >= 1);

//--- alone.c
// expected-note@* 0+ {{1 function body with errors was not checked}}
// expected-note@* 0+ {{above stopped the ownership check}}
#include "alone_types.h"
int use(void) { return alone(1); } // expected-error {{call to undeclared function 'alone'}}

//--- before_types.h
#pragma clang safe_c types
int late(int n) _Pre(n >= 1);
#include <late.h>

//--- before.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include "before_types.h"
int use(void) { return late(0); } // expected-error {{no types file describes 'late'}}

//--- own.h
int own(int n);

//--- own_types.h
#include "own.h"
#pragma clang safe_c types
int own(int n) _Pre(n >= 1); // expected-error {{a types file adds contracts to a system or legacy header's declarations; no such header declares 'own' before here}}

//--- program.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include "own_types.h"
int use(void) { return own(1); }

//--- post.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include <lib.h>
int post(int n) _Post(return >= 0); // expected-error {{this contract on 'post' here is believed as the library's contract, and nothing checks it; put it in a types file}}

//--- builtin.c
// expected-note@* 0+ {{above stopped the ownership check}}
int abs(int n) _Post(return >= 0); // expected-error {{this contract on 'abs' here is believed as the library's contract, and nothing checks it; put it in a types file}}

//--- early.c
// expected-note@* 0+ {{above stopped the ownership check}}
int late(int n) _Post(return >= 0);
#include <late.h> // expected-error@late.h:1 {{this contract on 'late' here is believed as the library's contract, and nothing checks it; put it in a types file}}

//--- builtin_def.c
// expected-note@* 0+ {{above stopped the ownership check}}
int abs(int n) { return n < 0 ? -n : n; } // expected-error {{'abs' is declared by a system or legacy header or a types file, so it is not compiled as Safe C; declare a Safe C function in a Safe C header}} \
    // expected-note {{declared here}}

//--- typeof.c
// expected-note@* 0+ {{above stopped the ownership check}}
int tmpl(int n) _Post(return >= 0);
__typeof__(tmpl) abs; // expected-error {{this contract on 'abs' here is believed as the library's contract, and nothing checks it; put it in a types file}}

//--- abs_types.h
#pragma clang safe_c types
int abs(int n) _Post(return >= 0);

//--- builtin_types.c
// expected-note@* 0+ {{1 function body with errors was not checked}}
// expected-note@* 0+ {{above stopped the ownership check}}
#include "abs_types.h"
int use(int n) { return abs(n); } // expected-error {{call to undeclared library function 'abs'}} \
    // expected-note {{include the header <stdlib.h> or explicitly provide a declaration for 'abs'}}
