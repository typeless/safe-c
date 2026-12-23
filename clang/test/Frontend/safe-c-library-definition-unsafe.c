// A program cannot define a function a system or legacy header or a types file
// declares, in either order and inside '__unsafe' too: a call names the
// library's declaration, and the prover believes the library's facts there.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -fsyntax-only -Xclang -verify=expected,sys %t/header_first.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -fsyntax-only -Xclang -verify=expected,sys %t/definition_first.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify=expected,sys %t/types_after.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -I %t/leg -fsyntax-only -Xclang -verify=expected,leg %t/legacy.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t/types_body -fsyntax-only -Xclang -verify=expected,sys %t/body.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -fsyntax-only -Xclang -verify %t/own_name.c

//--- sys/lib.h
int lib_get(void); // sys-note {{declared here}}

//--- types/lib.h
#pragma once
#include_next <lib.h>
#pragma clang safe_c types
int lib_get(void);

//--- types_body/lib.h
#pragma once
#include_next <lib.h>
#pragma clang safe_c types
__unsafe int lib_get(void) { return 4; } // expected-error {{'lib_get' is declared by a system or legacy header or a types file}}

//--- leg/legacy.h
#pragma clang safe_c legacy
int leg_get(void); // leg-note {{declared here}}

//--- header_first.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include <lib.h>
_Thread_local int cell;
__unsafe int lib_get(void) { int *_Unchecked u = &cell; *u = 1; return 4; } // expected-error {{'lib_get' is declared by a system or legacy header or a types file}}

//--- definition_first.c
// expected-note@* 0+ {{above stopped the ownership check}}
_Thread_local int cell;
__unsafe int lib_get(void) { int *_Unchecked u = &cell; *u = 1; return 4; } // expected-error {{'lib_get' is declared by a system or legacy header or a types file}}
#include <lib.h>

//--- types_after.c
// expected-note@* 0+ {{above stopped the ownership check}}
_Thread_local int cell;
__unsafe int lib_get(void) { int *_Unchecked u = &cell; *u = 1; return 4; } // expected-error {{'lib_get' is declared by a system or legacy header or a types file}}
#include <lib.h>
int use(void) { return lib_get(); }

//--- legacy.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include <legacy.h>
_Thread_local int cell;
__unsafe int leg_get(void) { int *_Unchecked u = &cell; *u = 1; return 4; } // expected-error {{'leg_get' is declared by a system or legacy header or a types file}}

//--- body.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include <lib.h>

//--- own_name.c
#include <lib.h>
_Thread_local int cell;
__unsafe int own_get(void) { int *_Unchecked u = &cell; *u = 1; return 4; }
// expected-no-diagnostics
