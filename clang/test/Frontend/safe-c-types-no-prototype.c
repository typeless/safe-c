// A types file gives a contract to a function its header declares with '()', as
// Solaris's <errno.h> declares ___errno: not one of another type, and not
// after a use.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -std=c17 -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/use.c
// RUN: %clang -std=c17 -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/late.c

//--- sys/old.h
int old_index();
int *old_place();

//--- old_types.h
#pragma once
#include <old.h>
#pragma clang safe_c types
int old_index(void) _Writes() _Post(return >= 0 && return < 4);
long old_place(void) _Writes(); // expected-error {{conflicting types for 'old_place'}}

//--- use.c
// expected-note@* {{above stopped the ownership check}}
// expected-note@old.h:* {{previous declaration is here}}
#include "old_types.h"
int proven(int *__counted_by(4) a) { return a[old_index()]; }
int unproven(int *__counted_by(3) a) { return a[old_index()]; } // expected-error {{cannot prove}} expected-note {{}}

//--- late.c
// expected-note@* {{above stopped the ownership check}}
#include <old.h>
int early(void) { return old_index(); } // expected-error {{no types file describes 'old_index'}}
#include "late_types.h"

//--- late_types.h
#pragma clang safe_c types
int old_index(void) _Writes(); // expected-error {{'old_index' gets a contract after it is used}}
