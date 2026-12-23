// The address of a function of a legacy header that a types file describes:
// its type carries what the types file says, so a call through the pointer is
// checked as one that names it. One that no types file describes is refused.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -fsyntax-only -Xclang -verify=expected,runtime -I %t %t/use.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -fsyntax-only -Xclang -verify=expected,proven -I %t %t/use.c

//--- old.h
#pragma clang safe_c legacy
void put(int *buf, int n);
void raw(int *buf, int n);

//--- old-types.h
#pragma once
#include "old.h"
#pragma clang safe_c types
void put(int *__counted_by(n) buf, int n);

//--- use.c
#include "old-types.h"
// expected-note@* 0+ {{above stopped the ownership check}}
typedef void sink(int *__counted_by(n) buf, int n);
sink *described(void) { return put; }
int undescribed(void) { return &raw != 0; } // runtime-error {{'raw' is checked only when called by name}} proven-error {{no types file describes 'raw'}}
