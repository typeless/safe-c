// '_Thread_variable' says that a variable is each thread's own and is used
// only by name, as errno is; in a types file, also that a function returns
// the address of one. No pointer reaches it, so '_Writes' does not list it. A
// program puts it on the first declaration of its own 'static _Thread_local'
// number or struct: another file could declare one that is not static without
// the mark, and pass its address to a function here.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/named.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/address.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/declared.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/alone.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/late.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/misspelled.c
// RUN: %clang -fsafe-c -fsyntax-only -Xclang -verify %t/own.c
// RUN: %clang -fsafe-c -fsyntax-only -Xclang -verify %t/own_address.c
// RUN: %clang -fsafe-c -fsyntax-only -Xclang -verify %t/own_invariant.c

//--- sys/codec.h
extern int *codec_error_address(void);
#define codec_error (*codec_error_address())
extern _Thread_local int codec_state;
int *codec_both(void);
int codec_open(int kind);

//--- types/codec_types.h
#include <codec.h>
#pragma clang safe_c types
int *codec_error_address(void) _Writes() _Thread_variable;
extern _Thread_local int codec_state _Thread_variable;
int codec_open(int kind) _Writes();

//--- named.c
// expected-no-diagnostics
#include "codec_types.h"
void clear(void) _Writes() {
  codec_error = 0;
  codec_state = 0;
  codec_state++;
}
void ignore(void) { (void)codec_error; }
int failed(void) { return codec_error != 0 || codec_state < 0; }
unsigned long size(void) { return sizeof codec_error + sizeof codec_state; }

//--- address.c
// expected-note@* {{above stopped the ownership check}}
#include "codec_types.h"
int use(int *p);
int passed(void) {
  return use(&codec_error); // expected-error {{'codec_error_address' gives the address of a '_Thread_variable', used only by name}}
}
int passed_variable(void) {
  return use(&codec_state); // expected-error {{'codec_state' is a '_Thread_variable', used only by name}}
}
int passed_result(void) {
  return use(codec_error_address()); // expected-error {{'codec_error_address' gives the address of a '_Thread_variable', used only by name}}
}
void kept(void) {
  int *p = codec_error_address(); // expected-error {{'codec_error_address' gives the address of a '_Thread_variable', used only by name}}
  *p = 1;
}
#define MAX(a, b) ({ __typeof__(a) x_ = (a); __typeof__(b) y_ = (b); x_ > y_ ? x_ : y_; })
int larger(void) { return MAX(codec_error, 0) + MAX(codec_state, 0); }
int passed_builtin(void) {
  return use(__builtin_addressof(codec_error)) + // expected-error {{'codec_error_address' gives the address of a '_Thread_variable', used only by name}}
         use(__builtin_addressof(codec_state)); // expected-error {{'codec_state' is a '_Thread_variable', used only by name}}
}
int passed_real(void) {
  return use(&__real__ codec_error); // expected-error {{'codec_error_address' gives the address of a '_Thread_variable', used only by name}}
}
int through_pointer(void) {
  int *(*address)(void) _Writes() = codec_error_address; // expected-error {{'codec_error_address' gives the address of a '_Thread_variable', used only by name}}
  return use(address());
}

//--- misspelled.c
// expected-note@* {{above stopped the ownership check}}
// expected-note@* {{was not checked for nullable pointers}}
#include <codec.h>
int misspelled(void) {
  return codec_error + undeclared; // expected-error {{undeclared}}
}

//--- late.c
// expected-note@* {{above stopped the ownership check}}
#include <codec.h>
int early(void) { return codec_state; }
int early_result(void) { return codec_error; }
int early_both(void) { return *codec_both(); }
#include "late_types.h"

//--- types/late_types.h
#pragma once
#pragma clang safe_c types
extern _Thread_local int codec_state _Thread_variable; // expected-error {{'codec_state' gets a contract after it is used}}
int *codec_error_address(void) _Thread_variable; // expected-error {{'codec_error_address' gets a contract after it is used}}
int *codec_both(void) _Writes() _Thread_variable; // expected-error {{'codec_both' gets a contract after it is used}}

//--- types/alone_types.h
#pragma clang safe_c types
extern _Thread_local int alone _Thread_variable; // expected-error {{no such header declares 'alone' before here}}

//--- alone.c
#include "alone_types.h"
// expected-note@* {{above stopped the ownership check}}

//--- types/bad_types.h
#pragma once
#include <bad.h>
#pragma clang safe_c types
extern _Thread_local int bad_table[4] _Thread_variable; // expected-error {{'_Thread_variable' goes on a number or a struct, or on a function that returns a pointer to a number}}
typedef int bad_number _Thread_variable; // expected-error {{'_Thread_variable' goes on a number or a struct, or on a function that returns a pointer to a number}}
int bad_count(void) _Thread_variable; // expected-error {{'_Thread_variable' goes on a number or a struct, or on a function that returns a pointer to a number}}

//--- sys/bad.h
extern _Thread_local int bad_table[4];
int bad_count(void);

//--- declared.c
// expected-note@* {{above stopped the ownership check}}
#include "bad_types.h"
static _Thread_local int mine;
static _Thread_local int mine _Thread_variable; // expected-error {{the first declaration of 'mine' says '_Thread_variable'}}
static int shared _Thread_variable; // expected-error {{goes on a 'static _Thread_local' variable: 'shared' would}}
_Thread_local int visible _Thread_variable; // expected-error {{goes on a 'static _Thread_local' variable: 'visible' would}}
extern _Thread_local int declared _Thread_variable; // expected-error {{goes on a 'static _Thread_local' variable: 'declared' would}}
static _Thread_local int table[4] _Thread_variable; // expected-error {{goes on a number or a struct}}
int *mine_address(void) _Thread_variable; // expected-error {{put it in a types file}}

//--- own.c
// expected-no-diagnostics
struct failure {
  const char *_Static _Nullable reason;
  struct { int line, column; } at;
};
static _Thread_local struct failure last _Thread_variable;
static _Thread_local struct failure last;
static _Thread_local unsigned depth _Thread_variable;
int fail(const char *_Static reason, int line) _Writes() {
  last.reason = reason;
  last.at.line = line;
  last.at.column++;
  depth += 1;
  return 0;
}
void forget(void) _Writes() { last = (struct failure){0}; }
const char *_Static _Nullable reason(void) { return last.reason; }
int first_letter(void) {
  const char *_Static _Nullable why = last.reason;
  return why ? why[0] : 0;
}
int line(void) { return last.at.line + (int)depth; }

//--- own_invariant.c
// expected-note@* 0+{{above stopped the ownership check}}
struct kept { int n; } _Invariant(0 <= n);
struct outer { int k; struct kept in[2]; };
static _Thread_local struct kept direct _Thread_variable; // expected-error {{the '_Invariant' of 'struct kept'}}
static _Thread_local struct outer nested _Thread_variable; // expected-error {{the '_Invariant' of 'struct kept'}}

//--- own_address.c
// expected-note@* {{above stopped the ownership check}}
struct failure {
  int line;
  char text[8];
};
static _Thread_local struct failure last _Thread_variable;
int use(int *p);
int address_of_field(void) {
  return use(&last.line); // expected-error {{'last' is a '_Thread_variable', used only by name}}
}
char element(int i) {
  return last.text[i & 7]; // expected-error {{'last' is a '_Thread_variable', used only by name}}
}
int through_pointer(void) {
  struct failure *p = &last; // expected-error {{'last' is a '_Thread_variable', used only by name}}
  return p->line;
}
void listed(void) _Writes(&last.line); // expected-error {{any call may change a '_Thread_variable', so _Writes does not list one}}
int required(int n) _Pre(n < last.line); // expected-error {{cannot be in a '_Pre'}}
