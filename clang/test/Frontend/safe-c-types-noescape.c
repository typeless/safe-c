// A types file's redeclaration of a library function is believed as its
// contract, '_Noescape' included: the merged type keeps what the types file
// says of each parameter (its terminator too), not only what both say.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false -isystem %t/sys -I %t/types -fsyntax-only -Xclang -ast-dump %t/use.c | FileCheck %s
// RUN: %clang -fsafe-c -mllvm -safe-c-ownership=false -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/field.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/result.c

//--- sys/log.h
void log_line(const char *line);
struct span { const char *p; };
struct span find(const char *s);

//--- types/log_types.h
#pragma clang safe_c types
#include <log.h>
void log_line(const char *__null_terminated line _Noescape);
struct span find(const char *__null_terminated s _Noescape);

//--- use.c
#include <log_types.h>
void f(void) { log_line("a"); }

//--- field.c
// expected-no-diagnostics
#include <log_types.h>
struct out { unsigned long n; char *__counted_by(n) buffer; };
void g(struct out *o) { log_line(o->buffer); }

//--- result.c
#include <log_types.h>
int h(void) {
  char buf[8] = "abc";
  struct span r = find(buf); // expected-error {{the result is a string inside a buffer}}
  return r.p != 0;
}

// CHECK: FunctionDecl {{.*}} prev {{.*}} log_line 'void (__attribute__((noescape)) const char *__single __terminated_by(0))'
