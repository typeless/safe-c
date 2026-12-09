// A library's unannotated 'const char *' parameter says nothing about how much
// the library reads through it: 'print_n' reads its count, and 'print_line'
// could read a fixed size as well as a string. Outside the C library, whose
// functions Safe C itself describes, the caller imports a types file that
// says; without one the call is an error.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang_cc1 -triple arm64-apple-macosx -fsafe-c -fsafe-c-bounds=runtime -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %t/sys -fsyntax-only -verify %t/bare.c
// RUN: %clang_cc1 -triple arm64-apple-macosx -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %t/sys -I %t/types -fsyntax-only -verify %t/described.c

//--- sys/reader.h
void print_line(const char *line);
void print_n(const char *data, unsigned n);

//--- types/reader_types.h
#pragma clang safe_c types
#include <reader.h>
void print_line(const char *__null_terminated line);
void print_n(const char *__counted_by(n) data, unsigned n);

//--- bare.c
#include <reader.h>
void f(void) {
  char buf[4] = {'a', 'b', 'c', 'd'};
  print_line("abc"); // expected-error {{nothing says how much memory 'print_line' accesses}}
  print_n(buf, 4); // expected-error {{nothing says how much memory 'print_n' accesses}}
}

//--- described.c
#include <reader_types.h>
void f(void) {
  char buf[4] = {'a', 'b', 'c', 'd'}; // expected-note {{'buf' declared here}}
  print_line("abc");
  print_n(buf, 4);
  print_n(buf, 10); // expected-error {{always fails}}
}
