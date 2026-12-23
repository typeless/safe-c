// A cast yields the value's non-atomic type (C23 6.5.4), so a cast to an
// '_Atomic' type is an error in Safe C; one a system header's macro spells
// converts to the non-atomic type.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %t/sys -verify %t/use.c

//--- sys/atom.h
#define ATOM(p) ((_Atomic(int *))(p))

//--- use.c
#include <atom.h>

int use(int *p) {
  int *q = (_Atomic(int *))p; // expected-error {{a cast converts to the non-atomic type; cast to 'int *' instead of '_Atomic(int *)'}}
  return *q;
}

long widen(int n) {
  return (_Atomic long)n; // expected-error {{a cast converts to the non-atomic type; cast to 'long' instead of '_Atomic(long)'}}
}

int macro(int *p) {
  int *q = ATOM(p);
  return *q;
}
