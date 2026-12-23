// A compound assignment whose value already has an error has no computation
// type; the lowering takes its result as unknown.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -internal-isystem %t/sys -verify %t/use.c

//--- sys/locale.h
char *setlocale(int category, const char *locale);

//--- use.c
#include <locale.h>
// expected-note@* 0+ {{above stopped the ownership check}}
int sum(int i) {
  long total = 0;
  total += setlocale(i, "C") != 0; // expected-error {{'setlocale' changes the locale every thread is using}}
  return (int)total;
}
