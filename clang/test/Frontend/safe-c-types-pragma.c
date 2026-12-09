// A restated library struct or a redeclared library function is believed as
// the library's contract only in a header marked '#pragma clang safe_c types'.
// Blind round 5 restated 'struct tm' in its own file with an '_Owned' tm_zone
// and freed what gmtime_r had set.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/ok.c
// RUN: %clang -fsafe-c -isystem %t/sys -fsyntax-only -Xclang -verify %t/restate.c
// RUN: %clang -fsafe-c -isystem %t/sys -fsyntax-only -Xclang -verify %t/redeclare.c
// RUN: %clang -fsafe-c -isystem %t/sys -fsyntax-only -Xclang -verify %t/plain.c
// RUN: %clang -fsafe-c -isystem %t/sys -fsyntax-only -Xclang -verify %t/bare.c
// RUN: %clang -fsafe-c -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/main.c

//--- sys/clock.h
struct clock { int sec; char *zone; };
int clock_now(struct clock *c);
char *clock_name(void);

//--- types/clock.h
#include_next <clock.h>
#pragma clang safe_c types
struct clock { int sec; const char *_Static _Nullable zone; };
int clock_now(struct clock *c);
char *_Static clock_name(void);
// A C library builtin with no contract of the compiler's own.
#include <wchar.h>
size_t wcslen(const wchar_t *s __attribute__((noescape)));

//--- ok.c
// expected-no-diagnostics
#include <clock.h>
int main(void) {
  struct clock c = {0};
  if (clock_now(&c) || !c.zone)
    return 1;
  return clock_name()[0] == c.zone[0] && wcslen(L"ab") == 2;
}

//--- restate.c
#include <stdlib.h>
#include <clock.h>
struct clock { int sec; char *_Owned _Nullable zone; }; // expected-error {{this restatement of 'clock' here is believed as the library's contract, and nothing checks it}}
int main(void) {
  struct clock c = {0};
  clock_now(&c); // expected-error {{no types file describes 'clock_now'}}
  free(_Take(c.zone)); // expected-error {{}}
  return 0;
}

//--- redeclare.c
#include <stdlib.h>
#include <clock.h>
char *_Owned clock_name(void); // expected-error {{this declaration of 'clock_name' here is believed as the library's contract}}
int main(void) {
  free(clock_name()); // expected-error {{no types file describes 'clock_name'}}
  return 0;
}

//--- plain.c
// A plain redeclaration outside a types file gives no contract.
#include <clock.h>
char *clock_name(void);
int main(void) {
  return clock_name()[0]; // expected-error {{no types file describes 'clock_name'}}
}

//--- bare.c
#include <clock.h>
int main(void) {
  char c = 0;
  __unsafe { c = clock_name()[0]; } // expected-error {{'clock_name' has no ownership contract}}
  return c;
}

//--- main.c
#pragma clang safe_c types // expected-error {{'#pragma clang safe_c types' marks a header}}
int main(void) { return 0; }
