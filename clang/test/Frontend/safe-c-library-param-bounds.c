// A pointer passed to a library parameter that the library declares without
// bounds reaches memory the caller cannot describe: the library may read or
// write any amount through it. A types file describes each library function a
// Safe C file calls, pointer parameter or not, so a call to one it does not
// describe is an error in every bounds mode and with ownership on or off.
// Described, the call is proved at compile time.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -std=c17 -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/use.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/described.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/owned.c
// RUN: %clang -std=c17 -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/restated.c
// RUN: %clang -std=c17 -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/redeclared.c
// RUN: %clang -std=c17 -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/libc.c
// RUN: %clang -std=c17 -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/libc_redeclared.c

//--- sys/poke.h
void poke(int *p);
void poke_described(int *p);
void poke_void(void *p);
void poke_n(int *p, int n);
void poke_va(int n, ...);
void poke_any();
static inline void poke_inline(int *p) { *p = 1; }
struct holder { int *p; };
int *poke_new(void) __attribute__((ownership_returns(poke)));
void poke_free(int *p) __attribute__((ownership_takes(poke, 1)));
void tick(int n);
int tick_described(int n);

//--- types/poke_types.h
#pragma clang safe_c types
#include <poke.h>
void poke_described(int *__single p);
void poke_void(void *p);
void poke_n(int *__counted_by(n) p, int n);
int tick_described(int n);

//--- types/poke_owned_types.h
#pragma clang safe_c types
#include <poke.h>
int *poke_new(void) __attribute__((ownership_returns(poke)));
void poke_free(int *p) __attribute__((ownership_takes(poke, 1)));

//--- types/poke_va_types.h
#pragma clang safe_c types
#include <poke.h>
void poke_va(int n, ...);

//--- sys/string.h
typedef __SIZE_TYPE__ size_t;
char *strerror(int e);

//--- types/string_types.h
#pragma clang safe_c types
#include <string.h>
char *__null_terminated strerror(int e);

//--- use.c
#include <poke_types.h>
int main(int argc, char **argv) {
  int a[4] = {0, 0, 0, 0};
  poke(a); // expected-error {{no types file describes 'poke', so nothing says what it needs from its arguments; describe 'poke' in a types file}}
  poke(a + argc); // expected-error {{no types file describes 'poke'}}
  poke(0); // expected-error {{no types file describes 'poke'}}
  tick(1); // expected-error {{no types file describes 'tick'}}
  tick_described(1);
  void (*tick_ptr)(int) = tick; // expected-error {{no types file describes 'tick'}}
  tick_ptr(2);
  int (*described_ptr)(int) = tick_described;
  poke_va(1, a); // expected-error {{no types file describes 'poke_va'}}
  poke_any(a); // expected-error {{no types file describes 'poke_any'}}
  poke_inline(a + argc); // expected-error {{no types file describes 'poke_inline'}}
  struct holder h = {a};
  poke_va(1, h); // expected-error {{no types file describes 'poke_va'}}
  poke_free(a + argc); // expected-error {{no types file describes 'poke_free'}}
  poke_described(a);
  poke_n(a, 4);
  return a[0];
}

//--- described.c
#include <poke_types.h>
int main(int argc, char **argv) {
  int a[4] = {0, 0, 0, 0};
  poke_described(a + argc); // expected-error {{Safe C cannot prove 'a + argc' points to a whole element}} expected-note {{index the object from its start}}
  poke_n(a, argc); // expected-error {{Safe C cannot prove the buffer passed to the C library function 'poke_n'}} expected-note {{compare the size or count}}
  poke_void(a);
  return a[0];
}

//--- owned.c
// expected-no-diagnostics
#include <safec.h>
#include <poke_owned_types.h>
int main(void) {
  int *_Owned o = poke_new();
  poke_free(o);
  return 0;
}

//--- restated.c
#include <poke_va_types.h>
int main(int argc, char **argv) {
  int a[4] = {0, 0, 0, 0};
  poke_va(1, a); // expected-error {{nothing says how much memory 'poke_va' accesses}}
  return a[0];
}

//--- redeclared.c
#include <poke.h>
void poke_va(int n, ...);
int main(int argc, char **argv) {
  int a[4] = {0, 0, 0, 0};
  poke_va(1, a); // expected-error {{no types file describes 'poke_va'}}
  return a[0];
}

//--- libc.c
#include <string_types.h>
int main(void) {
  return strerror(1) != 0; // expected-error {{'strerror' may write its text into one buffer every thread shares}}
}

//--- libc_redeclared.c
#include <string.h>
char *__null_terminated strerror(int e);
int main(void) {
  return strerror(1) != 0; // expected-error {{'strerror' may write its text into one buffer every thread shares}}
}
