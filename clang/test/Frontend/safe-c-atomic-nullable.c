// <stdatomic.h> operations read or write through their pointer as '*p' does,
// so a '_Nullable' one must be tested first (blind attack 2: atomic_store on a
// null pointer compiled and crashed at address 0).
// REQUIRES: system-darwin
// RUN: %clang -fsafe-c -fsyntax-only -Xclang -verify %s
#include <stdatomic.h>
void store(_Atomic int *_Nullable p) { atomic_store(p, 1); } // expected-error {{dereference of nullable pointer}} expected-note {{}}
int load(_Atomic int *_Nullable p) { return atomic_load(p); } // expected-error {{dereference of nullable pointer}} expected-note {{}}
void add(_Atomic int *_Nullable p) { atomic_fetch_add(p, 1); } // expected-error {{dereference of nullable pointer}} expected-note {{}}
_Bool swap(_Atomic int *p, int *_Nullable e) { return atomic_compare_exchange_strong(p, e, 2); } // expected-error {{dereference of nullable pointer}} expected-note {{}}
void tested(_Atomic int *_Nullable p) {
  if (p)
    atomic_store(p, 1);
}
