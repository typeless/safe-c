// A contracted prototype is not compatible with a function type without a
// prototype, which passes any arguments and promises nothing; Safe C code
// does not call through one.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s

#include <safe-c-static-bounds-libc.h>

int forged(); // expected-note {{previous declaration is here}}
int forged(void) _Post(return >= 0); // expected-error {{conflicting types for 'forged'}}

int old_fn() { return -5; }
int (*var)() = old_fn; // expected-note 2 {{previous definition is here}}
extern int (*var)(void) _Post(return >= 0); // expected-error {{redeclaration of 'var' with a different type}} \
    // expected-warning {{attribute declaration must precede definition}}

static int needs_one(int n) _Pre(n >= 1) { return n; }
int (*loose)() = needs_one; // expected-error {{this function has a _Pre, which a call through the converted pointer would not prove}} \
    // expected-error {{can treat memory as the wrong type}} expected-error {{incompatible function pointer types}} expected-note {{a pointer cast is allowed to 'void *'}}

static int one(int a) { return a; }
extern int (*v)();
int call_v(void) { return v(); } // expected-error {{a call through 'int (*__single)()', a function type without a prototype, can pass the wrong number of arguments}}
int (*v)(int n) = one;

#include "Inputs/safe-c-legacy-sys-types.h"
static int zero(void) { return 0; }
int use_sys(void) { return legacy() + both(1) + later(); }
int call_sys(struct sysops *s) { return s->cb(); } // expected-error {{a call through 'int (*__single)()'}}
