// A types file's restatement of a C library function is the function's latest
// declaration, and every rule Safe C has for the library's functions still
// applies to a call through it: a rule that adds an error asks whether any
// declaration of the function is the library's, so a program's own
// declaration after the header leaves it on too. A library fact the prover
// believes, and the exemption a library call gets, come only from a
// declaration the library wrote, never from a program definition, a program
// prototype, or the builtin's implicit declaration made in the program. A
// program's own '__unsafe' definition of a library function is an error
// (library-definition), and the same compile still checks its callers: the
// definition before the call gets none when the
// builtin, safec.h, a types file or a prototype declared the function before
// it, whichever of those rules reads the call, except that libraryPost asks
// the first declaration and believes a header's. A program cannot write the
// annotation a types file's declaration gets. A use of a global the library
// declares is decided by the nearest declaration at or before the one the use
// names that is a definition or the library's: a program definition makes the
// global the program's own, a library declaration keeps the rule, a
// program 'extern' decides nothing, and when nothing decides the rule is kept.
// A program's 'strlen' keeps the effect row of a declaration before it: the
// types file's, or safec.h's off Apple's targets.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -fsyntax-only -Xclang -verify=both,header %t/p.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify=both,types %t/p.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -fsyntax-only -Xclang -verify %t/plain.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macosx -fsyntax-only -Xclang -verify=expected,norow %t/own.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=x86_64-unknown-linux-gnu -nostdlibinc -fsyntax-only -Xclang -verify %t/own.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -DHEADER -fsyntax-only -Xclang -verify=expected,norow %t/own.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t/types -DHEADER -fsyntax-only -Xclang -verify %t/own.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macosx -fsyntax-only -Xclang -verify %t/own_proto.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macosx -Wno-implicit-function-declaration -fsyntax-only -Xclang -verify %t/own_implicit.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macosx -fsyntax-only -Xclang -verify %t/own_fread.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/own_arg.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/own_keep.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/own_alloc.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macosx -fsyntax-only -Xclang -verify %t/own_mark.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -DHEADER_FIRST -fsyntax-only -Xclang -verify %t/own_global.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false -isystem %t/sys -fsyntax-only -Xclang -verify %t/var_defined.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false -isystem %t/sys -fsyntax-only -Xclang -verify %t/var_redeclared.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false -isystem %t/sys -fsyntax-only -Xclang -verify %t/var.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/var.c

//--- sys/lib.h
typedef __builtin_va_list va_list;
typedef __SIZE_TYPE__ size_t;
int vprintf(const char *__null_terminated fmt, va_list ap) __attribute__((format(printf, 1, 0)));
void *__sized_by(n) valloc(size_t n) __attribute__((alloc_size(1)));
char *gets(char *s);
size_t strlen(const char *__null_terminated s);
int rand(void);
int lib_open(const char *__null_terminated path);
int helper(void);
int consume(const char *__null_terminated s, int k);
int keep(const char *__null_terminated p, int m);
void *__sized_by_or_null(c * s) mycalloc(size_t c, size_t s) __attribute__((alloc_size(1, 2)));

//--- types/lib.h
#pragma once
#include_next <lib.h>
#pragma clang safe_c types
int vprintf(const char *fmt, va_list ap) __attribute__((format(printf, 1, 0)));
void *valloc(size_t n) __attribute__((alloc_size(1)));
char *gets(char *s);
size_t strlen(const char *s) _Writes();
int lib_open(const char *path);
int helper(void);
int consume(const char *__null_terminated s, int k);
int keep(const char *__null_terminated p, int m);
void *__sized_by_or_null(c * s) mycalloc(size_t c, size_t s);

//--- p.c
// both-note@* 0+ {{above stopped the ownership check}}
#include <lib.h>
int format(va_list ap) { return vprintf("%d", ap); } // both-error {{nothing checks these arguments against the format}}
int line(void) { char b[8]; gets(b); return b[0]; } // both-error {{'gets' writes a line of any length into the buffer it is given}}
size_t (*len)(const char *__null_terminated) = strlen; // both-error {{'strlen' is checked only when called by name}}
int root(void) { char b[2]; b[0] = '.'; b[1] = 0; return lib_open(b); } // header-error {{no types file describes 'lib_open'}}
int fresh(void) { int **p = valloc(2 * sizeof(int *)); return p != 0; } // both-error {{'valloc' returns memory that is not zeroed}}
struct S { int n; int a[4]; };
int reads(struct S *p, const char *__null_terminated s) {
  if (p->n >= 0 && p->n < 4) {
    (void)strlen(s);
    return p->a[p->n]; // header-error {{Safe C cannot prove '0 <= p->n && p->n < 4'}} \
                     // header-note {{check it before the access}}
  }
  return 0;
}

//--- own.c
// expected-note@* 0+ {{above stopped the ownership check}}
#ifdef HEADER
#include <lib.h>
#endif
struct S { int n; int a[4]; };
struct W { struct S s; int secret; };
_Thread_local struct W gw = {{0, {1, 2, 3, 4}}, 42};
__unsafe __SIZE_TYPE__ strlen(const char *__null_terminated s) { struct W *_Unchecked u = &gw; u->s.n = 4; return 0; } // expected-error {{is declared by a system or legacy header or a types file}} expected-note@* {{declared here}}
int reads(struct S *p, const char *__null_terminated s) {
  if (p->n >= 0 && p->n < 4) {
    (void)strlen(s);
    return p->a[p->n]; // norow-error {{Safe C cannot prove '0 <= p->n && p->n < 4'}} \
                     // norow-note {{check it before the access}}
  }
  return 0;
}


//--- plain.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include <lib.h>
int rand(void);
int roll(void) { return rand(); } // expected-error {{'rand' uses one generator the whole program shares}}

//--- sys/vars.h
extern int optind;
extern int shared;

//--- types/vars.h
#pragma once
#include_next <vars.h>
#pragma clang safe_c types
extern int optind;

//--- var.c
#include <vars.h>
void set(void) { optind = 1; } // expected-error {{'optind' is a variable of the C library that any thread may change}}

//--- own_proto.c
// expected-note@* 0+ {{above stopped the ownership check}}
struct S { int n; int a[4]; };
struct W { struct S s; int secret; };
_Thread_local struct W gw = {{0, {1, 2, 3, 4}}, 42};
int toupper(int c);
int reads(struct S *p, unsigned char c) {
  if (p->n >= 0 && p->n < 4) {
    (void)toupper(c);
    return p->a[p->n]; // expected-error {{Safe C cannot prove '0 <= p->n && p->n < 4'}} \
                     // expected-note {{check it before the access}}
  }
  return 0;
}
__unsafe int toupper(int c) { struct W *_Unchecked u = &gw; u->s.n = 4; return c; } // expected-error {{is declared by a system or legacy header or a types file}} expected-note@* {{declared here}}

//--- own_global.c
// expected-no-diagnostics
struct _Capability("mutex") mtx { int state; };
struct mtx stats_lock;
#ifdef HEADER_FIRST
#include <vars.h>
#endif
int shared _Guarded_by(stats_lock);
int get(void) _Requires(stats_lock) { return shared; }

//--- own_implicit.c
// expected-note@* 0+ {{above stopped the ownership check}}
struct S { int n; int a[4]; };
struct W { struct S s; int secret; };
_Thread_local struct W gw = {{0, {1, 2, 3, 4}}, 42};
int reads(struct S *p, unsigned char c) {
  if (p->n >= 0 && p->n < 4) {
    (void)toupper(c);
    return p->a[p->n]; // expected-error {{Safe C cannot prove '0 <= p->n && p->n < 4'}} \
                     // expected-note {{check it before the access}}
  }
  return 0;
}
__unsafe int toupper(int c) { struct W *_Unchecked u = &gw; u->s.n = 4; return c; } // expected-error {{is declared by a system or legacy header or a types file}} expected-note@* {{declared here}}

//--- own_fread.c
// expected-note@* 0+ {{above stopped the ownership check}}
typedef __SIZE_TYPE__ size_t;
struct __sFILE { int x; };
typedef struct __sFILE FILE;
struct T { int tab[9]; int secret; };
_Thread_local int cell;
__unsafe size_t fread(void *__sized_by(s * n) p, size_t s, size_t n, FILE *f) { int *_Unchecked u = &cell; *u = 1; return 9; } // expected-error {{is declared by a system or legacy header or a types file}} expected-note@* {{declared here}}
int pick(struct T *t, FILE *f) {
  char b[8];
  size_t r = fread(b, 1, 8, f);
  return t->tab[r]; // expected-error {{Safe C cannot prove 'r < 9'}} \
                    // expected-note {{check it first}}
}

//--- own_arg.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include <lib.h>
_Thread_local int cell;
__unsafe int helper(void) { int *_Unchecked u = &cell; *u = 1; return 0; } // expected-error {{is declared by a system or legacy header or a types file}} expected-note@* {{declared here}}
int use(char *__counted_by(n) b, int n) {
  if (n < 1)
    return 0;
  b[0] = 0;
  return consume(b, helper()); // expected-error {{this buffer is checked for its terminator before the call, and this argument could change it after that}}
}

//--- own_keep.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include <lib.h>
_Thread_local unsigned long kept;
__unsafe int keep(const char *__null_terminated p, int m) { unsigned long *_Unchecked u = &kept; *u = (unsigned long)p; return m; } // expected-error {{is declared by a system or legacy header or a types file}} expected-note@* {{declared here}}
int store(void) {
  char buf[8];
  buf[0] = 'a';
  buf[1] = 0;
  (void)keep(buf, 0); // expected-error {{'p' may keep the pointer}}
  for (int i = 0; i < 8; i++)
    buf[i] = 'x';
  return 0;
}

//--- own_alloc.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include <lib.h>
struct S { int n; int a[4]; };
_Thread_local struct S gs;
__unsafe __attribute__((alloc_size(1, 2))) void *__sized_by_or_null(c * s) mycalloc(size_t c, size_t s) { struct S *_Unchecked u = &gs; u->n = 4; return 0; } // expected-error {{is declared by a system or legacy header or a types file}} expected-note@* {{declared here}}
int first_of(size_t n) {
  int *_Nullable p = mycalloc(n, sizeof(int));
  if (!p || n == 0)
    return 0;
  return p[0] + p[n - 1]; // expected-error {{Safe C cannot prove 'p[0]' is in bounds}} expected-error {{Safe C cannot prove 'p[n - 1]' is in bounds}} \
                          // expected-note 2 {{index the object from its start}}
}
int fresh(struct S *s) {
  int *_Nullable q = mycalloc(4, sizeof(int));
  if (!q)
    return 0;
  if (s->n < 0 || s->n >= 4)
    return 0;
  q[0] = 7;
  return s->a[s->n]; // expected-error {{Safe C cannot prove '0 <= s->n && s->n < 4'}} \
                     // expected-note {{check it before the access}}
}

//--- own_mark.c
// expected-note@* 0+ {{above stopped the ownership check}}
struct S { int n; int a[4]; };
struct W { struct S s; int secret; };
_Thread_local struct W gw = {{0, {1, 2, 3, 4}}, 42};
__unsafe __attribute__((annotate("safec_types"))) __SIZE_TYPE__ strlen( // expected-error {{'safec_types' is the compiler's own mark}} expected-error {{is declared by a system or legacy header or a types file}} expected-note@* {{declared here}}
    const char *__null_terminated s) { struct W *_Unchecked u = &gw; u->s.n = 4; return 0; }
int reads(struct S *p, const char *__null_terminated s) {
  if (p->n >= 0 && p->n < 4) {
    (void)strlen(s);
    return p->a[p->n]; // expected-error {{Safe C cannot prove '0 <= p->n && p->n < 4'}} \
                     // expected-note {{check it before the access}}
  }
  return 0;
}

//--- var_defined.c
int optind;
#include <vars.h>
void set(void) { optind = 1; } // expected-error {{'optind' is a variable of the C library that any thread may change}}

//--- var_redeclared.c
#include <vars.h>
int shared;
extern int shared;
void set_shared(void) { shared = 1; }
void set_shared_in_block(void) {
  extern int shared;
  shared = 2;
}
extern int optind;
void set_optind(void) { optind = 1; } // expected-error {{'optind' is a variable of the C library that any thread may change}}
