// Model audit 2026-11-30: promises the optimizer believes must be on the
// first declaration, and 'malloc' is replaced by the checked 'alloc_size'.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -include safec.h -verify %s

void die(int c);
_Noreturn void die(int c); // expected-error {{'die' gains a promise (noreturn, pure, const, malloc, nonnull, alignment, restrict)}}

int rd(int *p);
int rd(int *p) __attribute__((nonnull)); // expected-error {{'rd' gains a promise}}

_Noreturn void stop(int c);
_Noreturn void stop(int c); // ok: the same promise again

void *same(void *p) __attribute__((malloc)); // expected-error {{'malloc' promises fresh memory and nothing checks it}}
