// Sums in contracts Safe C refuses, and the two that a loop's _Invariant and a
// _Post state.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -mllvm -safe-c-ownership=false -verify %s

typedef __SIZE_TYPE__ size_t;
typedef unsigned __int128 u128;

int product(int a, int b, int c) _Pre(a * b < c); // expected-error {{'a * b' cannot be in a '_Pre'}}
int cancels(int a) _Pre(a - a < 1); // expected-error {{names no parameter}}
int same(int a, int b, int c) _Pre(a + b < c);
int same(int a, int b, int c) _Pre(c > b + a);
int other(int a, int b, int c) _Pre(a + b < c); // expected-note {{previous declaration is here}}
int other(int a, int b, int c) _Pre(a + 2 * b < c); // expected-error {{conflicting types for 'other'}}
int big(int a, int b) _Pre(4611686018427387904 * a < b); // expected-error {{too large for a contract}}
int bigger(int a, int b) _Pre(1048576 * (1048576 * (long)a) < b); // expected-error {{too large for a contract}}
struct each { int v[4]; int n; } _Invariant(v[] + n <= 4); // expected-error {{'v[]' bounds every element of 'v', so it may be compared only with integer constants}}
