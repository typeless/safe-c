// A function with a library function's name and more parameters than it: the
// ownership check compared it with the compiler's own declaration, and read a
// parameter that one does not have.
// RUN: %clang -fsafe-c -fsyntax-only -Xclang -verify %s
// expected-note@* {{above stopped the ownership check}}

struct pool;
struct node { int v; struct node *_In_pool _Nullable next; };

__unsafe int labs(int a, int b, int c) { return a + b + c; } // expected-error {{'labs' is a C library function of type}} expected-note {{'labs' is a builtin}}

int index(const int *__counted_by(n) p, int n, int i) { return p[i]; } // expected-error {{'index' is a C library function of type}} expected-note {{'index' is a builtin}}

int abs(int a, struct pool *p, struct node *_In_pool_of(p) n); // expected-error {{'abs' is a C library function of type}} expected-note {{'abs' is a builtin}}
