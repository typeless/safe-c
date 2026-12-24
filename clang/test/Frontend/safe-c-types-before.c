// A types file, passed with -include, describes a source file's own structs
// and static functions before that file defines them: the definitions stay
// plain C and take what the types file says. A definition that differs, or
// is annotated otherwise, is an error.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -include %t/types.h -fsyntax-only -Xclang -verify %t/use.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -std=c23 -include %t/types.h -fsyntax-only -Xclang -verify %t/use.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -include %t/types.h -fsyntax-only -Xclang -verify %t/misuse.c
// RUN: %clang -fsafe-c -include %t/types.h -fsyntax-only -Xclang -verify %t/differs.c
// RUN: %clang -fsafe-c -std=c23 -include %t/types.h -fsyntax-only -Xclang -verify=expected,c23 %t/differs.c
// RUN: %clang -fsafe-c -include %t/types.h -fsyntax-only -Xclang -verify %t/marked.c
// RUN: %clang -fsafe-c -include %t/marks.h -fsyntax-only -Xclang -verify %t/marks.c
// RUN: %clang -fsafe-c -std=c23 -include %t/marks.h -fsyntax-only -Xclang -verify %t/marks.c
// RUN: %clang -fsafe-c -include %t/invalid.h -fsyntax-only -Xclang -verify %t/invalid.c
// RUN: %clang -fsafe-c -std=c23 -include %t/invalid.h -fsyntax-only -Xclang -verify %t/invalid.c
// RUN: %clang -fsafe-c -w -include %t/undefined.h -fsyntax-only -Xclang -verify %t/undefined.c
// RUN: not %clang -fsafe-c -include %t/plain.h -fsyntax-only %t/redefined.c 2>&1 | FileCheck --check-prefix=PLAIN %t/redefined.c

//--- types.h
#include <stddef.h>
#pragma clang safe_c types
struct _View arr {
  int *_Nullable __counted_by_or_null(cap) p;
  size_t count, cap;
} _Invariant(count <= cap);
typedef struct _View {
  int *__counted_by(n) q;
  int n;
} vec;
struct flags {
  unsigned a : 3, b : 5;
  union {
    int i;
    char c[4];
  };
};
struct _View text {
  const char *s;
  int kind;
};
static int sum(const int *__counted_by(n) p, size_t n);
static int *_Nullable __counted_by_or_null(n) pick(int *_Nullable __counted_by_or_null(n) p, size_t n);
static int below(int n) _Pre(n > 0) _Post(return >= 0 && return < n);
static void rel(void *_Nullable __sized_by_or_null(0) b);
static size_t len(const char *s);
static int tail(const int *__counted_by(n) p, size_t n);

//--- use.c
// expected-no-diagnostics
#include <stddef.h>
struct arr {
  int *p;
  size_t count, cap;
};
typedef struct {
  int *q;
  int n;
} vec;
struct flags {
  unsigned a : 3, b : 5;
  union {
    int i;
    char c[4];
  };
};
struct text {
  const char *s;
  int kind;
};
static int sum(const int *p, size_t n);
static int sum(const int *p, size_t n) {
  int s = 0;
  for (size_t i = 0; i < n; i++)
    s ^= p[i];
  return s;
}
static int *pick(int *p, size_t n) { return p; }
static int below(int n);
static int below(int n) { return n - 1; }
static void rel(void *b) { (void)b; }
static size_t len(const char *s) {
  size_t n = 0;
  while (*s) {
    s++;
    n++;
  }
  return n;
}
int get(struct arr *a, size_t i) { return a->p && i < a->count ? a->p[i] : 0; }
int last(vec v) { return v.n > 0 ? v.q[v.n - 1] : 0; }
static int tail(const int *const p, size_t n) { return n ? p[n - 1] : 0; }
int run(void) {
  int a[4] = {1, 2, 3, 4};
  rel(a);
  int *r = pick(a, 4);
  return sum(a, 4) + a[below(4)] + (r ? r[3] : 0) + (int)len("x") + tail(a, 4);
}

//--- misuse.c
// expected-note@* 0+ {{}}
#include <stddef.h>
struct arr {
  int *p;
  size_t count, cap;
};
static int sum(const int *p, size_t n) { return p[n]; } // expected-error {{cannot prove 'n < n'}} expected-note 0+ {{}}
static int below(int n) { return n; } // expected-error {{cannot prove}} expected-note 0+ {{}}
void grow(struct arr *a) { a->count++; } // expected-error {{invariant of 'struct arr'}} expected-note 0+ {{}}
int run(void) {
  int a[4] = {1, 2, 3, 4};
  return sum(a, 5) + below(3); // expected-error {{with count value of 5 always fails}} expected-note 0+ {{}}
}

//--- differs.c
// expected-note@* 0+ {{}}
// expected-error@types.h:* {{a types file restates 'flags' with other fields, types or layout}}
#include <stddef.h>
struct arr { // expected-error 1+ {{}}
  long *p;
  size_t count, cap;
};
struct flags { // c23-error {{has an attribute}}
  unsigned a : 3, b : 5;
  union {
    int i;
    char c[4];
  };
} __attribute__((packed, aligned(1)));

//--- marked.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include <stddef.h>
// expected-error@types.h:* {{'p' is annotated where the program defines it}}
struct arr {
  int *_Nullable __counted_by_or_null(count) p; // expected-note {{}}
  size_t count, cap;
};
static int sum(const int *__sized_by(n) p, size_t n) { return 0; } // expected-error {{conflicting '__sized_by' attribute}}
// expected-note@types.h:* {{previous declaration is here}}

//--- marks.h
#pragma clang safe_c types
struct _View box { // expected-error {{'box' is annotated where the program defines it}}
  int *p;
};
struct range { // expected-error {{'range' is annotated where the program defines it}}
  int count, cap;
} _Invariant(count <= cap);
struct _Capability("mutex") mtx { int state; };
extern struct mtx big_lock;
struct guarded {
  struct { int v; } in; // expected-error {{'in' is annotated where the program defines it}}
  int hits;
};
struct same {
  int count, cap;
} _Invariant(count <= cap);

//--- marks.c
// expected-note@* 0+ {{above stopped the ownership check}}
struct _Private box { // expected-note {{'box' is defined here}}
  int *p;
};
struct range { // expected-note {{'range' is defined here}}
  int count, cap;
} _Invariant(count < cap);
struct guarded {
  struct { int v; } in _Guarded_by(big_lock); // expected-note {{'in' is defined here}}
  int hits;
};
struct same {
  int count, cap;
} _Invariant(count <= cap);

//--- invalid.h
#pragma clang safe_c types
struct unknown { int a; };
struct sized { int a; };
struct twice { int a; };
struct outer { struct { int a; } in; };
struct wrong { nothing_t a; }; // expected-error {{unknown type name 'nothing_t'}}

//--- invalid.c
// expected-note@* 0+ {{above stopped the ownership check}}
struct unknown { nothing_t a; }; // expected-error {{unknown type name 'nothing_t'}}
struct sized { int a[n]; }; // expected-error {{use of undeclared identifier 'n'}}
struct twice { int a; int a; }; // expected-error {{duplicate member 'a'}} expected-note {{}}
struct outer { struct { struct incomplete a; } in; }; // expected-error {{incomplete type}} expected-note {{}}
struct wrong { int a; };

//--- undefined.h
#include <stddef.h>
#pragma clang safe_c types
static int get(const int *__counted_by(n) p, size_t n); // expected-error {{'get' is 'static' and used, but this file does not define it}}
static int unused(int);

//--- undefined.c
// expected-note@* 0+ {{above stopped the ownership check}}
int run(void) {
  int a[4] = {1, 2, 3, 4};
  return get(a, 4); // expected-note {{used here}}
}

//--- plain.h
struct once {
  int a;
};

//--- redefined.c
struct once { // PLAIN: error: redefinition of 'once'
  int a;
};
