// A '_Private' struct's fields are set only inside '__unsafe', also
// through a braced list or compound literal (Fable review 2026-12-01: a list
// handed a thread handle a forged run).
// RUN: %clang_cc1 -mllvm -safe-c-redeclared=false -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

struct run { int x; };
struct _Private handle { struct run *_Nullable run; int result; };
struct outer { int k; struct handle h; };

__unsafe void handle_init(struct handle *h, struct run *_Nullable r) {
  *h = (struct handle){ .run = r, .result = 0 };
}

void lists(struct run *r) {
  struct handle a = { .run = r };          // expected-error {{'run' is a field of 'handle', which is '_Private'}}
  struct handle b = { .result = 3 };       // expected-error {{'result' is a field of 'handle', which is '_Private'}}
  struct outer o = { 1, r, 3 };            // expected-error {{'run' is a field of 'handle', which is '_Private'}}
  struct handle c;
  c = (struct handle){ .result = 1 };      // expected-error {{'result' is a field of 'handle', which is '_Private'}}
  struct handle z = {};
  struct outer p = { .k = 2 };
  handle_init(&z, r);
  (void)a; (void)b; (void)o; (void)c; (void)p;
}

struct _Private padded { int : 3; int run; };
struct _Private gap { int : 3; int a; int b; };

void after_padding(void) {
  struct padded q = { 5 };                 // expected-error {{'run' is a field of 'padded', which is '_Private'}}
  struct gap g = { .b = 7 };               // expected-error {{'b' is a field of 'gap', which is '_Private'}}
  (void)q; (void)g;
}
