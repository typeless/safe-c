// A struct with a field of an incomplete type has no layout, and an array whose
// size has an error has no size. A function that uses one is not proven, since
// the declaration's error stops the build; a function that does not is.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify-ignore-unexpected=note -verify %s

struct inner {
  struct missing m; // expected-error {{field has incomplete type 'struct missing'}}
  int n;
};
struct outer {
  int a[4];
  struct inner i;
};

int local(void) {
  struct inner x = {0};
  return x.n;
}

int nested(struct outer *o, int i) { return o->a[i]; }

void copy(struct outer *a, struct outer *b) { *a = *b; }

int element(struct inner *__counted_by(n) p, int n) { return p[n].n; }

unsigned long size(void) { return sizeof(struct outer); }

int table[TABLE_SIZE]; // expected-error {{use of undeclared identifier 'TABLE_SIZE'}}
int negative[-1]; // expected-error {{'negative' declared as an array with a negative size}}
missing_t settings; // expected-error {{unknown type name 'missing_t'}}

int in_table(unsigned long i) { return i < sizeof(table) / sizeof(table[0]); }

unsigned long settings_size(void) { return sizeof(settings); }

int subscript(int *__counted_by(4) p) { return p[sizeof(negative) > 3]; }

int alignment(int i) { return __alignof__(negative) > i; }

int label(int i) {
  switch (i) {
  case sizeof(negative):
    return 1;
  }
  return 0;
}

int other(int *__counted_by(n) p, int n) {
  return p[n]; // expected-error {{cannot prove 'n < n'}}
}
