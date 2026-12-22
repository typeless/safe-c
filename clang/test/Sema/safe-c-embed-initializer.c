// An #embed in an initializer list covers one array element for each byte, and
// each of them is checked against the _Invariant.
// RUN: %clang_cc1 -std=c23 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-report -verify %s

struct bytes {
  unsigned char a[8];
} _Invariant(a[] < 70); // expected-note 3 {{the invariant is written here}}
struct ints {
  int a[8];
} _Invariant(a[] < 70); // expected-note 4 {{the invariant is written here}}

int byte_of(int i) {
  int b[70] = {0};
  struct bytes v = {.a = { // expected-error {{Safe C cannot prove '#embed < 70' for this initializer of 'struct bytes', as its invariant requires}}
#embed "Inputs/safe-c-embed.bin"
  }};
  if (i < 0 || i >= 8)
    return 0;
  return b[v.a[i]];
}
void locals(void) {
  struct ints first = {.a = { // expected-error {{Safe C cannot prove '#embed < 70' for this initializer of 'struct ints', as its invariant requires}}
#embed "Inputs/safe-c-embed.bin"
  }};
  struct ints middle = {.a = {1, // expected-error {{Safe C cannot prove '#embed < 70' for this initializer of 'struct ints', as its invariant requires}}
#embed "Inputs/safe-c-embed.bin"
  , 5}};
  struct ints after = {.a = {
#embed "Inputs/safe-c-embed-small.bin"
  , 70}}; // expected-error@-2 {{Safe C cannot prove '70 < 70' for this initializer of 'struct ints', as its invariant requires}}
  struct bytes holds = {.a = {1,
#embed "Inputs/safe-c-embed-small.bin"
  }};
}

struct bytes global = {.a = { // expected-error {{Safe C cannot prove '#embed < 70' for this initializer of 'struct bytes', as its invariant requires}}
#embed "Inputs/safe-c-embed.bin"
}};
struct bytes global_after = {.a = {0, // expected-error {{Safe C cannot prove '#embed < 70' for this initializer of 'struct bytes', as its invariant requires}}
#embed "Inputs/safe-c-embed.bin"
}};
struct ints global_ints = { // expected-error {{Safe C cannot prove '#embed < 70' for this initializer of 'struct ints', as its invariant requires}}
#embed "Inputs/safe-c-embed.bin"
};
struct ints global_holds = {
#embed "Inputs/safe-c-embed-small.bin"
};
