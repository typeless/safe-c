// A constant offset further from its base than any object reaches: the store
// is not proven, and the offsets the prover adds up do not overflow.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-ownership=true -verify %s
// expected-note@* 0+ {{above stopped the ownership check}}

#define FAR (1LL << 61)

void below(char *__counted_by(16) p) {
  *(p + 1) = 1;
  *(p + 2) = 1;
  *(p - FAR - FAR - FAR - FAR) = 0; // expected-error {{cannot prove}} expected-note {{index the object}}
}

void above(char *__counted_by(16) p) {
  *(p + 1) = 1;
  *(p + FAR + FAR + FAR + (FAR - 1)) = 0; // expected-error {{cannot prove}} expected-note {{index the object}}
}

void of_slot(void) {
  char a[16];
  char *__bidi_indexable p = a;
  a[1] = 1;
  *(p - FAR - FAR - FAR - FAR) = 0;       // expected-error {{cannot prove}} expected-note {{index the object}}
  *(p + FAR + FAR + FAR + (FAR - 1)) = 0; // expected-error {{cannot prove}} expected-note {{index the object}}
}

int back(char *__counted_by(16) p) {
  p[1] = 1;
  return *(p + FAR + 1 - FAR);
}
