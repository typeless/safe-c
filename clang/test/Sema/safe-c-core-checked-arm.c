// The right operand of '&&' or '||' and an arm of '?:' that is a call with a
// checked buffer: the value the operator gives is the call's, so an index with
// it is not the constant its other arm gives.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-ownership=true -verify %s
// expected-note@* 0+ {{above stopped the ownership check}}

int rd(char *__counted_by(n) s, int n);

int after_and(int f, char *__counted_by(4) s) {
  int a[1] = {7};
  return a[f && rd(s, 4)]; // expected-error {{Safe C cannot prove '(f && rd(s, 4)) < 1'}} expected-note {{}}
}

int after_two_ands(int f, int g, char *__counted_by(4) s) {
  int a[1] = {7};
  return a[f && (g && rd(s, 4))]; // expected-error {{Safe C cannot prove '(f && (g && rd(s, 4))) < 1'}} expected-note {{}}
}

int after_or(int f, char *__counted_by(4) s) {
  int a[2] = {7, 8};
  return a[1 - (f || rd(s, 4))] + a[f || rd(s, 4)];
}

int kept(int f, char *__counted_by(4) s) _Post(return == 0) { // expected-note {{the function promises it here}}
  int k = f && rd(s, 4);
  return k; // expected-error {{Safe C cannot prove 'k == 0'}} expected-note {{}}
}

int conditional(int f, char *__counted_by(4) s) {
  int a[1] = {7};
  return a[f ? rd(s, 4) : 0]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int zero_or_one(int f, char *__counted_by(4) s) {
  int a[2] = {7, 8};
  return a[f && rd(s, 4)];
}
