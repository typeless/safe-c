// The value of 'x ?: y' is that of x where x is not 0, and y's own checks run
// only where x is 0.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-report -verify %s

int condition_kept(unsigned c, int d) {
  int a[4] = {0};
  return a[1] + ((c & 3) ?: a[2]) + a[(c & 3) ?: 2] + ((d || c) ?: a[3]);
}
int condition_kept_large(unsigned c) {
  int a[4] = {0};
  return a[(c & 7) ?: 2]; // expected-error {{Safe C cannot prove '(c & 7) ?: 2 < 4'}} expected-note {{}}
}
int condition_kept_other(unsigned c) {
  int a[4] = {0};
  return a[(c & 3) ?: 4]; // expected-error {{Safe C cannot prove '(c & 3) ?: 4 < 4'}} expected-note {{}}
}
int condition_kept_logical(int c, int d) {
  int a[2] = {0}, b[1] = {0};
  return a[(c || d) ?: 0] + b[(c && d) ?: 0]; // expected-error {{for 'b[(c && d) ?: 0]' ('b' holds 1 element)}} expected-note {{}}
}
int *condition_kept_pointer(int *__counted_by_or_null(4) p, int *__counted_by(4) q, int i) {
  int *__bidi_indexable r = p ?: q;
  return &r[3];
}
