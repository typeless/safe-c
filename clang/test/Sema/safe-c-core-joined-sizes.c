// A pointer joined from objects of different sizes holds at least the smaller one: its upper bound is not that size.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

void may_be_null(int c, char *__counted_by(2) q, char *__counted_by_or_null(4) r) {
  char *__bidi_indexable _Nullable p = r;
  if (c)
    p = q;
  if (!p)
    return;
  p[1] = 1;
  if (__ptr_upper_bound(p) - p == 4)
    q[5] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void not_null(int c, char *__counted_by(2) q, char *__counted_by(4) r) {
  char *__bidi_indexable p = r;
  if (c)
    p = q;
  if (__ptr_upper_bound(p) - p == 4)
    q[5] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void one_size(char *__counted_by(2) q, char *__counted_by_or_null(4) r) {
  char *__bidi_indexable _Nullable p = r;
  if (!p)
    return;
  if (__ptr_upper_bound(p) - p != 4)
    q[5] = 1;
}

char *__indexable next(char *__indexable p);

void unknown_size(int c, char *__indexable p, char *__indexable q) {
  if (c)
    p = next(p);
  p++; // expected-error {{below its start}}
  if (__ptr_upper_bound(q) - q >= 3)
    q[2] = 1;
  if (__ptr_upper_bound(p) - p >= 3)
    p[3] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
}
