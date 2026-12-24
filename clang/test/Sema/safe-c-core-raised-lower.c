// The lower bound of an '__indexable' pointer is the pointer itself, so that a step raises it, and a pointer made from
// it keeps the raised one.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

void parameter(char *__indexable p, int i) {
  int a[2];
  char *__indexable start = p;
  p += 1; // expected-error {{below its start}}
  if (start < __ptr_lower_bound(p))
    a[i] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void array(int i) {
  char b[4];
  int a[2];
  char *__indexable p = b;
  p += 1;
  if (b < __ptr_lower_bound(p))
    a[i] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void converted(char *__indexable p, int i) {
  int a[2];
  char *__indexable start = p;
  p += 1; // expected-error {{below its start}}
  char *__bidi_indexable q = p;
  q += 1;
  if (start < __ptr_lower_bound(q))
    a[i] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void not_raised(int i) {
  char b[4];
  int a[2];
  char *__bidi_indexable p = b;
  p += 1;
  if (b < __ptr_lower_bound(p))
    a[i] = 1;
}

void checked(char *__indexable p) {
  char *__bidi_indexable q = p;
  if (q >= __ptr_lower_bound(q) && q < __ptr_upper_bound(q))
    *q = 0;
}

void from_lower(char *__indexable p) {
  char *__bidi_indexable q = p;
  q += 1;
  q = __ptr_lower_bound(q);
  if (__ptr_upper_bound(q) - q >= 4)
    q[3] = 0;
  q[4] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

char *__indexable rewound(char *__bidi_indexable q, char *__indexable other) {
  char *__bidi_indexable o = other;
  if (o < __ptr_upper_bound(o))
    *o = 0;
  return __ptr_lower_bound(q);
}
