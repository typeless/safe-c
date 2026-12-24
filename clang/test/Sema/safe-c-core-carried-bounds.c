// A pointer that carries its bounds and comes from memory or from a call has bounds that a check with
// '__ptr_upper_bound' reads, as a parameter has.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

typedef __SIZE_TYPE__ size_t;

struct image {
  unsigned char *_Nullable __indexable data;
  unsigned char *_Nullable __bidi_indexable cursor;
};
unsigned char *_Nullable __indexable make(void);

void field(struct image *m, unsigned n) {
  unsigned char *_Nullable out = m->data;
  unsigned char *__indexable p;
  if (!out)
    return;
  p = out;
  if (__ptr_upper_bound(p) - p < (long)n * 4)
    return;
  for (unsigned i = 0; i < n; ++i) {
    p[0] = p[2];
    p[3] = 1;
    p += 4;
  }
}

void field_past(struct image *m) {
  unsigned char *_Nullable p = m->data;
  if (!p || __ptr_upper_bound(p) - p < 4)
    return;
  p[4] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void unchecked(struct image *m) {
  unsigned char *_Nullable p = m->data;
  if (!p)
    return;
  p[0] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void result(void) {
  unsigned char *_Nullable p = make();
  if (!p || __ptr_upper_bound(p) - p < 4)
    return;
  p[3] = 1;
}

void result_again(void) {
  unsigned char *_Nullable p = make();
  if (!p || __ptr_upper_bound(p) - p < 4)
    return;
  p = make();
  if (p)
    p[3] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void result_each_time(int n) {
  unsigned char *_Nullable kept = 0;
  for (int i = 0; i < n; ++i) {
    unsigned char *_Nullable p = make();
    if (kept)
      kept[3] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
    if (!p)
      return;
    kept = p;
    if (__ptr_upper_bound(p) - p >= 4)
      p[3] = 1;
  }
}

void field_changed(struct image *m) {
  unsigned char *_Nullable p = m->data;
  if (!p || __ptr_upper_bound(p) - p < 4)
    return;
  m->data = make();
  p[3] = 1;
  p = m->data;
  if (p)
    p[3] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void cursor(struct image *m) {
  unsigned char *_Nullable p = m->cursor;
  if (p && p >= __ptr_lower_bound(p) && p <= __ptr_upper_bound(p) && __ptr_upper_bound(p) - p >= 4)
    p[3] = 1;
}

void cursor_below(struct image *m) {
  unsigned char *_Nullable p = m->cursor;
  if (p && p <= __ptr_upper_bound(p) && __ptr_upper_bound(p) - p >= 4)
    p[3] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void null(struct image *m) {
  int a[2];
  unsigned char *_Nullable p = m->data;
  if (p && __ptr_upper_bound(p) - p >= 4)
    p[3] = 1;
  if (!p)
    for (int i = 0; i < 3; i++)
      a[i] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void kept_from_before(int n) {
  unsigned char *_Nullable kept = 0;
  for (int i = 0; i < n; i++) {
    unsigned char *_Nullable p = make();
    if (!p)
      return;
    if (__ptr_upper_bound(p) - p >= 4 && kept)
      kept[3] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
    kept = p;
  }
}

void size_from_before(int n) {
  long size = 0;
  for (int i = 0; i < n; i++) {
    unsigned char *_Nullable p = make();
    if (!p)
      return;
    if (i && size >= 4)
      p[3] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
    size = __ptr_upper_bound(p) - p;
  }
}

void fill(unsigned char *__indexable p);
void passed_on(struct image *m) {
  unsigned char *_Nullable p = m->data;
  if (p)
    fill(p);
}

void passed_on_below(struct image *m) {
  unsigned char *_Nullable p = m->data;
  if (p)
    fill(p - 1); // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void passed_on_cursor(struct image *m) {
  unsigned char *_Nullable p = m->cursor;
  if (p)
    fill(p); // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void reported_once(unsigned char *__bidi_indexable p) {
  unsigned char c = p[1]; // expected-error {{cannot prove}} expected-note 0+ {{}}
  if (c)
    fill(p + 1);
  c = p[1];
  p[2] = 1; // expected-error {{cannot prove}} expected-note 0+ {{}}
}
