// A '_Writes' that names a pointer to const is believed: the call may write
// what the pointer points to, so facts about it end.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s
struct one {
  int v;
  int *_Nullable p;
};
void set(const int *_Nullable p) _Writes(p);
void set_pointer(int *_Nullable const *p) _Writes(p);

int stale(const int *__counted_by(8) a, const struct one *s) {
  if (s->v < 0 || s->v >= 8)
    return 0;
  set(&s->v);
  return a[s->v]; // expected-error {{cannot prove}} expected-note {{check it before the access}}
}
int nothing_named(const int *__counted_by(8) a, const struct one *s) {
  if (s->v < 0 || s->v >= 8)
    return 0;
  set(0);
  return a[s->v];
}
int stale_null(const struct one *s) {
  if (!s->p)
    return 0;
  set_pointer(&s->p);
  return *s->p; // expected-error {{nullable}} expected-note {{add a null check}}
}

typedef const int number;
void set_number(number *p) _Writes(p);
int stale_typedef(int *__counted_by(8) a, struct one *s) {
  number *c = &s->v;
  if (s->v < 0 || s->v >= 8)
    return 0;
  set_number(c);
  return a[s->v]; // expected-error {{cannot prove}} expected-note {{check it before the access}}
}
int stale_local(int *__counted_by(8) a) {
  int i = 3;
  const int *c = &i;
  set(c);
  return a[i]; // expected-error {{cannot prove}} expected-note {{check it first}}
}
void clear_one(const struct one *p) _WritesZero(p);
int stale_zeroed(int *__counted_by(8) a, const struct one *s) {
  if (s->v < 1 || s->v >= 8)
    return 0;
  clear_one(s);
  return a[s->v - 1]; // expected-error {{cannot prove}} expected-note {{check it first}}
}
int take_string(const char *s);
void put(const char *__counted_by(n) b, __SIZE_TYPE__ n) _Writes(b);
int stale_terminator(void) {
  char name[8] = "";
  const char *c = name;
  put(c, 8);
  return take_string(name); // expected-error {{cannot prove a terminator}} expected-error {{checked for its terminator only for the call}}
}
