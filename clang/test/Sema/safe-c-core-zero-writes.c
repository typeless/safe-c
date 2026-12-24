// A write of nothing but zeros keeps the 0 that ends a string, whether a store
// or a call whose _WritesZero says so makes it, and whether the string is the
// one written, another, a global or one a call's result promises. Any other
// write that may reach the string ends it. A call whose _Writes lists other
// memory does not write through its variable arguments. A write to a local
// also ends what is known through a pointer to const that may point into it.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-ownership=true -verify=expected,owner %s
// expected-note@* 0+ {{above stopped the ownership check}}

_Thread_local char text[16];
_Thread_local char other[16];
void clear(char *__counted_by(n) p, int n) _WritesZero(p);
void fill(char *__counted_by(n) p, int n) _Writes(p);
int note(const char *f, ...) _Writes(other);
int note_any(const char *f, ...);
int len(const char *__counted_by(n) s, int n) _Pre(_Terminated(s));
int rd(char *__counted_by(n) s, int n) _Pre(n >= 1) _Post(return == 0 || _Terminated(s));

int global_cleared(void) {
  text[15] = 0;
  clear(text, 4);
  return len(text, 16);
}

int other_cleared(void) {
  text[15] = 0;
  clear(other, 4);
  return len(text, 16);
}

int global_filled(void) {
  text[15] = 0;
  fill(text, 4);
  return len(text, 16); // expected-error {{cannot prove}}
}

int cleared_and_filled(void) {
  text[15] = 0;
  clear(text, 4);
  fill(text, 4);
  return len(text, 16); // expected-error {{cannot prove}}
}

int passed_as_variable_argument(void) {
  char local[4];
  char *p = local;
  local[3] = 0;
  note("s", p); // owner-error {{a function with '...' has no ownership rule}}
  return len(local, 4);
}

int passed_with_no_row(void) {
  char local[4];
  char *p = local;
  local[3] = 0;
  note_any("s", p); // owner-error {{a function with '...' has no ownership rule}}
  return len(local, 4); // expected-error {{cannot prove}}
}

int promised_then_zero(char *__counted_by(n) s, int n, char *q) _Pre(n >= 1) _Post(return == 0 || _Terminated(s)) {
  int r = rd(s, n);
  *q = 0;
  return r;
}

int promised_then_cleared(char *__counted_by(n) s, int n, char *q) _Pre(n >= 1) _Post(return == 0 || _Terminated(s)) {
  int r = rd(s, n);
  clear(q, 1);
  return r;
}

int promised_then_stored(char *__counted_by(n) s, int n, char *q) _Pre(n >= 1) _Post(return == 0 || _Terminated(s)) {
  int r = rd(s, n);
  *q = 1;
  return r; // expected-error {{Safe C cannot prove '_Terminated(s)'}}
}

const char *__counted_by(4) view(const char *__counted_by(4) s) _Writes();
int check(const char *__counted_by(4) s) _Writes() _Post(return == 0 || _Terminated(s));

int viewed(void) {
  char local[4] = {1, 1, 1, 1};
  char apart[4];
  const char *v = view(local);
  if (check(v) == 0)
    return 0;
  apart[3] = 1;
  return len(v, 4);
}

int viewed_then_filled(void) {
  char local[4] = {1, 1, 1, 1};
  const char *v = view(local);
  if (check(v) == 0)
    return 0;
  fill(local, 4);
  return len(v, 4); // expected-error {{cannot prove}}
}

int viewed_then_stored(void) {
  char local[4] = {1, 1, 1, 1};
  const char *v = view(local);
  if (check(v) == 0)
    return 0;
  local[3] = 1;
  return len(v, 4); // expected-error {{cannot prove}}
}
