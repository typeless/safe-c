// In a function that keeps its run-time bounds checks, contracts are still
// proven: a function that relies on one may be called from it. Its own
// accesses are not proven.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

typedef __SIZE_TYPE__ size_t;

__bounds_proven int at(const int *__counted_by(n) a, size_t n, size_t i)
    _Pre(i < n) { // expected-note {{the '_Pre' is here}}
  return a[i];
}

int unproven_call(const int *__counted_by(n) a, size_t n, size_t i) {
  return at(a, n, i); // expected-error {{Safe C cannot prove 'i < n', which 'at' requires of every caller}} expected-note {{check it before the call}}
}

int proven_call(const int *__counted_by(n) a, size_t n, size_t i) {
  if (i >= n)
    return 0;
  return at(a, n, i);
}

int access_only(const int *__counted_by(n) a, size_t n, size_t i) {
  return a[i];
}

int access_beside_contract(const int *__counted_by(n) a, size_t n, size_t i) {
  int first = a[i];
  if (n == 0)
    return first;
  return first + at(a, n, 0);
}

struct ring {
  int buf[8];
  size_t pos;
} _Invariant(pos < 8); // expected-note {{the invariant is written here}}

void unproven_write(struct ring *r, size_t pos) {
  r->pos = pos; // expected-error {{Safe C cannot prove 'pos < 8' after this write to 'r->pos'}} expected-note {{check the new value first}}
}

void proven_write(struct ring *r, size_t pos) {
  if (pos < 8)
    r->pos = pos;
}

size_t unproven_result(size_t n) _Post(return <= n) { // expected-note {{the function promises it here}}
  return n + 1; // expected-error {{Safe C cannot prove '(n + 1) <= n' at this return from 'unproven_result'}} expected-note {{return here only after a check}}
}
