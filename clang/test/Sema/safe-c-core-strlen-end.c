// strlen(p) is where the string at p ends: that byte is inside p's bounds and
// is 0, until a store or a call that may write the string. The bounds that
// __unsafe_null_terminated_to_indexable gives hold the 0, and end after it.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -mllvm \
// RUN:   -safe-c-ownership=false -verify -verify-ignore-unexpected=note %s

#include "Inputs/safe-c-static-bounds-libc-types.h"

typedef __SIZE_TYPE__ size_t;
void ask(const char *__bidi_indexable s) _Pre(_Terminated(s)) _Writes();
void need(const char *__counted_by(n) s, size_t n) _Writes();
int fill(char *__counted_by(n) s _Noescape, int n) _Writes(s) _Post(return == 0 || _Terminated(s));
void unknown(void);

void at_end(void) { char s[8] = "abc"; size_t n = strlen(s); ask(s + n); }
void after_end(void) {
  char s[8] = "abc";
  size_t n = strlen(s);
  ask(s + n + 1); // expected-error {{Safe C cannot prove '_Terminated(s + n + 1)'}}
}
int last(void) {
  char s[16];
  size_t n;
  while (fill(s, sizeof s)) {
    n = strlen(s);
    if (n > 0 && s[n - 1] == 'x')
      return 1;
    ask(s + n);
  }
  return 0;
}
int last_not_tested(void) {
  char s[16];
  if (!fill(s, sizeof s))
    return 0;
  return s[strlen(s) - 1]; // expected-error {{cannot prove}}
}
void stale(void) {
  char s[16];
  if (!fill(s, sizeof s))
    return;
  size_t n = strlen(s);
  s[n] = 'x';
  ask(s + n); // expected-error {{Safe C cannot prove '_Terminated(s + n)'}}
}
void refilled(void) {
  char s[16];
  if (!fill(s, sizeof s))
    return;
  size_t n = strlen(s);
  if (fill(s, sizeof s))
    ask(s + n); // expected-error {{Safe C cannot prove '_Terminated(s + n)'}}
}

int whole(const char *s) { size_t n = strlen(s); const char *__indexable q = __unsafe_null_terminated_to_indexable(s); return q[n]; }
int past_whole(const char *s) {
  size_t n = strlen(s);
  const char *__indexable q = __unsafe_null_terminated_to_indexable(s);
  return q[n + 1]; // expected-error {{cannot prove}}
}
int walk(const char *s) { const char *__bidi_indexable q = __unsafe_null_terminated_to_indexable(s); while (*q) q++; return *q; }
int walk_past(const char *s) {
  const char *__bidi_indexable q = __unsafe_null_terminated_to_indexable(s);
  while (*q)
    q++;
  return q[1]; // expected-error {{cannot prove}}
}
void copied(const char *s) { size_t n = strlen(s) + 1; need(__unsafe_null_terminated_to_indexable(s), n); }
void copied_more(const char *s) {
  size_t n = strlen(s) + 2;
  need(__unsafe_null_terminated_to_indexable(s), n); // expected-error {{cannot prove the buffer passed to 'need'}}
}
void copied_stale(const char *s) {
  size_t n = strlen(s) + 1;
  unknown();
  need(__unsafe_null_terminated_to_indexable(s), n); // expected-error {{cannot prove the buffer passed to 'need'}}
}
void copied_alias(const char *s, char *__counted_by(1) t) {
  size_t n = strlen(s) + 1;
  t[0] = 0;
  need(__unsafe_null_terminated_to_indexable(s), n); // expected-error {{cannot prove the buffer passed to 'need'}}
}

void ask_four(const char *__counted_by(4) s) _Pre(_Terminated(s)) _Writes();
void later_end_kept(void) {
  char s[8] = "abcdefg";
  s[2] = 0;
  ask_four(s);
  ask(s + 5);
}
