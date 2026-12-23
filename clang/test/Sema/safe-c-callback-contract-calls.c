// Calls through any expression of a contracted function pointer type prove the
// _Pre: an array element, a dereference, a call result and a conditional.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s

#include <safe-c-static-bounds-libc.h>

typedef char *_Nullable (*reader_fn)(char *__counted_by(n) s, int n, void *ctx)
    _Pre(n >= 1) _Post(return == 0 || _Terminated(s)); // #reader

struct source {
  reader_fn read;
  void *ctx;
};

reader_fn give_reader(void);

void call_element(reader_fn *__counted_by(n) t, int n,
                  char *__counted_by(m) buf, int m, void *ctx) {
  if (n < 1)
    return;
  t[0](buf, m, ctx); // expected-error {{Safe C cannot prove 'm >= 1', which the type of the called pointer requires of every caller}} \
      // expected-note@#reader {{the '_Pre' is here}} expected-note {{check it before the call, for example: if (m < 1) return -1;}}
}

void call_through_deref(struct source *src, char *__counted_by(m) buf, int m) {
  reader_fn *pp = &src->read;
  (*pp)(buf, m, src->ctx); // expected-error {{Safe C cannot prove 'm >= 1', which 'pp' requires of every caller}} \
      // expected-note@#reader {{the '_Pre' is here}} expected-note {{check it before the call, for example: if (m < 1) return -1;}}
}

void call_result(char *__counted_by(m) buf, int m, void *ctx) {
  give_reader()(buf, m, ctx); // expected-error {{Safe C cannot prove 'm >= 1', which the type of the called pointer requires of every caller}} \
      // expected-note@#reader {{the '_Pre' is here}} expected-note {{check it before the call, for example: if (m < 1) return -1;}}
}

void call_either(struct source *a, struct source *b, int c,
                 char *__counted_by(m) buf, int m) {
  (c ? a->read : b->read)(buf, m, a->ctx); // expected-error {{Safe C cannot prove 'm >= 1', which the type of the called pointer requires of every caller}} \
      // expected-note@#reader {{the '_Pre' is here}} expected-note {{check it before the call, for example: if (m < 1) return -1;}}
}
