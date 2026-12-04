// _Pre and _Post on a declaration of a function pointer: a typedef, a field, a
// parameter or a variable. A call through it proves the _Pre and gets the
// _Post; a function stored in it must have the same contract.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s

#include <safe-c-static-bounds-libc.h>

typedef __SIZE_TYPE__ size_t;

typedef char *_Nullable (*reader_fn)(char *__counted_by(n) s, int n, void *ctx)
    _Pre(n >= 1) _Post(return == 0 || _Terminated(s));

struct source {
  reader_fn read;
  void *ctx;
};

size_t through_field(struct source *src, char *__counted_by(n) buf, int n) {
  if (n < 1)
    return 0;
  if (src->read(buf, n, src->ctx) == 0)
    return 0;
  return strlen(buf);
}

size_t through_param(char *_Nullable (*read)(char *__counted_by(n) s, int n, void *ctx)
                         _Post(return == 0 || _Terminated(s)),
                     void *ctx, char *__counted_by(n) buf, int n) {
  if (!read(buf, n, ctx))
    return 0;
  return strlen(buf);
}

char *_Nullable unchecked_size(struct source *src, char *__counted_by(n) buf, int n) {
  return src->read(buf, n, src->ctx); // expected-error {{Safe C cannot prove 'n >= 1' for this call to 'read'}} \
                                      // expected-note {{check it before the call, for example: if (n < 1) return -1;}}
  // expected-note@12 {{the precondition is written here}}
}

size_t unchecked_result(struct source *src, char *__counted_by(n) buf, int n) {
  if (n < 1)
    return 0;
  src->read(buf, n, src->ctx);
  return strlen(buf); // expected-error {{cannot}}
}

static char *_Nullable good_reader(char *__counted_by(n) s, int n, void *ctx)
    _Pre(n >= 1) _Post(return == 0 || _Terminated(s)) {
  s[0] = 0;
  return s;
}

static char *_Nullable bad_reader(char *__counted_by(n) s, int n, void *ctx) {
  return 0;
}

void store(struct source *src) {
  src->read = good_reader;
  src->read = bad_reader; // expected-error {{'bad_reader' does not have the contract of 'read'}}
}

struct source make(void *ctx) {
  struct source s = {good_reader, ctx};
  struct source t = {bad_reader, ctx}; // expected-error {{'bad_reader' does not have the contract of 'read'}}
  (void)t;
  return s;
}

size_t parse(reader_fn r, void *ctx);
size_t parse_both(void *ctx) {
  return parse(good_reader, ctx) +
         parse(bad_reader, ctx); // expected-error {{'bad_reader' does not have the contract of 'r'}}
}

void copy_out(struct source *src) {
  reader_fn kept = src->read;
  char *_Nullable (*plain)(char *__counted_by(n) s, int n, void *ctx) =
      src->read; // expected-error {{'read' has a _Pre, which a call through a pointer without it would not prove}}
  (void)kept;
  (void)plain;
}

typedef char *_Nullable (*post_only_fn)(char *__counted_by(n) s, int n, void *ctx)
    _Post(return == 0 || _Terminated(s));

size_t copied_post_only(post_only_fn f, void *ctx, char *__counted_by(n) buf, int n) {
  char *_Nullable (*plain)(char *__counted_by(n) s, int n, void *ctx) = f;
  if (!plain(buf, n, ctx))
    return 0;
  return strlen(buf); // expected-error {{cannot}}
}

void either(struct source *src, int c) {
  src->read = c ? good_reader : good_reader;
  src->read = c ? good_reader : bad_reader; // expected-error {{'bad_reader' does not have the contract of 'read'}}
  src->read = (reader_fn)bad_reader; // expected-error {{this value does not have the contract of 'read'}}
}

reader_fn give(int c) {
  if (c)
    return good_reader;
  return bad_reader; // expected-error {{'bad_reader' does not have the contract of 'reader_fn'}}
}

void hand_on(void (*use)(reader_fn)) {
  use(good_reader);
  use(bad_reader); // expected-error {{'bad_reader' does not have the contract of 'reader_fn'}}
}

int not_a_function _Post(return == 0); // expected-error {{_Pre and _Post apply to a function or a pointer to a function}}
