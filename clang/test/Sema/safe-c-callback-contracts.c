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
  src->read = (reader_fn)bad_reader; // expected-error {{'bad_reader' does not have the contract of 'reader_fn'}}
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

typedef char *_Nullable (*plain_fn)(char *__counted_by(n) s, int n, void *ctx);

void into_array(int i) {
  reader_fn t[2] = {good_reader, 0};
  t[1] = good_reader;
  t[1] = bad_reader; // expected-error {{'bad_reader' does not have the contract of 'reader_fn'}}
}

void into_counted(reader_fn _Nullable *__counted_by(n) t, int n) {
  if (n < 1)
    return;
  t[0] = good_reader;
  t[0] = bad_reader; // expected-error {{'bad_reader' does not have the contract of 'reader_fn'}}
}

void through_address(struct source *src) {
  reader_fn *pp = &src->read;
  *pp = good_reader;
  *pp = bad_reader; // expected-error {{'bad_reader' does not have the contract of 'reader_fn'}}
  plain_fn *q = &src->read; // expected-error {{a pointer to 'reader_fn' converts only to a pointer to the same contract}}
  (void)q;
}

void bytes_into(struct source *src, struct source *other) {
  plain_fn p = 0;
  reader_fn r = good_reader;
  memcpy(&src->read, &r, sizeof r);
  memcpy(src, other, sizeof *src);
  memcpy(&src->read, &p, sizeof p); // expected-error {{copying bytes into 'reader_fn' needs a source with the same contract}}
}

reader_fn give_reader(void);
void copy_unnamed(reader_fn *__counted_by(n) t, int n) {
  plain_fn a = give_reader(); // expected-error {{this value has a _Pre, which a call through a pointer without it would not prove}}
  (void)a;
  if (n < 1)
    return;
  plain_fn b = t[0]; // expected-error {{this value has a _Pre, which a call through a pointer without it would not prove}}
  (void)b;
}

struct padded {
  int : 3;
  reader_fn r;
};
void after_padding(void) {
  struct padded p = {bad_reader}; // expected-error {{'bad_reader' does not have the contract of 'r'}}
  (void)p;
}

reader_fn _Nullable twice _Post(return == 0); // expected-error {{_Pre and _Post apply to a function or a pointer to a function}}

void *_Nullable malloc(__SIZE_TYPE__ n);
void on_heap(void) {
  reader_fn _Nullable *_Owned _Nullable p = malloc(sizeof(reader_fn));
  if (!p)
    return;
  *p = good_reader;
  *p = bad_reader; // expected-error {{'bad_reader' does not have the contract of 'reader_fn'}}
  free(p);
}
