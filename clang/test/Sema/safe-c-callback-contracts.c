// _Pre and _Post on a declaration of a function pointer: a typedef, a field, a
// parameter or a variable. A call through it proves the _Pre and gets the
// _Post; a function stored in it must have the same contract.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s
// expected-note@* 0+ {{2 function bodies with errors were not checked}}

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
  return src->read(buf, n, src->ctx); // expected-error {{Safe C cannot prove 'n >= 1', which 'read' requires of every caller}} \
                                      // expected-note {{check it before the call, for example: if (n < 1) return -1;}}
  // expected-note@13 {{the '_Pre' is here}}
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
  src->read = bad_reader; // expected-error {{can treat memory as the wrong type}} expected-error {{incompatible function pointer types}} expected-note {{a pointer cast is allowed to 'void *'}}
}

struct source make(void *ctx) {
  struct source s = {good_reader, ctx};
  struct source t = {bad_reader, ctx}; // expected-error {{can treat memory as the wrong type}} expected-error {{incompatible function pointer types}} expected-note {{a pointer cast is allowed to 'void *'}}
  (void)t;
  return s;
}

size_t parse(reader_fn r, void *ctx); // expected-note {{passing argument to parameter}}
size_t parse_both(void *ctx) {
  return parse(good_reader, ctx) +
         parse(bad_reader, ctx); // expected-error {{can treat memory as the wrong type}} expected-error {{incompatible function pointer types}} expected-note {{a pointer cast is allowed to 'void *'}}
}

void copy_out(struct source *src) {
  reader_fn kept = src->read;
  char *_Nullable (*plain)(char *__counted_by(n) s, int n, void *ctx) =
      src->read; // expected-error {{this function has a _Pre, which a call through the converted pointer would not prove}}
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
  src->read = c ? good_reader : bad_reader; // expected-error {{conditional expression evaluates values with incompatible pointee types}}
  src->read = (reader_fn)bad_reader; // expected-error {{can treat memory as the wrong type}} expected-note {{a pointer cast is allowed to 'void *'}}
}

reader_fn give(int c) {
  if (c)
    return good_reader;
  return bad_reader; // expected-error {{can treat memory as the wrong type}} expected-error {{incompatible function pointer types}} expected-note {{a pointer cast is allowed to 'void *'}}
}

void hand_on(void (*use)(reader_fn)) {
  use(good_reader);
  use(bad_reader); // expected-error {{can treat memory as the wrong type}} expected-error {{incompatible function pointer types}} expected-note {{a pointer cast is allowed to 'void *'}}
}

int not_a_function _Post(return == 0); // expected-error {{_Pre and _Post apply to a function or a pointer to a function}}

typedef char *_Nullable (*plain_fn)(char *__counted_by(n) s, int n, void *ctx);

void into_array(int i) {
  reader_fn t[2] = {good_reader, good_reader};
  t[1] = good_reader;
  t[1] = bad_reader; // expected-error {{can treat memory as the wrong type}} expected-error {{incompatible function pointer types}} expected-note {{a pointer cast is allowed to 'void *'}}
}

void into_counted(reader_fn _Nullable *__counted_by(n) t, int n) {
  if (n < 1)
    return;
  t[0] = good_reader;
  t[0] = bad_reader; // expected-error {{can treat memory as the wrong type}} expected-error {{incompatible function pointer types}} expected-note {{a pointer cast is allowed to 'void *'}}
}

void through_address(struct source *src) {
  reader_fn *pp = &src->read;
  *pp = good_reader;
  *pp = bad_reader; // expected-error {{can treat memory as the wrong type}} expected-error {{incompatible function pointer types}} expected-note {{a pointer cast is allowed to 'void *'}}
  plain_fn *q = &src->read; // expected-error {{can treat memory as the wrong type}} expected-note {{a pointer cast is allowed to 'void *'}} expected-error {{incompatible pointer types}}
  (void)q;
}

void bytes_into(struct source *src, struct source *other) {
  plain_fn p = 0;
  reader_fn r = good_reader;
  memcpy(&src->read, &r, sizeof r);
  memcpy(src, other, sizeof *src);
  memcpy(&src->read, &p, sizeof p); // expected-error {{which holds pointers, can forge a pointer}}
}

reader_fn give_reader(void);
void copy_unnamed(reader_fn *__counted_by(n) t, int n) {
  plain_fn a = give_reader(); // expected-error {{this function has a _Pre, which a call through the converted pointer would not prove}}
  (void)a;
  if (n < 1)
    return;
  plain_fn b = t[0]; // expected-error {{this function has a _Pre, which a call through the converted pointer would not prove}}
  (void)b;
}

struct padded {
  int : 3;
  reader_fn r;
};
void after_padding(void) {
  struct padded p = {bad_reader}; // expected-error {{can treat memory as the wrong type}} expected-error {{incompatible function pointer types}} expected-note {{a pointer cast is allowed to 'void *'}}
  (void)p;
}

reader_fn _Nullable twice _Post(return == 0); // expected-error {{_Pre and _Post apply to a function or a pointer to a function}}

void *_Nullable malloc(__SIZE_TYPE__ n);
void on_heap(void) {
  reader_fn _Nullable *_Owned _Nullable p = malloc(sizeof(reader_fn));
  if (!p)
    return;
  *p = good_reader;
  *p = bad_reader; // expected-error {{can treat memory as the wrong type}} expected-error {{incompatible function pointer types}} expected-note {{a pointer cast is allowed to 'void *'}}
  free(p);
}

void argument_to_unnamed(void (*uses[2])(reader_fn)) {
  uses[0](bad_reader); // expected-error {{can treat memory as the wrong type}} expected-error {{incompatible function pointer types}} expected-note {{a pointer cast is allowed to 'void *'}}
}

void store_after_arithmetic(reader_fn *__counted_by(n) t, int n) {
  if (n < 2)
    return;
  *(t + 1) = bad_reader; // expected-error {{can treat memory as the wrong type}} expected-error {{incompatible function pointer types}} expected-note {{a pointer cast is allowed to 'void *'}}
}

void store_through_either(struct source *a, struct source *b, int c) {
  *(c ? &a->read : &b->read) = bad_reader; // expected-error {{can treat memory as the wrong type}} expected-error {{incompatible function pointer types}} expected-note {{a pointer cast is allowed to 'void *'}}
}

void store_typeof(struct source *a) {
  __typeof__(a->read) q = bad_reader; // expected-error {{can treat memory as the wrong type}} expected-error {{incompatible function pointer types}} expected-note {{a pointer cast is allowed to 'void *'}}
  (void)q;
}

void copy_bytes_through_void(struct source *src) {
  plain_fn p = 0;
  memcpy((void *)&src->read, (void *)&p, sizeof p); // expected-error {{which holds pointers, can forge a pointer}}
}

void post_only_nested(post_only_fn *__counted_by(n) t, int n) {
  plain_fn *q = t; // expected-error {{can treat memory as the wrong type}} expected-note {{a pointer cast is allowed to 'void *'}} expected-error {{incompatible pointer types}}
  (void)q;
}

char *_Nullable redeclared(char *__counted_by(n) s, int n, void *ctx)
    _Pre(n >= 1) _Post(return == 0 || _Terminated(s));
char *_Nullable redeclared(char *__counted_by(n) s, int n, void *ctx);

void keeps_first_contract(void) {
  reader_fn r = redeclared;
  plain_fn p = redeclared; // expected-error {{this function has a _Pre, which a call through the converted pointer would not prove}}
  (void)r;
  (void)p;
}

typedef int (*pre_only_fn)(char *__counted_by(n) s, int n) _Pre(n >= 1);
typedef int (*no_contract_fn)(char *__counted_by(n) s, int n);
typedef int (*gives_nonneg_fn)(char *__counted_by(n) s, int n) _Post(return >= 0);
pre_only_fn get_pre_only(void);
no_contract_fn get_no_contract(void);
static int needs_one(char *__counted_by(n) s, int n) _Pre(n >= 1) { return 0; }
static int no_promise(char *__counted_by(n) s, int n) { return 0; }

void nested_result(char *__counted_by(m) buf, int m) {
  no_contract_fn (*g)(void) = get_pre_only; // expected-error {{can treat memory as the wrong type}} expected-error {{incompatible function pointer types}} expected-note {{a pointer cast is allowed to 'void *'}}
  (void)g;
}

void calls_plain(no_contract_fn p);
void nested_parameter(void) {
  void (*g)(pre_only_fn) = calls_plain; // expected-error {{can treat memory as the wrong type}} expected-error {{incompatible function pointer types}} expected-note {{a pointer cast is allowed to 'void *'}}
  (void)g;
}

pre_only_fn shared = needs_one; // expected-note {{previous definition is here}}
extern no_contract_fn shared; // expected-error {{redeclaration of 'shared' with a different type}}

void take_pre_only(pre_only_fn p); // expected-note {{previous declaration is here}}
void take_pre_only(no_contract_fn p); // expected-error {{conflicting types for 'take_pre_only'}}

__typeof__(needs_one) typed_like;

void conversions_that_keep(pre_only_fn r) {
  _Bool b = r;
  _Atomic(pre_only_fn) a = r;
  pre_only_fn back = a;
  (void)b;
  (void)back;
}

void through_void_pointer_pointer(pre_only_fn *pp) {
  void **v = (void **)pp; // expected-error {{can treat memory as the wrong type}} expected-note {{a pointer cast is allowed to 'void *'}}
  (void)v;
}
