// A null check on a __null_terminated pointer carries through
// __null_terminated_to_indexable(), which keeps the pointer value. Found
// porting jsmn's tests. The conversion reads the string to find its end, so
// an operand that may be null is a nullable dereference.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s
// RUN: %clang_cc1 -fsyntax-only -fbounds-safety -include safec.h -verify=plain %s
// plain-no-diagnostics

void use(const char *__bidi_indexable p);

void narrowed(const char *_Nullable __null_terminated s) {
  if (s != 0)
    use(__null_terminated_to_indexable(s));
}

void unchecked(const char *_Nullable __null_terminated s) {
  use(__null_terminated_to_indexable(s)); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{add a null check before the call}} expected-error {{dereference of nullable pointer}} expected-note {{add a null check before dereferencing}}
}

void into_nullable(const char *_Nullable __null_terminated s) {
  const char *__indexable _Nullable q = __null_terminated_to_indexable(s); // expected-error {{dereference of nullable pointer}} expected-note {{add a null check before dereferencing}}
  (void)q;
}

void nonnull_operand(const char *__null_terminated s) {
  const char *__indexable q = __null_terminated_to_indexable(s);
  (void)q;
}

const char *__null_terminated _Nullable maybe_string(void);

void reassigned(const char *__null_terminated s) {
  s = maybe_string();
  const char *__indexable _Nullable q = __null_terminated_to_indexable(s); // expected-error {{dereference of nullable pointer}} expected-note {{add a null check before dereferencing}}
  (void)q;
}

void ints(const int *_Nullable __null_terminated s) {
  const int *__indexable _Nullable q = __null_terminated_to_indexable(s); // expected-error {{dereference of nullable pointer}} expected-note {{add a null check before dereferencing}}
  (void)q;
}

static const char *__null_terminated const table[2] = {"a", "bc"};

void element(unsigned i) {
  if (i < 2)
    use(__null_terminated_to_indexable(table[i]));
}
