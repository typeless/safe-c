// A pointer tested non-null stays non-null only while nothing can write it: a
// call whose _Writes does not say it writes nothing (memset and memcpy name
// their destination), a store of a pointer through another pointer, or
// _Take, may write a field reached through a pointer, a pointee, a global, or
// a local once its address is taken, so a test before either holds no more
// after it, and a test in a chain of && or || holds after the chain only when
// no later operand may write its place. A local before its address is taken, a
// call that writes nothing or only plain data, a store of plain data, and a
// store to another field of the same object keep the test, and a call's own
// arguments are checked before the call writes.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -verify %s

#include "Inputs/safe-c-core-call-row-types.h"

typedef __SIZE_TYPE__ size_t;
struct node { char *__null_terminated _Nullable name; char *__null_terminated _Nullable alt; int n; };
void g(struct node *n);
int check(struct node *n);
int calm(struct node *n) _Writes();
void touch(void);
void quiet(struct node *n) _Writes();
void bytes(char *__counted_by(n) d, size_t n) _Writes(d);
void set(char *__null_terminated _Nullable *_Nonnull out);
char *__null_terminated _Nullable gp;

size_t call_between(struct node *n) {
  if (!n->name)
    return 0;
  g(n);
  return strlen(n->name); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t call_in_and(struct node *n) {
  if (n->name && check(n))
    return strlen(n->name); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
  return 0;
}

size_t call_in_or(struct node *n) {
  if (!n->name || !check(n))
    return 0;
  return strlen(n->name); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t call_in_guard(struct node *n) {
  _Bool ok = n->name && check(n);
  if (!ok)
    return 0;
  return strlen(n->name); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t call_in_bool_cast(struct node *n) {
  return (_Bool)(n->name && check(n)) ? strlen(n->name) : 0; // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t call_before_test(struct node *n) {
  if (check(n) && n->name)
    return strlen(n->name);
  return 0;
}

size_t guard_local(char *__null_terminated _Nullable p, struct node *n) {
  _Bool ok = p && check(n);
  if (!ok)
    return 0;
  return strlen(p);
}

size_t negated_local(char *__null_terminated _Nullable p, struct node *n) {
  if (!(p && check(n)))
    return 0;
  return strlen(p);
}

size_t guard_writes_nothing(struct node *n) {
  _Bool ok = n->name && calm(n);
  if (!ok)
    return 0;
  return strlen(n->name);
}

size_t guard_stores_tested(char *__null_terminated _Nullable p) {
  _Bool ok = p && ((p = 0), 1);
  if (!ok)
    return 0;
  return strlen(p); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t negated_stores_tested(char *__null_terminated _Nullable p) {
  if (!(p && ((p = 0), 1)))
    return 0;
  return strlen(p); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t guard_builtin_result(struct node *n) {
  _Bool ok = n->name && __builtin_memset(n, 0, sizeof *n) != 0;
  if (!ok)
    return 0;
  return strlen(n->name); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t guard_counts_local(struct node *n, int k) {
  int i = 0;
  _Bool ok = n->name && i++ < k;
  if (!ok)
    return 0;
  return strlen(n->name);
}

size_t guard_writes_plain_data(struct node *n, char *__counted_by(4) d) {
  _Bool ok = n->name && (bytes(d, 4), 1);
  if (!ok)
    return 0;
  return strlen(n->name);
}

size_t and_without_call(struct node *n) {
  _Bool ok = n->name && n->n > 0;
  if (!ok)
    return 0;
  return strlen(n->name);
}

size_t escape_later(char *__null_terminated _Nullable s) {
  struct node local = {s, 0, 0};
  if (!local.name)
    return 0;
  touch();
  size_t k = strlen(local.name);
  g(&local);
  return k;
}

size_t escape_in_loop(char *__null_terminated _Nullable s, int k) {
  struct node local = {s, 0, 0};
  size_t t = 0;
  for (int i = 0; i < k; ++i) {
    if (!local.name)
      return t;
    touch();
    t += strlen(local.name); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
    g(&local);
  }
  return t;
}

size_t alias_store(struct node *n, struct node *m) {
  if (!n->name)
    return 0;
  m->name = 0;
  return strlen(n->name); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t pointee_call(char *__null_terminated _Nullable *pp) {
  if (!*pp)
    return 0;
  touch();
  return strlen(*pp); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t pointee_store(char *__null_terminated _Nullable *pp,
                     char *__null_terminated _Nullable *qq) {
  if (!*pp)
    return 0;
  *qq = 0;
  return strlen(*pp); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t global_call(void) {
  if (!gp)
    return 0;
  touch();
  return strlen(gp); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t global_store(char *__null_terminated _Nullable *qq) {
  if (!gp)
    return 0;
  *qq = 0;
  return strlen(gp); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t address_call(char *__null_terminated _Nullable p) {
  if (!p)
    return 0;
  set(&p);
  return strlen(p); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t library_memset(struct node *n) {
  if (!n->name)
    return 0;
  memset(n, 0, sizeof *n);
  return strlen(n->name); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t library_memcpy(struct node *n, const struct node *src) {
  if (!n->name)
    return 0;
  memcpy(n, src, sizeof *n);
  return strlen(n->name); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t take_direct(struct node *n) {
  if (!n->name)
    return 0;
  char *__null_terminated _Nullable t = _Take(n->name);
  (void)t;
  return strlen(n->name); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t take_alias(struct node *n, struct node *m) {
  if (!n->name)
    return 0;
  char *__null_terminated _Nullable t = _Take(m->name);
  (void)t;
  return strlen(n->name); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t field_address(char *__null_terminated _Nullable v) {
  struct node s = {v, 0, 0};
  if (!s.name)
    return 0;
  set(&s.name);
  return strlen(s.name); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t global_name_store(char *__null_terminated _Nullable *pp) {
  if (!*pp)
    return 0;
  gp = 0;
  return strlen(*pp); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t local_kept(char *__null_terminated _Nullable p) {
  if (!p)
    return 0;
  touch();
  return strlen(p);
}

size_t writes_nothing(struct node *n) {
  if (!n->name)
    return 0;
  quiet(n);
  return strlen(n->name);
}

size_t writes_nothing_pointer(struct node *n,
                              void (*quiet_ptr)(struct node *n) _Writes()) {
  if (!n->name)
    return 0;
  quiet_ptr(n);
  return strlen(n->name);
}

size_t writes_plain_data(struct node *n, char *__counted_by(4) b) {
  if (!n->name)
    return 0;
  bytes(b, 4);
  return strlen(n->name);
}

size_t plain_store(struct node *n, int *k) {
  if (!n->name)
    return 0;
  *k = 1;
  return strlen(n->name);
}

size_t other_field(struct node *n) {
  if (!n->name)
    return 0;
  n->alt = 0;
  return strlen(n->name);
}

size_t own_argument(struct node *n) {
  if (!n->name)
    return 0;
  return strlen(n->name);
}
