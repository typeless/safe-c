// A write of an object of type W changes only an object that is a W or sits
// inside one: a tested pointer field stays non-null across a call whose
// _Writes names only pointers to types that cannot hold the field's struct
// (a FILE, through fputs, fprintf, printf, puts, putchar and perror, which
// write stdout or stderr), and across a store of a type that cannot hold it
// ('_Bool', a struct with an _Invariant, a terminated array). A write that
// may reach the field (a pointer to a pointer, the field's struct, a struct
// holding it, an incomplete type) drops the test, and so does a write that
// may reach a pointer the path goes through ('h->np->name' across a write of
// h's struct). A test of '*pp', whose object may sit in anything, stays only
// across a write that holds no pointer.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -isystem %resource_dir/safe-c-libc -isystem %S/Inputs/safe-c-core-stdio \
// RUN:   -verify %s

#include <stdio.h>
#include <string.h>

struct node { char *__null_terminated _Nullable name; int n; };
struct outer { struct node in; int k; };
struct span { size_t len; size_t cap; } _Invariant(len <= cap);
struct other { char *__null_terminated _Nullable label; };

void set_pp(char *__null_terminated _Nullable *pp) _Writes(pp);
void set_node(struct node *m) _Writes(m);
void set_outer(struct outer *o) _Writes(o);
void set_other(struct other *o) _Writes(o);
void set_bytes(void *__sized_by(n) p, size_t n) _Writes(p);

size_t after_fputs(struct node *n, FILE *f) {
  if (!n->name)
    return 0;
  fputs("x", f);
  return strlen(n->name);
}

size_t after_fprintf(struct node *n, FILE *f) {
  if (!n->name)
    return 0;
  fprintf(f, "%d", 1);
  return strlen(n->name);
}

size_t after_printf(struct node *n) {
  if (!n->name)
    return 0;
  printf("%d", 1);
  return strlen(n->name);
}

size_t after_puts(struct node *n) {
  if (!n->name)
    return 0;
  puts("x");
  return strlen(n->name);
}

size_t after_putchar(struct node *n) {
  if (!n->name)
    return 0;
  putchar('x');
  return strlen(n->name);
}

size_t after_perror(struct node *n) {
  if (!n->name)
    return 0;
  perror("x");
  return strlen(n->name);
}

size_t after_other_struct(struct node *n, struct other *o) {
  if (!n->name)
    return 0;
  set_other(o);
  return strlen(n->name);
}

size_t after_bool_store(struct node *n, _Bool *b) {
  if (!n->name)
    return 0;
  *b = 1;
  return strlen(n->name);
}

size_t after_invariant_store(struct node *n, struct span *s) {
  if (!n->name)
    return 0;
  *s = (struct span){0, 0};
  return strlen(n->name);
}

struct label { char text[4] __null_terminated; };

size_t after_terminated_store(struct node *n, struct label *l) {
  if (!n->name)
    return 0;
  *l = (struct label){"abc"};
  return strlen(n->name);
}

size_t pointee_after_bool_store(char *__null_terminated _Nullable *pp,
                                _Bool *b) {
  if (!*pp)
    return 0;
  *b = 1;
  return strlen(*pp);
}

size_t after_pointer_to_pointer(struct node *n, char *__null_terminated _Nullable *pp) {
  if (!n->name)
    return 0;
  set_pp(pp);
  return strlen(n->name); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t after_same_struct(struct node *n, struct node *m) {
  if (!n->name)
    return 0;
  set_node(m);
  return strlen(n->name); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t after_holding_struct(struct node *n, struct outer *o) {
  if (!n->name)
    return 0;
  set_outer(o);
  return strlen(n->name); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t after_pointer_store(struct node *n, char *__null_terminated _Nullable *pp) {
  if (!n->name)
    return 0;
  *pp = 0;
  return strlen(n->name); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t pointee_after_fputs(char *__null_terminated _Nullable *pp, FILE *f) {
  if (!*pp)
    return 0;
  fputs("x", f);
  return strlen(*pp); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

size_t after_bytes(struct node *n, unsigned char *__counted_by(4) bytes) {
  if (!n->name)
    return 0;
  set_bytes(bytes, 4);
  return strlen(n->name);
}

size_t after_void_bytes(struct node *n, void *__sized_by(k) p, size_t k) {
  if (!n->name)
    return 0;
  set_bytes(p, k);
  return strlen(n->name); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

struct holder { struct node *np; };
void set_holder(struct holder *h) _Writes(h);

size_t through_held_pointer(struct holder *h) {
  if (!h->np->name)
    return 0;
  set_holder(h);
  return strlen(h->np->name); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

struct opaque;
void set_opaque(struct opaque *o) _Writes(o);

size_t after_incomplete(struct node *n, struct opaque *o) {
  if (!n->name)
    return 0;
  set_opaque(o);
  return strlen(n->name); // expected-error {{passing nullable pointer to nonnull parameter}} expected-note {{}}
}

void set_ints(int (*p)[]) _Writes(p);

size_t after_unsized_ints(struct node *n, int (*p)[]) {
  if (!n->name)
    return 0;
  set_ints(p);
  return strlen(n->name);
}

void set_text(char *__null_terminated _Nullable *_Nullable out) _Writes(out);
size_t across_null_argument(struct node *m) {
  if (!m->name)
    return 0;
  set_text(0);
  __unsafe { set_text(0); }
  return strlen(m->name);
}
