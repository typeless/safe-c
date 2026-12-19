// Owner out parameters, 'T *_Owned _Nullable *p': '*p' is an owner of the
// caller's, as 'h->v' is for 'struct { T *_Owned _Nullable v; } *h'. The
// callee may free or replace it; the call ends the caller's borrows of what
// it owned (safe-c-lean/OUTARGS.md, rules 14 and 15, and rule 9 for owner
// out arguments). One rejected program per Lean counterexample. A test
// before a call that may write the owner holds no more after it: the
// nullability analysis rejects those programs (null.c, lib-null.c) before
// the ownership check runs.
// REQUIRES: system-darwin
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -fsafe-c-bounds=runtime -fsyntax-only -ferror-limit=0 -Xclang -verify %t/a.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=runtime -isystem %t/sys -fsyntax-only -ferror-limit=0 -Xclang -verify %t/lib.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=runtime -fsyntax-only -ferror-limit=0 -Xclang -verify %t/global.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=runtime -fsyntax-only -ferror-limit=0 -Xclang -verify %t/null.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=runtime -isystem %t/sys -fsyntax-only -ferror-limit=0 -Xclang -verify %t/lib-null.c

//--- a.c
#include <stdlib.h>

// Accepted: the callee frees into null, fills, relays, reads, moves.
void drop(int *_Owned _Nullable *p) { free(_Take(*p)); }
void fill(int *_Owned _Nullable *p) {
  free(_Take(*p));
  *p = malloc(sizeof(int));
}
void relay(int *_Owned _Nullable *p) { drop(p); }
int peek(const int *q);
int look(int *_Owned _Nullable *p) { return *p ? peek(*p) : 0; }
int *_Owned _Nullable steal(int *_Owned _Nullable *p) { return _Take(*p); }
void put(int *_Owned _Nullable *p, int *_Owned q) {
  free(_Take(*p));
  *p = q;
}
int *_Nullable inside(int *_Owned _Nullable *p) { return *p; }
void bump(int *_Owned *p) { **p += 1; }
void two(int *_Owned _Nullable *p, int *_Owned _Nullable *q) {
  free(_Take(*p));
  free(_Take(*q));
}

// Accepted: the caller after the call. The caller cannot tell from the
// signature that the callee left null, so the leak rule still asks for x.
void packet_free_ok(void) {
  int *_Owned _Nullable __single x = malloc(sizeof(int));
  drop(&x);
  free(_Take(x));
}
int packet_free_leaks(void) {
  int *_Owned _Nullable __single x = malloc(sizeof(int));
  drop(&x);
  if (x)
    return *x; // expected-error {{'x' still owns memory when the function returns}}
  return 0;
}
int reuse_ok(void) {
  int *_Owned _Nullable __single x = malloc(sizeof(int));
  drop(&x);
  if (!x)
    x = malloc(sizeof(int));
  int r = 0;
  if (x) {
    *x = 1;
    r = *x;
  }
  free(_Take(x));
  return r;
}
int alloc_into_ok(void) {
  int *_Owned _Nullable __single x = 0;
  fill(&x);
  int r = 0;
  if (x) {
    *x = 2;
    relay(&x);
    if (x)
      r = *x;
  }
  free(_Take(x));
  return r;
}
int borrow_after_ok(void) {
  int *_Owned _Nullable __single x = malloc(sizeof(int));
  fill(&x);
  int r = 0;
  if (x) {
    int *b = x;
    r = *b;
  }
  free(_Take(x));
  return r;
}
void owner_param_ok(int *_Owned _Nullable __single q) {
  drop(&q);
  free(_Take(q));
}
void apart_ok(void) {
  int *_Owned _Nullable __single x = malloc(sizeof(int));
  int *_Owned _Nullable __single y = malloc(sizeof(int));
  two(&x, &y);
  free(_Take(x));
  free(_Take(y));
}
void nonnull_ok(int *_Owned __single x) {
  bump(&x);
  *x = 3;
  free(x);
}

// Rejected in the callee.
void free_without_take(int *_Owned _Nullable *p) {
  free(*p); // expected-error {{freed: this is a borrow, not an owner}}
}
void fill_over(int *_Owned _Nullable *p) {
  *p = malloc(sizeof(int)); // expected-error {{'*p' may still own memory when it is given another value; free it first (free(_Take(...))), or move it out with '_Take'}}
}
void store_borrow(int *_Owned _Nullable *p, int *q) {
  free(_Take(*p));
  *p = q; // expected-error {{stored: this is a borrow, not an owner}}
}
void copy_p(int *_Owned _Nullable *p) {
  int *_Owned _Nullable *q = p; // expected-error {{this holds pointers that are not owners, which nothing can end when their owner does}} expected-error {{'p' is an owner out parameter, which is not copied; use '*p', or pass 'p' on to another owner out parameter}}
  free(_Take(*q));
}
void reassign_p(int *_Owned _Nullable *p) {
  int *_Owned _Nullable __single y = 0;
  p = &y; // expected-error {{'p' is an owner out parameter, which keeps the address it was given; assign to '*p' instead}}
}
int see(const void *v);
int pass_p(int *_Owned _Nullable *p) {
  return see(p); // expected-error {{a pointer conversion between different types has no ownership rule}}
}
// What '*p' points to must stay what its type says: the nullability analysis
// does not check it through an owner out parameter passed on.
void nonnull_to_nullable(int *_Owned *p) {
  drop(p); // expected-error {{'p' leaves its caller a non-null owner, and 'drop' may leave null in it; pass it only to an owner out parameter without '_Nullable'}}
}
void nullable_to_nonnull(int *_Owned _Nullable *p) {
  bump(p); // expected-error {{'*p' may be null, and 'bump' takes a non-null owner; pass it only to an owner out parameter that is '_Nullable' too}}
}
// need_noEscapeChecked_oout, in the callee: a borrow is returned only from
// the first parameter that is not '_Owned'.
int *_Nullable second(int *q, int *_Owned _Nullable *p) {
  return *p; // expected-error {{a borrow may only be returned from inside the first parameter that is not '_Owned'}}
}

// need_callEndsOwned (rule 14): the call ends every borrow of what x owns.
int ends_owned(void) {
  int *_Owned _Nullable __single x = malloc(sizeof(int));
  int *_Nullable b = x; // expected-note {{'b' points into what 'x' owns from here}}
  drop(&x); // expected-note {{'drop' may change what 'x' owns, which can move or free what 'b' points to}}
  int r = b ? *b : 0; // expected-error-re {{'b' is tested after the call to 'drop' on line {{[0-9]+}}}} expected-note {{get 'b' again from 'x' after the call}}
  free(_Take(x));
  return r;
}

// need_ooutOwner (rule 15): the argument is '&x' of an owner, not of a borrow.
void owner_only(void) {
  int *_Owned _Nullable __single x = malloc(sizeof(int));
  int *_Owned _Nullable __single b = x; // a second owner is a move
  int *_Nullable __single c = b;
  drop(&c); // expected-error {{'c' is a borrow, so 'drop' could free what it points to through its owner out parameter; pass the address of the '_Owned' variable that owns it}}
  free(_Take(b));
}
// Rule 15, the parts the model builds into its syntax.
struct holder { int *_Owned _Nullable v; };
void field_arg(struct holder *h) {
  drop(&h->v); // expected-error {{the address of a field is passed as an owner out argument of 'drop', which has no rule; pass the struct that holds it}}
}
void computed_arg(int c) {
  int *_Owned _Nullable __single x = malloc(sizeof(int));
  int *_Owned _Nullable __single y = malloc(sizeof(int));
  drop(c ? &x : &y); // expected-error {{this value flows through '?:', which has no rule}}
  free(_Take(x));
  free(_Take(y));
}

// need_argsApart_oout (rule 9): no other argument reaches what x owns.
int frees_then_reads(int *_Owned _Nullable *p, const int *q) {
  free(_Take(*p));
  return *q;
}
int apart_self(void) {
  int *_Owned _Nullable __single x = malloc(sizeof(int));
  int r = 0;
  if (x)
    r = frees_then_reads(&x, x); // expected-error {{'frees_then_reads' may free or replace what its owner out argument owns, so no other argument of the call may reach it; pass the other argument after the call}}
  free(_Take(x));
  return r;
}
int apart_borrow(void) {
  int *_Owned _Nullable __single x = malloc(sizeof(int));
  int r = 0;
  int *_Nullable b = x;
  if (b)
    r = frees_then_reads(&x, b); // expected-error {{'frees_then_reads' may free or replace what its owner out argument owns, so no other argument of the call may reach it; pass the other argument after the call}}
  free(_Take(x));
  return r;
}
// need_argsApart_oout_twice.
void apart_twice(void) {
  int *_Owned _Nullable __single x = malloc(sizeof(int));
  two(&x, &x); // expected-error {{'two' may free or replace what its owner out argument owns, so no other argument of the call may reach it; pass the other argument after the call}}
  free(_Take(x));
}
// need_interior_oout (rule 3): a result may come from what '*p' holds, so it
// borrows from x.
int interior(void) {
  int *_Owned _Nullable __single x = malloc(sizeof(int));
  int *_Nullable r = inside(&x); // expected-note {{'r' points into what 'x' owns from here}}
  free(_Take(x));
  return r ? *r : 0; // expected-error-re {{'r' is tested after '_Take' on line {{[0-9]+}}}}
}
// need_noEscapeChecked_oout (rule 2): '_Noescape' does not change where a
// result may come from.
int *_Nullable inside_noescape(int *_Owned _Nullable *p _Noescape) { return *p; }
int noescape(void) {
  int *_Owned _Nullable __single x = malloc(sizeof(int));
  int *_Nullable r = inside_noescape(&x); // expected-note {{'r' points into what 'x' owns from here}}
  free(_Take(x));
  return r ? *r : 0; // expected-error-re {{'r' is tested after '_Take' on line {{[0-9]+}}}}
}

//--- sys/pkt.h
struct pkt { int size; };
struct pkt *pkt_alloc(void);
void pkt_free(struct pkt **p);
int pkt_len(const struct pkt *p);

//--- pkt_types.h
#include <pkt.h>
#pragma clang safe_c types
struct pkt *_Owned _Nullable pkt_alloc(void);
void pkt_free(struct pkt *_Owned _Nullable *p);
int pkt_len(const struct pkt *p);

//--- lib.c
// A library's free that takes the address of its handle, given its contract
// by a redeclaration: calls are checked as for the program's own.
#include "pkt_types.h"
int lib_ok(void) {
  struct pkt *_Owned _Nullable __single x = pkt_alloc();
  pkt_free(&x);
  if (!x)
    x = pkt_alloc();
  int n = x ? pkt_len(x) : 0;
  pkt_free(&x);
  (void)_Take(x); // null: what pkt_free promises, which its signature cannot say
  return n;
}
int lib_leaks(void) {
  struct pkt *_Owned _Nullable __single x = pkt_alloc();
  pkt_free(&x);
  return 0; // expected-error {{'x' still owns memory when the function returns}}
}
int lib_borrow(void) {
  struct pkt *_Owned _Nullable __single x = pkt_alloc();
  if (!x)
    return 0;
  const struct pkt *b = x; // expected-note {{'b' points into what 'x' owns from here}}
  pkt_free(&x); // expected-note {{'pkt_free' may change what 'x' owns, which can move or free what 'b' points to}}
  return pkt_len(b); // expected-error-re {{'b' is passed to 'pkt_len' after the call to 'pkt_free' on line {{[0-9]+}}}} expected-note {{get 'b' again from 'x' after the call}}
}

//--- global.c
// Rule 15 for a global: a global owner is rejected where it is declared, so
// its address never reaches a call.
#include <stdlib.h>
void drop(int *_Owned _Nullable *p) { free(_Take(*p)); }
int *_Owned _Nullable g; // expected-error {{can be changed by any thread}} expected-error {{'g' is shared by the whole program and holds a pointer; if it never changes put 'const' after the '*', otherwise keep it in a struct that main owns and pass that}}
void global_arg(void) { drop(&g); }

//--- null.c
#include <stdlib.h>
void drop(int *_Owned _Nullable *p);
void relay(int *_Owned _Nullable *p);
void bump(int *_Owned *p);
int relay_untested(int *_Owned _Nullable *p) {
  if (*p) {
    relay(p);
    return **p; // expected-error {{dereference of nullable pointer}} expected-note {{add a null check}}
  }
  return 0;
}
int tests_p_not_star_p(int *_Owned _Nullable *p) {
  if (*p) {
    relay(p);
    if (p)
      return **p; // expected-error {{dereference of nullable pointer}} expected-note {{add a null check}}
  }
  return 0;
}
void untested_to_nonnull(void) {
  int *_Owned _Nullable __single x = malloc(sizeof(int));
  if (x) {
    drop(&x);
    bump(&x); // expected-error {{passing the address of 'x', which may be null, to a parameter whose pointee is nonnull}} expected-note {{add a null check}}
  }
  free(_Take(x));
}
// After the call x may be null, though it was tested before.
int null_after(void) {
  int *_Owned _Nullable __single x = malloc(sizeof(int));
  int r = 0;
  if (x) {
    drop(&x);
    r = *x; // expected-error {{dereference of nullable pointer}} expected-note {{add a null check}}
  }
  free(_Take(x));
  return r;
}
int null_after_take(void) {
  int *_Owned _Nullable __single x = malloc(sizeof(int));
  int r = 0;
  if (x) {
    drop(&x);
    free(_Take(x));
    r = *x; // expected-error {{dereference of nullable pointer}} expected-note {{add a null check}}
  }
  return r;
}

//--- lib-null.c
#include "pkt_types.h"
int lib_null(void) {
  struct pkt *_Owned _Nullable __single x = pkt_alloc();
  if (!x)
    return 0;
  pkt_free(&x);
  return x->size; // expected-error {{dereference of nullable pointer}} expected-note {{add a null check}}
}
