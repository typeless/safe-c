// Rules added for the blind attack on threads (2026-11-29,
// clang/utils/safe-c/races/blind): each case is one way a program got a race
// past the compiler.
// REQUIRES: system-darwin
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/sema.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/main.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/kept.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/lockaddr.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/lockstore.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/round2.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/lockptr.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/ownfree.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/round3.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/round4.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/round5.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/ctor.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/round6.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/round7.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/crash.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/locale.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/round8.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/argv.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/mainconst.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/mainhelper.c
// RUN: %clang -fsafe-c -c -o /dev/null -Xclang -verify %t/unavailable.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/search.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/apple.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/round11.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/bsearch.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/staticwrite.c

//--- common.h
#define THREAD_NAME workers
#define THREAD_JOB struct job
struct job { int n; };
#include "thread.h"

//--- sema.c
#include "common.h"
#include <stdatomic.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
struct mutex lock = MUTEX_INIT;
long hits _Guarded_by(lock);
static long *id(long *p) { return p; }
// A borrow a call returns comes from its first borrowed argument (g07).
long *kept(void) {
  mutex_lock(&lock);
  long *p = id(&hits); // expected-error {{hits is guarded by a lock, and this call returns a pointer that may be into it}}
  mutex_unlock(&lock);
  return p;
}
struct mutex bare; // expected-error {{'bare' is a lock, and a lock that is not initialized may lock nothing}}
_Atomic long count;
void init(void) { atomic_init(&count, 0); } // expected-error {{'atomic_init' is not an atomic operation}}
void clear(void) { memset(&count, 0, sizeof count); } // expected-error {{a pointer to an '_Atomic' object used as a plain pointer}}
int opt(void) { return optind; } // expected-error {{'optind' is a variable of the C library that any thread may change}}
char *when(const time_t *t) { return ctime(t); } // expected-error {{'ctime' writes into one buffer the whole program shares}}
int peek(struct workers *w) { return w->result; } // expected-error {{'result' is a field of 'workers', which is '_Private'}}
// expected-note@* {{above stopped the ownership check}}

//--- main.c
#include "common.h"
struct mutex lock = MUTEX_INIT;
long hits _Guarded_by(lock);
// No one calls main, so no one holds the lock for it (g02).
int main(void) _Requires(&lock) { // expected-error {{'main' is called by no function of the program, so no lock is held when it starts}}
  hits++;
  return 0;
}

//--- kept.c
#include "common.h"
struct mutex lock = MUTEX_INIT;
long hits _Guarded_by(lock);
// The caller may have passed '&hits' (g03).
void bump(long *p) _Requires(&lock) {
  mutex_unlock(&lock); // expected-error {{'bump' requires 'lock', so it keeps it for the whole call}}
  (*p)++;
  mutex_lock(&lock);
}

//--- lockaddr.c
#include "common.h"
#include <string.h>
struct mutex lock = MUTEX_INIT;
// Rewriting a lock while another thread holds it (g51).
void wipe(void) { memset(&lock, 0, sizeof lock); } // expected-error {{'struct mutex' holds an '_Atomic' or a lock, and copying, assigning or clearing it whole}}
// expected-note@* {{above stopped the ownership check}}

//--- lockstore.c
#include "common.h"
struct mutex lock = MUTEX_INIT;
struct mutex fresh = MUTEX_INIT;
void reset(void) { lock = fresh; } // expected-error 2 {{'struct mutex' holds an '_Atomic' or a lock}}
// expected-note@* {{above stopped the ownership check}}

//--- lockptr.c
#include "common.h"
struct mutex lock = MUTEX_INIT;
// A lock's address kept, where nothing says what is done with it.
void f(void) {
  struct mutex *q = &lock; // expected-error {{'lock' is a lock: its address goes only to a function that takes or gives back a lock}}
  mutex_lock(q);
  mutex_unlock(q);
}

//--- round2.c
// Round 2 of the blind attack.
#include "common.h"
#include <stdatomic.h>
#include <string.h>
struct mutex lock = MUTEX_INIT;
long hits _Guarded_by(lock);
struct counters { _Atomic long a; _Atomic long b; };
struct counters g;
// A struct of atomics copied, assigned or cleared whole (r29, r30, r33).
long copy(void) { struct counters c = g; return atomic_load(&c.a); } // expected-error {{holds an '_Atomic' or a lock, and copying, assigning or clearing it whole}}
void assign(void) { struct counters z = {0}; g = z; } // expected-error 2 {{holds an '_Atomic' or a lock}}
void clear(void) { memset(&g, 0, sizeof g); } // expected-error {{holds an '_Atomic' or a lock}}
// A held lock overwritten through a '_Requires' parameter (r62).
void reset(struct mutex *m) _Requires(m) { struct mutex z = MUTEX_INIT; *m = z; } // expected-error 2 {{holds an '_Atomic' or a lock}}
// A '_Releases' callee given a borrow of what it unlocks (r13).
static void bump(long *p) _Releases(&lock) { mutex_unlock(&lock); (*p)++; }
void caller(void) {
  mutex_lock(&lock);
  bump(&hits); // expected-error {{hits is guarded by a lock that 'bump' gives back}}
}
// expected-note@* {{above stopped the ownership check}}

//--- round3.c
// Round 3 of the blind attack.
#include "common.h"
#include <stdatomic.h>
struct mutex lock = MUTEX_INIT;
long hits _Guarded_by(lock);
struct counter { _Atomic long a; };
struct pair { long k; struct counter s; };
struct counter g;
// A whole struct of atomics copied as one element of a braced list (t25).
long listed(void) { struct pair c = { 1, g }; return atomic_load(&c.s.a); } // expected-error {{holds an '_Atomic' or a lock, and copying, assigning or clearing it whole}}
static void bump(long *p) _Releases(&lock) { mutex_unlock(&lock); (*p)++; }
// A cast to the same type does not hide guarded data (t53).
void cast(void) {
  mutex_lock(&lock);
  bump((long *)&hits); // expected-error {{hits is guarded by a lock that 'bump' gives back}}
}
// expected-note@* {{above stopped the ownership check}}

//--- round4.c
// Round 4 of the blind attack.
#include "common.h"
#include <stdatomic.h>
#include <string.h>
struct mutex odd = {{1}}; // expected-error {{'odd' is a lock, and a lock that is not initialized may lock nothing}}
struct mutex pair[2] = {MUTEX_INIT, MUTEX_INIT};
_Atomic long counts[4];
// An array of atomics as 'void *' (u48).
void clear(void) { memset(&counts, 0, sizeof counts); } // expected-error {{a pointer to an '_Atomic' object used as a plain pointer}}
struct counter { _Atomic long a; };
struct pair2 { long t; struct counter s; };
struct counter g;
// Brace elision and a designator path (u61, u62).
long elided(void) { struct pair2 c[1] = { 1, g }; return atomic_load(&c[0].s.a); } // expected-error {{holds an '_Atomic' or a lock}}
long designated(void) { struct pair2 c = { .s = g }; return atomic_load(&c.s.a); } // expected-error {{holds an '_Atomic' or a lock}}
// expected-note@* {{above stopped the ownership check}}

//--- round5.c
// Round 5 of the blind attack.
#include "common.h"
#include <stdio.h>
#include <search.h>
#include <mach/mach.h>
// A FILE's fields through a system macro, with no lock (v18).
void clear(void) { clearerr_unlocked(stdout); } // expected-error {{the fields of}}
// Read only: a C library global that is set once (v78).
mach_port_t self(void) { return mach_task_self_; }
void keep(mach_port_t p) { mach_task_self_ = p; } // expected-error {{'mach_task_self_' is a variable of the C library that any thread may change}}
int table(void) { return hcreate(8); } // expected-error {{'hcreate' makes the one hash table the whole program shares}}
// expected-note@* {{above stopped the ownership check}}

//--- ctor.c
#include "common.h"
struct mutex lock = MUTEX_INIT;
long hits _Guarded_by(lock);
// No function of the program calls a constructor, as for main (v84). A
// constructor in checked code is now rejected before that rule runs: it could
// run before the startup checks (safe-c-xtu-opaque.c).
[[gnu::constructor]] static void init(void) _Requires(&lock) { hits = 1; } // expected-error {{a 'constructor' function runs before or after 'main'}}
// expected-note@* {{above stopped the ownership check}}

//--- round6.c
// Round 6 of the blind attack: a count on the parameter or the result wraps
// the argument, which the call rules look through.
#include "common.h"
#include <stdlib.h>
struct mutex lock = MUTEX_INIT;
long table[8] _Guarded_by(lock);
static long *__counted_by(4) first4(long *__counted_by(4) p) { return p; }
long span(void) {
  mutex_lock(&lock);
  long *__counted_by(4) q = first4(table); // expected-error {{table is guarded by a lock, and this call returns a pointer that may be into it}}
  mutex_unlock(&lock);
  return q[0];
}
static void flush(const long *__counted_by(n) s, size_t n) _Releases(&lock) { mutex_unlock(&lock); (void)s[0]; }
void logger(void) {
  mutex_lock(&lock);
  flush(table, 8); // expected-error {{table is guarded by a lock that 'flush' gives back}}
}
int roll(void) { return rand(); } // expected-error {{'rand' uses one generator the whole program shares}}
// expected-note@* {{above stopped the ownership check}}

//--- round7.c
// Round 7 of the blind attack.
#include "common.h"
struct job3 { long *_Static _Nullable p; };
static _Thread_local long tl[4];
static long *id(long *p) { return p; }
// A thread's own storage through a call is not '_Static' (x122, x133, x139).
void field(struct job3 *j) { j->p = id(&tl[0]); } // expected-error {{a '_Static' field holds only literals and the addresses of globals}}
void local(struct job3 *j) { long *_Static q = id(&tl[1]); j->p = q; } // expected-error {{a '_Static' field holds only literals}}
static long *_Static mine(void) { return id(&tl[0]); } // expected-error {{a '_Static' result is a literal or the address of a global}}

//--- locale.c
#include <locale.h>
// Setting the locale while threads run; reading it is fine (x97).
void set(void) { setlocale(LC_NUMERIC, "C"); } // expected-error {{'setlocale' changes the locale every thread is using}}
const char *_Nullable __null_terminated get(void) { return setlocale(LC_NUMERIC, 0); }
// expected-note@* {{above stopped the ownership check}}

//--- crash.c
// A '?:' on a counted owner field initializing a counted local crashed the
// nullability analysis (round 7, x114).
#include <stdlib.h>
struct job2 { size_t n; char *_Owned _Nullable __counted_by(n) buf; };
void f(struct job2 *j) { char *__counted_by(64) b = j->buf ? j->buf : 0; b[0] = 1; } // expected-error {{dereference of nullable pointer}} expected-note {{}}
// expected-note@* {{above stopped the ownership check}}

//--- round8.c
// Round 8 of the blind attack.
#include "common.h"
struct job3 { long *_Static _Nullable p; };
struct _View span { long *__counted_by(n) p; int n; };
static struct span all(long *__counted_by(k) b, int k) { struct span s = { b, k }; return s; }
static _Thread_local long tl[4];
// A thread's own storage through a returned '_View' is not '_Static' (y20).
void viewed(struct job3 *j) { j->p = all(tl, 4).p; } // expected-error {{a '_Static' field holds only literals}}

//--- argv.c
// main's argument strings are read only: a thread may be handed them (y88).
#include <errno.h>
int main(int argc, char **argv) {
  errno = 0;
  if (argc > 1)
    argv[1][0] = 'x'; // expected-error {{read-only variable is not assignable}}
  return 0;
}

// The file has ordinary errors: the flow checks skip the bodies that hold them and say so.
// expected-note@* {{1 function body with errors was not checked for nullable pointers, locks or lifetimes}}
// expected-note@* {{above stopped the ownership check}}
//--- mainconst.c
// main's argument strings are read only in every spelling (round 9: z14 wrote
// them through a helper, z16 with memcpy).
int main(int argc, char *__null_terminated _Static const *__counted_by(argc) argv) { // expected-error {{the strings in 'argv' are read only}}
  return argc;
}
// expected-note@* {{above stopped the ownership check}}

//--- mainhelper.c
static void lower(char *s) { s[0] = 'a'; } // expected-note {{passing argument to parameter 's' here}}
int main(int argc, char **argv) {
  if (argc > 1)
    lower(argv[1]); // expected-error {{passing 'const char *}}
  return 0;
}
// expected-note@* {{above stopped the ownership check}}

//--- unavailable.c
// An unavailable library call gets the header's one error and is built as
// usual: a failed call crashed code generation (round 9, z33).
#include <string.h>
void f(char *__counted_by(n) d, size_t n) { strcpy(d, "a"); } // expected-error {{'strcpy' is unavailable}}
// expected-note@*:* {{has been explicitly marked unavailable here}}

// The file has ordinary errors: the flow checks skip the bodies that hold them and say so.
// expected-note@* {{1 function body with errors was not checked for nullable pointers, locks or lifetimes}}
// expected-note@* {{above stopped the ownership check}}
//--- search.c
// What a library search returns points into what it searched: const when that
// is const, however the result is passed on (round 10: q11, q43).
#include <stdlib.h>
#include <string.h>
static void lower(char *s) { s[0] = 'a'; } // expected-note 2 {{passing argument to parameter 's' here}}
void path(const char *p) { lower(strrchr(p, '/')); } // expected-error {{passing 'const char}}
void env(void) { lower(getenv("PATH")); } // expected-error {{passing 'const char}}
// expected-note@* {{above stopped the ownership check}}

//--- apple.c
// Every later parameter of main, Apple's fourth too (round 10, q52).
int main(int argc, const char **argv, const char **envp, char *__null_terminated _Static const *apple) { // expected-error {{the strings in 'apple' are read only}}
  return argc;
}
// expected-note@* {{above stopped the ownership check}}

//--- round11.c
// Round 11 of the blind attack.
#include "common.h"
#include <errno.h>
#include <string.h>
struct job4 { int *_Static _Nullable ip; char *_Static _Nullable cp; };
// errno is each thread's own (r19).
void err(struct job4 *j) { j->ip = &errno; } // expected-error {{gives the address of a '_Thread_variable', used only by name}}
// expected-note@* {{above stopped the ownership check}}

//--- bsearch.c
#include <stdlib.h>
static int cmp(const void *a, const void *b) { (void)a; (void)b; return 0; }
static void put(void *_Nullable p) { (void)p; } // expected-note {{passing argument to parameter 'p' here}}
// What bsearch finds is in what it searched: const when that is (r08).
void find(const char *__counted_by(4) t) {
  char key = 'b';
  put(bsearch(&key, t, 4, 1, cmp)); // expected-error {{passing 'const void *}}
}
// expected-note@* {{above stopped the ownership check}}

//--- staticwrite.c
// Static data written through a pointer, which any thread may hold (round 8);
// by its name, its own rules apply.
__unsafe static char buf[8];
void by_name(int i) { buf[i & 7] = 1; }
void through(int i) {
  char *p = buf;
  p[i & 7] = 1; // expected-error {{this writes static data through a pointer, which any thread may hold}}
}

//--- ownfree.c
// Only the C library's 'free' may take an atomic object's address as 'void *', not a program's own function of that name.
static void free(void *p) { (void)p; }
void drop(_Atomic long *p) { free(p); } // expected-error {{a pointer to an '_Atomic' object used as a plain pointer}}
// expected-note@* {{above stopped the ownership check}}
