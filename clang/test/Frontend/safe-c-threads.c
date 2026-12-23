// Threads (safe-c-std/thread.h): a job moves into the thread ('_Owned'), owns
// everything it points to ('_Send'), and shared data is reached only with its
// lock (_Guarded_by, Clang's thread-safety analysis). One file per checker:
// the ownership checks run only on a file Sema accepted.
// REQUIRES: system-darwin
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/send.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/moved.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/join.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/lock.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/globals.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/statics.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/tls.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/errno.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/guard.c
// RUN: %clang -fsafe-c -iquote %S/../../../safe-c-std -fsyntax-only -Xclang -verify %t/literal.c

//--- job.h
#include <stdlib.h>
struct job { int *_Owned _Nullable p; };
#define THREAD_NAME workers
#define THREAD_JOB struct job
#include "thread.h"
static int work(struct job *_Owned j) {
  free(_Take(j->p));
  free(j);
  return 0;
}

//--- send.c
struct _View leaky { int *_Nullable borrowed; };   // a borrow: not sendable
void send_borrow(struct leaky *_Owned __attribute__((annotate("safec_send"))) j); // expected-error {{field 'borrowed' is a borrow, which this thread could free while the other uses it}}
void send_plain(struct leaky *__attribute__((annotate("safec_send"))) j);         // expected-error {{a '_Send' parameter is an '_Owned' pointer}}
struct back { int n; struct back *_Unchecked _Nullable up; };
void send_back(struct back *_Owned __attribute__((annotate("safec_send"))) j); // expected-error {{field 'up' is a borrow}}
struct ok { int *_Owned _Nullable p; const char *_Static name; int n; };
void send_ok(struct ok *_Owned __attribute__((annotate("safec_send"))) j);

//--- moved.c
#include "job.h"
int used_after_send(void) {
  struct job *_Owned _Nullable j = calloc(1, sizeof *j);
  if (!j) return 1;
  struct workers w;
  workers_spawn(&w, work, j); // expected-note {{}}
  int r = j->p ? 1 : 0;       // expected-error {{'j' is used after it was passed to 'workers_spawn'}}
  return r + workers_join(&w);
}

//--- join.c
#include "job.h"
int not_joined(void) {
  struct job *_Owned _Nullable j = calloc(1, sizeof *j);
  if (!j) return 1;
  struct workers w;
  workers_spawn(&w, work, j);
  return 0; // expected-error {{may still own memory}}
}
int joined(void) {
  struct job *_Owned _Nullable j = calloc(1, sizeof *j);
  if (!j) return 1;
  struct workers w;
  workers_spawn(&w, work, j);
  return workers_join(&w);
}

//--- lock.c
#include "job.h"
struct mutex lock = MUTEX_INIT;
int hits _Guarded_by(lock);
int unlocked(void) {
  return hits; // expected-error {{reading variable 'hits' requires holding mutex 'lock'}}
}
int locked(void) {
  mutex_lock(&lock);
  int h = hits++;
  mutex_unlock(&lock);
  return h;
}
// expected-note@* {{above stopped the ownership check}}

//--- globals.c
// A global any thread can change, as Rust's 'static mut': one per thread,
// atomic, under a lock, const, or '__unsafe' (set before other threads start).
#include "job.h"
int counter;                                    // expected-error {{'counter' can be changed by any thread}}
static int hidden = 3;                          // expected-error {{'hidden' can be changed by any thread}}
static const char *names[] = {"a"};             // expected-error {{'names' can be changed by any thread}} expected-error {{put 'const' after the '*'}}
_Thread_local int per_thread;
_Atomic int hits;
const int limit = 10;
static const char *const fixed[] = {"a", "b"};
struct mutex glock = MUTEX_INIT;
int guarded _Guarded_by(glock);
extern int elsewhere; // expected-error {{'elsewhere' can be changed by any thread}}
extern _Atomic int elsewhere_ok;                 // a declaration says what its definition is
__unsafe static int set_before_threads;
int f(void) { return per_thread + limit + (int)sizeof fixed + set_before_threads; }
// A block-scope extern names a global too.
int g(void) {
  extern int local_extern; // expected-error {{'local_extern' can be changed by any thread}}
  extern _Atomic int local_extern_ok;
  extern const int local_extern_const;
  return local_extern + local_extern_ok + local_extern_const;
}

//--- statics.c
// The same for a static local; inside '__unsafe' it may be anything.
int calls(void) {
  static int n;                                 // expected-error {{'n' can be changed by any thread}}
  return ++n;
}
__unsafe int calls_unsafe(void) {
  static int n;
  return ++n;
}
// expected-note@* {{above stopped the ownership check}}

//--- tls.c
// A '_Thread_local' address ends with its thread: not '_Static', not kept.
#include "job.h"
_Thread_local int tls;
struct sjob { int *_Static p; };
void keep(struct sjob *j) {
  j->p = &tls; // expected-error {{a '_Static' field holds only literals and the addresses of globals}}
}
int use(void) { tls++; return tls; }
void kept_local(void) {
  int *p = &tls; // expected-error {{the address of a '_Thread_local' variable is not kept}}
  *p = 1;
}

//--- errno.c
// expected-note@* {{above stopped the ownership check}}
#include <errno.h>
#include <string.h>
int use(int *p);
int passed(void) {
  return use(&errno); // expected-error {{gives the address of a '_Thread_variable', used only by name}}
}
int searched(void) {
  return memchr(&errno, 0, sizeof errno) != 0; // expected-error {{gives the address of a '_Thread_variable', used only by name}}
}
int named(void) {
  errno = 0;
  return errno;
}

//--- guard.c
// The lock is one global lock every thread shares.
#include "job.h"
_Thread_local struct mutex mine = MUTEX_INIT;
int a _Guarded_by(mine);            // expected-error {{'a' is guarded by a lock each thread has its own copy of}}
struct _Capability("mutex") fake { long v; };
struct fake f;
void poke(void) { f.v++; }          // expected-error {{a lock's fields are used only by its lock and unlock functions}}
// expected-note@* {{above stopped the ownership check}}

//--- literal.c
// A compound literal outside a function is an unnamed global.
struct tab { long *_Static p; };
static const struct tab T = { (long[1]){0} }; // expected-error {{a compound literal outside a function is a global any thread can change}}
struct ctab { const long *_Static p; };
static const struct ctab U = { (const long[1]){0} };
