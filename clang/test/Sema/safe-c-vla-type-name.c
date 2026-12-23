// Blind thread round 13: a run-time array length written in a cast or a
// compound literal's type is evaluated, and no checker looked inside it.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

struct _Capability("mutex") mutex { int state; };
struct mutex lock;
int hits _Guarded_by(lock);
struct S { int a[4]; };

void f(int k) {
  (void)(char (*)[hits++ % 2 + 1])0; // expected-error {{a run-time array length in a cast or compound literal's type is not checked}} expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}}
  (void)(char (*)[4])0; // ok: constant length
  unsigned long o = __builtin_offsetof(struct S, a[k]); // expected-error {{'offsetof' with an index known only at run time is not supported}}
  unsigned long c = __builtin_offsetof(struct S, a[2]); // ok
  (void)o; (void)c;
}
