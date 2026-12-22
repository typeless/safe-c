// Bounds a declaration states: a counted or complete object a thread-local
// pointer has, two ends, and what a test that does not return leaves.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

_Noreturn void die2(int c);
int *_Nullable gg(void);
int e1(int *__ended_by(e) p, int *e);
void e2(int *__ended_by(m) p, int *__ended_by(e) m, int *e);
_Thread_local struct S {
  int n;
  int *__counted_by(4) _Nullable p;
} s;
struct T;
extern _Thread_local struct T *_Nullable t;
struct T {
  int a[4];
};

int counted_field(void) { return s.p ? s.p[3] : 0; }

int completed_later(void) { return t ? t->a[3] : 0; }

void two_ends(void) {
  int a[4] = {0};
  e1(a, a + 4);
  e1(a, a + 2);
}

void three_ends(void) {
  int a[4] = {0};
  e2(a, a + 2, a + 4);
}

int assumed_not_null(void) {
  int *_Nullable p = gg();
  __builtin_assume(p != 0);
  return *p;
}

void index_tested(int *__counted_by(n) p, int n, int i, int v) {
  if (i < 0 || i >= n)
    die2(i);
  p[i] = v;
}

  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '4 < 4' for 's.p[4]' ('s.p' holds 4 elements)
int one_past(void) { return s.p ? s.p[4] : 0; }
