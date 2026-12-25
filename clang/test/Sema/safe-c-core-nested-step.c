// A variable that steps by 2 or more beside a counter, in a loop inside
// another: each time the outer loop enters the inner one, its head guesses the
// relation of the two anew, and the facts of that guess may be added again.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not=error:

int in(void);

void index_steps(char *__counted_by(40) q, int m) {
  for (; m > 0; --m) {
    int k = 0;
    for (int i = 0; i < 20; ++i, k += 2)
      q[k + 1] = 0;
  }
}

void pointer_steps(char *__indexable p, int m) {
  if (__ptr_upper_bound(p) - p < 40)
    return;
  while (in() < m) {
    char *__indexable q = p;
    for (unsigned i = 0; i < 20; ++i, q += 2)
      q[1] = 0;
  }
}

void steps_too_far(char *__counted_by(40) q, int m) {
  for (; m > 0; --m) {
    int k = 0;
    for (int i = 0; i < 20; ++i, k += 2)
      q[k + 2] = 0;
    // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove
  }
}
