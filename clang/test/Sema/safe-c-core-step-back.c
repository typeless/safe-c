// A pointer stepped back by an integer keeps its bounds, and its offset
// drops by the step.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not=compare --implicit-check-not=error:

int assigned(void) {
  int a[4] = {0};
  int *p = a + 4;
  p = p - 1;
  return *p;
}

int decremented(void) {
  int a[4] = {0};
  int *p = a + 4;
  p--;
  --p;
  p -= 2;
  return *p;
}

int read_before(void) {
  int a[4] = {0};
  int *p = a + 4;
  return *(p - 4);
}

int ranged(unsigned k) {
  int a[4] = {0};
  int *p = a + 4;
  return *(p - (k % 4 + 1));
}

int from_the_count(const int *__counted_by(n) a, int n) {
  if (n < 1)
    return 0;
  const int *p = a + n;
  return *(p - 1);
}

struct pair {
  int x, y;
};

int struct_step(void) {
  struct pair a[2] = {0};
  struct pair *p = a + 2;
  p--;
  return p->y;
}

int before_the_start(void) {
  int a[4] = {0};
  int *p = a + 1;
  p -= 2;
  return *p;
}
// CHECK: [[@LINE-2]]:10: error: Safe C cannot prove '*p' is in bounds

int still_past(void) {
  int a[4] = {0};
  int *p = a + 5;
  return *(p - 1);
}
// CHECK: [[@LINE-2]]:10: error: Safe C cannot prove '*(p - 1)' is in bounds

int ranged_too_far(unsigned k) {
  int a[4] = {0};
  int *p = a + 4;
  return *(p - (k % 5 + 1));
}
// CHECK: [[@LINE-2]]:10: error: Safe C cannot prove '*(p - (k % 5 + 1))' is in bounds

int maybe_empty(const int *__counted_by(n) a, int n) {
  const int *p = a + n;
  return *(p - 1);
}
// CHECK: [[@LINE-2]]:10: error: Safe C cannot prove '*(p - 1)' is in bounds
