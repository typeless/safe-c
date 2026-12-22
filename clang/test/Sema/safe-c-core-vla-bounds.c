// A variable length array holds the elements its size counted when it was
// made, and a size out of range stops the program before it.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

#include "Inputs/safe-c-static-bounds-libc-types.h"

int last(unsigned n) {
  if (n == 0 || n > 64)
    return 0;
  int a[n];
  for (unsigned i = 0; i < n; i++)
    a[i] = i;
  return a[n - 1];
}

int one_past(unsigned n) {
  if (n == 0 || n > 64)
    return 0;
  int a[n];
  a[0] = 1;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'n < n' for 'a[n]' ('a' holds 'n' elements)
  return a[n];
}

int counted_by_long(unsigned long n) {
  if (n < 9)
    return 0;
  int a[n];
  a[0] = 1;
  return a[8];
}

int rows_of_three(int n) {
  if (n > 9)
    return 0;
  int a[n][3];
  a[0][2] = 1;
  return a[n - 1][2];
}

int made_each_turn(int n) {
  int s = 0;
  if (n > 9)
    return 0;
  for (int i = 1; i < n; i++) {
    char a[i];
    a[i - 1] = 0;
    s += a[0];
  }
  return s;
}

int made_again_forgets(const int *__counted_by(4) p, int n) {
  int s = 0;
  if (n < 1 || n > 9)
    return 0;
  for (int i = 0; i < 3; i++) {
    int a[n];
    if (i == 0)
      a[0] = 1;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= a[0] && a[0] < 4' for 'p[a[0]]' ('p' holds 4 elements)
    s += p[a[0]];
  }
  return s;
}

int keeps_what_it_holds(const int *__counted_by(4) p, int n) {
  if (n < 1 || n > 9)
    return 0;
  int a[n];
  a[0] = 1;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= a[0] && a[0] < 4' for 'p[a[0]]' ('p' holds 4 elements)
  return p[a[0]];
}

int fixed_alloca(void) {
  char *q = __builtin_alloca(16);
  q[3] = 1;
  return q[3];
}

int clear_by_bytes(int n) {
  if (n < 1 || n > 8)
    return 0;
  int a[n];
  memset(a, 0, n * 4);
  return a[0];
}

int clear_either_size(int i) {
  int n = i ? 1 : 8;
  int a[n];
  memset(a, 0, n * 4);
  return a[0];
}

int clear_untested_size(int n) {
  int a[n];
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove the buffer passed to the C library function 'memset' holds as much as the size or count passed with it
  memset(a, 0, n * 4);
  return a[0];
}
