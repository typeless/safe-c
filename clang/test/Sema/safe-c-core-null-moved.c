// A step of a pointer that may be null moves null too: joined with null, a
// pointer at offset 4 stepped back by 4 is in bounds or null moved by -4
// elements, which is not null.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not='compare {{.*}}:' --implicit-check-not=error:

int joined_then_back(int n) {
  int a[8] = {0};
  int *_Nullable q = 0;
  if (n)
    q = a + 4;
  int *_Nullable __bidi_indexable r = (0, q) - 4;
  return r ? r[0] : 0;
}
// CHECK: [[@LINE-2]]:14: error: Safe C cannot prove

int joined(int n) {
  int a[8] = {0};
  int *_Nullable q = 0;
  if (n)
    q = a + 4;
  return q ? q[-4] : 0;
}
// CHECK: [[@LINE-2]]:14: error: Safe C cannot prove
// CHECK: compare gained subscript {{.*}}:[[@LINE-3]]:14 'q[-4]'
