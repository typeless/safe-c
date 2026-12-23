// A pointer with bounds narrower than its object's keeps its address: it
// differs from the object's start, so what follows the test is still checked.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs %s 2>&1 | \
// RUN:   FileCheck %s --implicit-check-not=error:

int moved_local(void) {
  int a[8] = {0};
  int *__counted_by(4) q = a + 4;
  int *b = a;
  if (q != b)
  // CHECK: :[[@LINE+2]]:{{[0-9]+}}: error: array index 100 is past the end of the array
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '100 < 8' for 'a[100]' ('a' holds 8 elements)
    return a[100];
  return 0;
}

int moved_by_difference(void) {
  int a[8] = {0};
  int *b = a + 4;
  int *__counted_by(4) q = b;
  if (q - a != 0)
  // CHECK: :[[@LINE+2]]:{{[0-9]+}}: error: array index 100 is past the end of the array
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '100 < 8' for 'a[100]' ('a' holds 8 elements)
    return a[100];
  return 0;
}

int moved_parameter(int *__counted_by(n) a, int n) {
  if (n < 8)
    return 0;
  int *b = a + 4;
  int *__counted_by(4) q = b;
  if (q != a)
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '100 < n' for 'a[100]' ('a' holds 'n' elements)
    return a[100];
  return 0;
}

int moved_copy(int *__counted_by(n) a, int n) {
  if (n < 8)
    return 0;
  int *b = a + 4;
  int *__counted_by(4) q = b;
  int *c = q;
  if (c != a)
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '100 < n' for 'a[100]' ('a' holds 'n' elements)
    return a[100];
  return 0;
}
