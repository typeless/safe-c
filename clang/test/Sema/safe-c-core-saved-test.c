// A test saved in a flag, and one arm of a && at the end of a loop, give
// what they tested where they held.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

int flag_equal(const unsigned char *__counted_by(n) p, unsigned long n,
               int mode) {
  if (n < 1)
    return 0;
  int ext = (mode == 2);
  if (ext && n < 8)
    return 0;
  if (ext)
    return p[7];
  return 0;
}

int flag_greater(const unsigned char *__counted_by(n) p, unsigned long n,
                 int mode) {
  if (n < 1)
    return 0;
  int ext = (mode > 2);
  if (ext && n < 8)
    return 0;
  if (ext)
    return p[7];
  return 0;
}

int flag_parameter(const unsigned char *__counted_by(n) p, unsigned long n,
                   int ext) {
  if (n < 1)
    return 0;
  if (ext && n < 8)
    return 0;
  if (ext)
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '7 < n' for 'p[7]' ('p' holds 'n' elements)
    return p[7];
  return 0;
}

void fills(void) {
  int a[10] = {0};
  int j = 0;
  do {
    a[j] = 1;
    j++;
  } while (j < 10);
}

void fills_while_more(int m) {
  int a[10] = {0};
  int j = 0;
  do {
    a[j] = 1;
    j++;
  } while (m && j < 10);
}

void saved_and(int m, int j) {
  int a[10] = {0};
  if (j < 0)
    return;
  int c = m && j < 10;
  if (c)
    a[j] = 1;
}

void breaks_out(int m) {
  int a[10] = {0};
  int j = 0;
  do {
    a[j] = 1;
    j++;
    if (!m)
      break;
  } while (j < 10);
}
