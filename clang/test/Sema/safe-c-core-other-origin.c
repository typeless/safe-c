// An end computed from one object is no end of another, though one variable
// holds a pointer into each in turn.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

typedef unsigned char B8;
typedef __SIZE_TYPE__ size_t;

unsigned either_end(const B8 *__counted_by(n) a, const B8 *__counted_by(n) b,
                    int n, int c) {
  const B8 *e = c ? a + n : b + n;
  const B8 *p = a;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  return p < e ? *p : 0;
}

unsigned base_changed(const B8 *__counted_by(16) a,
                      const B8 *__counted_by(16) z, size_t k) {
  if (k > 16)
    return 0;
  const B8 *b = a;
  const B8 *p = b + k;
  for (int i = 0; i < 2; i++) {
    const B8 *e = b + 16;
    if (p < e)
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
      return *p;
    b = z;
  }
  return 0;
}
