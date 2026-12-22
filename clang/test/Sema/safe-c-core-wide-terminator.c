// A terminator above the largest signed value, and an alloc_size argument
// wider than 64 bits, are read at their own width.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

void past_tested(unsigned long long *__terminated_by(~0ull) p) {
  // CHECK: :[[@LINE+3]]:{{[0-9]+}}: error: Safe C cannot prove 'p++' does not step past the terminator
  // CHECK: compare gained term-step {{.*}}:[[@LINE+2]]:5 'p++'
  if (*p != ~0ull)
    p++;
}

void past_zero_tested(unsigned long long *__terminated_by(~0ull) p) {
  // CHECK: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove 'p++' does not step past the terminator
  if (*p != 0)
    p++;
}

void *make(__int128 a, __int128 b) __attribute__((alloc_size(1, 2)));
void *make_wide(int n) {
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  return make((__int128)1 << 100, n);
}
