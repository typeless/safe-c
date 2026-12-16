// The core prover's facts from assume sources: an 'assume bounds(p, n)' gives
// p n bytes from its offset, so a counted pointer read back from its slot is
// as wide as its count. Each key here is one the old prover proves, so a
// 'lost' line is a regression.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained

int count_constant(int *__counted_by(4) p) {
  return p[2];
}

int count_constant_last(int *__counted_by(4) p) {
  return p[3];
}

int count_constant_one_past(int *__counted_by(4) p, int i) {
  if (i >= 0 && i <= 4)
    // CHECK: [[@LINE+1]]:12: error: Safe C cannot prove 'i < 4' for 'p[i]'
    return p[i];
  return 0;
}
