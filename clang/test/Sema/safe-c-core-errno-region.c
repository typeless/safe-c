// With ownership on, checked code holds no pointer into errno, so a call
// whose row writes errno keeps every place the prover knows.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-ownership=true \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=error: --allow-empty
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-ownership=true \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s --check-prefix=CORE

#include "Inputs/safe-c-core-call-row-types.h"

// COMPARE-NOT: compare

struct one {
  int v;
};

// CORE-LABEL: core one_word_kept
// CORE: call abs({{[^)]*}}) writes errno library-fact separate-region{{$}}
int one_word_kept(int *__counted_by(8) a, struct one *p) {
  if (p->v < 0 || p->v >= 8)
    return 0;
  (void)abs(1);
  return a[p->v];
}

char string_step_kept(const char *s) {
  if (*s == 0)
    return 0;
  (void)abs(1);
  s++;
  return *s;
}

int freed_kept(int *__counted_by(8) a, struct one *p, int *_Owned _Nullable q) {
  if (p->v < 0 || p->v >= 8) {
    free(q);
    return 0;
  }
  free(q);
  return a[p->v];
}
