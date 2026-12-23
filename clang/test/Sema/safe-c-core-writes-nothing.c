// A call whose _Writes names nothing keeps every place the prover knows, with
// the ownership check on or off.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -mllvm \
// RUN:   -safe-c-ownership=false -verify %s
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -mllvm \
// RUN:   -safe-c-ownership=true -verify %s
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-ownership=true \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s --check-prefix=CORE
// expected-no-diagnostics

#include "Inputs/safe-c-core-call-row-types.h"

struct one {
  int v;
};

// CORE-LABEL: core one_word_kept
// CORE: call abs({{[^)]*}}) writes args() library-fact{{$}}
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
