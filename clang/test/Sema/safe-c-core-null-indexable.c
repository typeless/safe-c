// A conversion of a pointer with bounds to '__indexable' accepts null, whose
// bounds are null too: the check is that the pointer is null or not below its
// start.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not='compare lost' --implicit-check-not='compare gained' \
// RUN:   --implicit-check-not=error:

int *_Nullable __counted_by_or_null(n) counted_result(int n);

int converted_result(int n) {
  int *_Nullable __indexable q = counted_result(n);
  return q && n > 0 ? q[0] : 0;
}

int counted(int *_Nullable __counted_by_or_null(n) p, int n) {
  int *_Nullable __indexable q = p;
  return q && n > 0 ? q[0] : 0;
}

int below(int *__bidi_indexable p) {
  int *__indexable q = p;
  return q == p;
}
// CHECK: [[@LINE-3]]:24: error: Safe C cannot prove 'p' does not move an '__indexable' pointer below its start
