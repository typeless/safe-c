// A program's own declaration of strlen after safec.h's: the call takes the
// write effect of safec.h's _Writes(), merged over the declarations, but not
// the length the old prover believes of a declaration the library wrote, which
// a program's '__unsafe' definition would not keep.
// RUN: not %clang_cc1 -mllvm -safe-c-redeclared=false -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -mllvm -safe-c-core-compare %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;
size_t strlen(const char *);

size_t quotes(const char *__null_terminated s) {
  const char *input = __null_terminated_to_indexable(s);
  size_t n = strlen(s), i, k = 0;
  for (i = 0; i < n; i++)
    if (input[i] == '"')
      k++;
  return k;
}
// CHECK: [[@LINE-4]]:9: error: Safe C cannot prove
