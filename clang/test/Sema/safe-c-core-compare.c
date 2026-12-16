// Step 3's comparison (safe-c-notes/core-language.md): the old prover's
// verdicts joined with the core prover's, a bounds check by its expression and
// a contract by its kind and expression, one line per key whose sides differ.
// The core prover proves nothing yet, so every key the old prover proves is
// lost, and a key neither side proves prints nothing.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s

// CHECK: compare lost subscript {{.*}}safe-c-core-compare.c:[[@LINE+5]]:10 'a[i]'
int proven_subscript(int i) {
  int a[4] = {0, 0, 0, 0};
  if (i < 0 || i >= 4)
    return 0;
  return a[i];
}

int callee(int n) _Pre(n >= 1);

// CHECK: compare lost pre {{.*}}safe-c-core-compare.c:[[@LINE+4]]:10 'callee(k)'
int proven_pre(int k) {
  if (k < 1)
    return 0;
  return callee(k);
}

// CHECK-NOT: compare
int unproven_subscript(int i) {
  int a[4] = {0, 0, 0, 0};
  return a[i]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
