// The core language's checks on a pointer step and a narrowing conversion: an __indexable pointer's step is checked
// for its sign, and a conversion to __single of a pointer to void or an
// incomplete type checks one byte.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s

// CHECK-LABEL: core step_up
// CHECK: ret
// CHECK: [[I:%[0-9]+]] = load int %
// CHECK: check ge int [[I]], 0 indexable-arith 'p += i'
int *__indexable step_up(int *__indexable p, int i) {
  if (i < 0)
    return p;
  p += i; // expected-error {{below its start}}
  return p;
}

// CHECK-LABEL: core step_down
// CHECK: ret
// CHECK: [[J:%[0-9]+]] = load int %
// CHECK: check le int [[J]], 0 indexable-arith 'p -= j'
int *__indexable step_down(int *__indexable p, int j) {
  if (j > 0)
    return p;
  p -= j; // expected-error {{below its start}}
  return p;
}

// CHECK-LABEL: core increment
// CHECK: check ge int 1, 0 indexable-arith '++q'
int *__indexable increment(int *__indexable q) {
  ++q; // expected-error {{below its start}}
  return q;
}

// CHECK-LABEL: core to_single_void
// CHECK: check bounds({{%[0-9]+}}, 1) to-single 'v'
void *__single to_single_void(void *__bidi_indexable v) {
  return v; // expected-error {{}} expected-note {{}}
}
