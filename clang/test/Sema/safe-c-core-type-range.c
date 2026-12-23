// The core language's type-range facts (safe-c-notes/core-language.md): each
// integer the analysis reads from memory, takes as a parameter or does not
// know lies in its type's range, assumed with the source type-range.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s
// expected-no-diagnostics

// CHECK-LABEL: core ranges
// CHECK: bb0:
// CHECK: store unsigned char {{%[0-9]+}}, %0
// CHECK: assume ge unsigned char %0, 0 type-range
// CHECK-NEXT: assume le unsigned char %0, 255 type-range
// CHECK: [[V:%[0-9]+]] = load short %
// CHECK-NEXT: assume ge short [[V]], -32768 type-range
// CHECK-NEXT: assume le short [[V]], 32767 type-range
// CHECK: [[H:%[0-9]+]] = havoc _Bool
// CHECK-NEXT: assume ge _Bool [[H]], 0 type-range
// CHECK-NEXT: assume le _Bool [[H]], 1 type-range
int ranges(unsigned char u, short *s, volatile _Bool *b) {
  return u + *s + *b;
}

signed char next_byte(void);

// CHECK-LABEL: core call_results
// CHECK: [[D:%[0-9]+]] = call next_byte()
// CHECK-NEXT: assume ge signed char [[D]], -128 type-range
// CHECK-NEXT: assume le signed char [[D]], 127 type-range
// CHECK: [[I:%[0-9]+]] = call indirect
// CHECK-NEXT: assume ge unsigned short [[I]], 0 type-range
// CHECK-NEXT: assume le unsigned short [[I]], 65535 type-range
int call_results(unsigned short (*get)(void)) { return next_byte() + get(); }
