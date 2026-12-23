// The core language has integers only: a floating value, and a conversion
// between an integer and a floating type, is a havoc of the result type.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s
// expected-no-diagnostics

// CHECK-LABEL: core scale
// CHECK: slot [[D:[0-9]+]] d : double
// CHECK: bb1:
// CHECK-NOT: unknown
// CHECK: [[A:%[0-9]+]] = slot [[D]]
// CHECK-NEXT: = load double [[A]]
// CHECK-NEXT: [[V:%[0-9]+]] = havoc double
// CHECK-NEXT: store double [[A]], [[V]]
// CHECK-NOT: unknown
// CHECK: ret
double scale(double d, double k) {
  d *= k;
  return d;
}

// CHECK-LABEL: core round_trip
// CHECK-NOT: unknown
// CHECK: = havoc double
// CHECK: = havoc double
// CHECK: [[I:%[0-9]+]] = havoc int
// CHECK-NEXT: assume ge int [[I]], -2147483648 type-range
// CHECK-NOT: unknown
// CHECK: ret
int round_trip(int n) {
  double h = 0.5;
  return (int)(n * h);
}
