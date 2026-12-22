// An initializer of a struct whose _Invariant bounds 'field[]' is checked at
// each element, and a store to an element at the value it stores.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not='compare lost' --implicit-check-not='compare gained' \
// RUN:   --implicit-check-not=error:

struct jpeg {
  int scans;
  int order[4];
} _Invariant(0 <= scans && scans <= 4 && 0 <= order[] && order[] < 4);

int all_listed(void) {
  struct jpeg s = {.scans = 1, .order = {3, 2, 1, 0}};
  return s.scans;
}

int rest_zero(void) {
  struct jpeg s = {.order[2] = 3};
  s.order[1] = 2;
  s.order[0]--;
  return s.scans;
}
// CHECK: [[@LINE-3]]:13: error: Safe C cannot prove

int last_too_large(void) {
  struct jpeg s = {.order = {0, 0, 0, 4}};
  return s.scans;
}
// CHECK: [[@LINE-3]]:19: error: Safe C cannot prove

int field_too_large(void) {
  struct jpeg s = {.scans = 5, .order = {0}};
  return s.scans;
}
// CHECK: [[@LINE-3]]:19: error: Safe C cannot prove

int stored_unchecked(int v) {
  struct jpeg s = {0};
  s.order[3] = v;
  return s.scans;
}
// CHECK: [[@LINE-3]]:14: error: Safe C cannot prove
