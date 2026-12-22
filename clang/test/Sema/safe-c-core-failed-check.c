// What follows a check that is reported runs only where the check passed, so
// one error is given and not one for each later access.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare -mllvm -safe-c-ownership=false %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

int first_of_a_row(int row) {
  int rows[3][4] = {0};
  // CHECK: [[@LINE+1]]:10: error: Safe C cannot prove '0 <= row && row < 3'
  return rows[row][0];
}

struct pair {
  int id;
  int cells[2];
};

int member_array(struct pair *__counted_by(n) all, int n, int i) {
  // CHECK: [[@LINE+1]]:21: error: Safe C cannot prove
  return (all + i)->cells[1];
}

int past_the_row(int row) {
  int rows[3][4] = {0};
  // CHECK: [[@LINE+2]]:10: error: Safe C cannot prove '4 < 4'
  // CHECK: [[@LINE+1]]:10: error: Safe C cannot prove '0 <= row && row < 3'
  return rows[row][4];
}

int larger_on_one_arm(int c, int i) {
  int few[4] = {0}, many[8] = {0}, *p = c ? few : many;
  // CHECK: [[@LINE+1]]:3: error: Safe C cannot prove
  p[i] = 1;
  // CHECK: [[@LINE+1]]:10: error: Safe C cannot prove '0 <= i && i < 4'
  return few[i];
}
