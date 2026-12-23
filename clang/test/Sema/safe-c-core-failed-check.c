// What follows a check that is reported runs only where the check passed, so
// one error is given and not one for each later access.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -mllvm \
// RUN:   -safe-c-ownership=false %s 2>&1 | FileCheck %s --implicit-check-not=error:

int first_of_a_row(int row) {
  int rows[3][4] = {0};
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= row && row < 3'
  return rows[row][0];
}

struct pair {
  int id;
  int cells[2];
};

int member_array(struct pair *__counted_by(n) all, int n, int i) {
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '(all + i)->cells' is in bounds
  return (all + i)->cells[1];
}

int past_the_row(int row) {
  int rows[3][4] = {0};
  // CHECK: :[[@LINE+3]]:{{[0-9]+}}: error: array index 4 is past the end of the array
  // CHECK: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= row && row < 3'
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '4 < 4'
  return rows[row][4];
}

int larger_on_one_arm(int c, int i) {
  int few[4] = {0}, many[8] = {0}, *p = c ? few : many;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[i]' is in bounds
  p[i] = 1;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= i && i < 4'
  return few[i];
}
