// An array in the struct a call returns is the call's own storage: its
// elements have the array's bounds.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not='compare lost' --implicit-check-not='compare gained' \
// RUN:   --implicit-check-not=error:

struct row {
  int cells[4];
  int rows[2][3];
};
struct row made(void);
struct sized {
  int count;
  int *__counted_by(count) all;
};
struct sized next(void);

int constant_cell(void) { return made().cells[2]; }

int checked_cell(int i) {
  if (i < 0 || i > 3)
    return 0;
  return (made()).cells[i] + made().rows[1][2];
}

int past_the_cells(void) { return made().cells[4]; }
// CHECK: [[@LINE-1]]:35: error: Safe C cannot prove

int unchecked_cell(int i) { return made().cells[i]; }
// CHECK: [[@LINE-1]]:36: error: Safe C cannot prove

int two_calls(int i) {
  if (i < 0 || i >= next().count)
    return 0;
  return next().all[i];
  // CHECK: [[@LINE-1]]:10: error: Safe C cannot prove
}
