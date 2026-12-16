// C6 (safe-c-notes/core-language.md): a read that C leaves unsequenced with a
// store to the same place gives no fact, so the core reads it as a havoc of
// its type; the place is a local, a path of fields from one, or '*p' of a
// local p, as the old prover finds them (static-bounds.md:91-95).
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -Wno-unsequenced -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s

// CHECK-LABEL: core read_then_store
// CHECK: bb4:
// CHECK: [[I:%[0-9]+]] = havoc int
// CHECK: add __ptrdiff_t [[I]], 0
// CHECK: check bounds({{%[0-9]+}}, 4) subscript 'a[i]'
int read_then_store(int i) {
  int a[4] = {0, 0, 0, 0};
  if (i < 0 || i >= 4)
    return 0;
  return a[i] + (i = 9); // expected-error {{Safe C cannot prove}} expected-note {{}}
}

// CHECK-LABEL: core sequenced
// CHECK: bb4:
// CHECK-NOT: havoc
// CHECK: check bounds({{%[0-9]+}}, 4) subscript 'a[i]'
int sequenced(int i) {
  int a[4] = {0, 0, 0, 0};
  if (i < 0 || i >= 4)
    return 0;
  return ((void)a[i], i = 9);
}

struct box {
  int n;
};

// CHECK-LABEL: core path_read
// CHECK: bb4:
// CHECK: [[N:%[0-9]+]] = havoc int
// CHECK: add __ptrdiff_t [[N]], 0
// CHECK: check bounds({{%[0-9]+}}, 4) subscript 'a[b.n]'
int path_read(struct box b) {
  int a[4] = {0, 0, 0, 0};
  if (b.n < 0 || b.n >= 4)
    return 0;
  return a[b.n] + (b.n = 9); // expected-error {{Safe C cannot prove}} expected-note {{}}
}

// CHECK-LABEL: core postfix_value
// CHECK: bb4:
// CHECK: [[A:%[0-9]+]] = slot 0
// CHECK-NEXT: load int [[A]]
// CHECK: [[OLD:%[0-9]+]] = havoc int
// CHECK: [[NEW:%[0-9]+]] = add int [[OLD]], 1
// CHECK-NEXT: store int [[A]], [[NEW]]
// CHECK: ret
int postfix_value(int i) {
  int a[4] = {0, 0, 0, 0};
  if (i < 0 || i >= 3)
    return 0;
  return i++ + (i = 1);
}

// CHECK-LABEL: core compound_old_value
// CHECK: bb4:
// CHECK: store int {{%[0-9]+}}, 1
// CHECK: [[A:%[0-9]+]] = slot 0
// CHECK-NEXT: load int [[A]]
// CHECK: [[OLD:%[0-9]+]] = havoc int
// CHECK: [[NEW:%[0-9]+]] = add int [[OLD]], 1
// CHECK-NEXT: store int [[A]], [[NEW]]
// CHECK: check bounds({{%[0-9]+}}, 4) subscript 'a[i]'
int compound_old_value(int i) {
  int a[4] = {0, 0, 0, 0};
  if (i < 0 || i >= 4)
    return 0;
  int x = (i = 1) + i++;
  return a[i] + x;
}

// CHECK-LABEL: core compound_assign_old_value
// CHECK: bb4:
// CHECK: [[A:%[0-9]+]] = slot 0
// CHECK-NEXT: load int [[A]]
// CHECK: [[OLD:%[0-9]+]] = havoc int
// CHECK: [[NEW:%[0-9]+]] = add int [[OLD]], 1
// CHECK-NEXT: store int [[A]], [[NEW]]
// CHECK: check bounds({{%[0-9]+}}, 4) subscript 'a[i]'
int compound_assign_old_value(int i) {
  int a[4] = {0, 0, 0, 0};
  if (i < 0 || i >= 3)
    return 0;
  int x = (i += 1) + (i = 0);
  return a[i] + x;
}
