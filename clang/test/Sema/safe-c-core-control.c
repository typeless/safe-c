// The core language's blocks and terminators for C control flow
// (safe-c-notes/core-language.md): a goto, a switch as one
// cond_br per case, loops, a condition that is a comparison as a cond_br on
// that comparison, the value of '&&', '||' and '?:' through a slot each arm
// stores, and a no-return call that branches to a block branching to itself.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s
// expected-no-diagnostics

_Noreturn void stop(void);

// CHECK-LABEL: core jump
// CHECK: store int {{%[0-9]+}}, 0
// CHECK-NEXT: br bb[[AGAIN:[0-9]+]]
// CHECK-NEXT: bb[[AGAIN]]:
// CHECK: cond_br lt int %{{[0-9]+}}, %{{[0-9]+}}, bb[[BACK:[0-9]+]], bb{{[0-9]+}}
// CHECK: bb[[BACK]]:
// CHECK-NEXT: br bb[[AGAIN]]
int jump(int k) {
  int n = 0;
again:
  n = n + 1;
  if (n < k)
    goto again;
  return n;
}

// CHECK-LABEL: core cases
// CHECK: [[V:%[0-9]+]] = load int
// CHECK-DAG: cond_br eq int [[V]], 1, bb{{[0-9]+}}, bb{{[0-9]+}}
// CHECK-DAG: cond_br eq int [[V]], 3, bb{{[0-9]+}}, bb{{[0-9]+}}
// CHECK-DAG: cond_br ge int [[V]], 5, bb{{[0-9]+}}, bb{{[0-9]+}}
// CHECK-DAG: cond_br le int [[V]], 7, bb{{[0-9]+}}, bb{{[0-9]+}}
int cases(int k) {
  switch (k) {
  case 1:
    return 10;
  case 3:
    return 30;
  case 5 ... 7:
    return 50;
  default:
    return 0;
  }
}

// CHECK-LABEL: core loops
// CHECK: store int {{%[0-9]+}}, 0
// CHECK: store int {{%[0-9]+}}, 0
// CHECK-NEXT: br bb[[HEAD:[0-9]+]]
// CHECK-NEXT: bb[[HEAD]]:
// CHECK: cond_br lt int %{{[0-9]+}}, %{{[0-9]+}}, bb{{[0-9]+}}, bb{{[0-9]+}}
// CHECK: br bb[[HEAD]]
// CHECK-NEXT: bb[[DO:[0-9]+]]:
// CHECK: cond_br gt int %{{[0-9]+}}, 100, bb[[AGAIN:[0-9]+]], bb{{[0-9]+}}
// CHECK-NEXT: bb[[AGAIN]]:
// CHECK-NEXT: br bb[[DO]]
int loops(int n) {
  int s = 0;
  for (int i = 0; i < n; i++)
    s = s + i;
  do
    s = s - 1;
  while (s > 100);
  return s;
}

// CHECK-LABEL: core joins
// CHECK-DAG: slot [[AND:[0-9]+]] <BinaryOperator 'a && b'
// CHECK-DAG: slot [[OR:[0-9]+]] <BinaryOperator 'a || b'
// CHECK-DAG: slot [[SEL:[0-9]+]] <ConditionalOperator 'a ? b : 7'
// CHECK: [[J1:%[0-9]+]] = slot [[AND]]
// CHECK-NEXT: store int [[J1]], 0
// CHECK-NEXT: cond_br
// CHECK: [[J2:%[0-9]+]] = slot [[AND]]
// CHECK-NEXT: [[R1:%[0-9]+]] = ne int
// CHECK-NEXT: store int [[J2]], [[R1]]
// CHECK: [[J3:%[0-9]+]] = slot [[AND]]
// CHECK-NEXT: load int [[J3]]
// CHECK: [[K1:%[0-9]+]] = slot [[OR]]
// CHECK-NEXT: store int [[K1]], 1
// CHECK: [[S1:%[0-9]+]] = slot [[SEL]]
// CHECK-NEXT: store int [[S1]], {{%[0-9]+}}
// CHECK: [[S2:%[0-9]+]] = slot [[SEL]]
// CHECK-NEXT: store int [[S2]], 7
// CHECK: [[S3:%[0-9]+]] = slot [[SEL]]
// CHECK-NEXT: load int [[S3]]
int joins(int a, int b) {
  int x = a && b;
  int y = a || b;
  int z = a ? b : 7;
  return x + y + z;
}

// CHECK-LABEL: core nested_joins
// CHECK: slot [[NEST:[0-9]+]] <BinaryOperator 'a == 3 && (b == 3 || (c == 0 && !d))'
// CHECK: [[N1:%[0-9]+]] = slot [[NEST]]
// CHECK-NEXT: store int [[N1]], 0
// CHECK-NEXT: cond_br eq int
// CHECK: [[N2:%[0-9]+]] = slot [[NEST]]
// CHECK-NEXT: store int [[N2]], 1
// CHECK-NEXT: cond_br eq int
// CHECK: [[N3:%[0-9]+]] = slot [[NEST]]
// CHECK-NEXT: store int [[N3]], 0
// CHECK-NEXT: cond_br eq int
// CHECK: [[N4:%[0-9]+]] = slot [[NEST]]
// CHECK-NEXT: [[R4:%[0-9]+]] = ne int
// CHECK-NEXT: store int [[N4]], [[R4]]
// CHECK: [[N5:%[0-9]+]] = slot [[NEST]]
// CHECK-NEXT: load int [[N5]]
int nested_joins(int a, int b, int c, int d) {
  int r = a == 3 && (b == 3 || (c == 0 && !d));
  return r;
}

// CHECK-LABEL: core promoted_arm
// CHECK: slot [[PSEL:[0-9]+]] <ConditionalOperator 'c ? &y : u'
// CHECK: [[P1:%[0-9]+]] = slot [[PSEL]]
// CHECK-NEXT: store int *__bidi_indexable [[P1]], {{%[0-9]+}}
// CHECK: [[NARROWED:%[0-9]+]] = narrow
// CHECK-NEXT: [[P2:%[0-9]+]] = slot [[PSEL]]
// CHECK-NEXT: store int *__bidi_indexable [[P2]], [[NARROWED]]
int promoted_arm(int c, int y, int *__counted_by(2) u) {
  int *p = c ? &y : u;
  return *p;
}

// CHECK-LABEL: core halts
// CHECK: = call stop()
// CHECK-NEXT: br bb[[H:[0-9]+]]
// CHECK: bb[[H]]:
// CHECK-NEXT: br bb[[H]]
int halts(int k) {
  if (k < 0)
    stop();
  return k;
}
