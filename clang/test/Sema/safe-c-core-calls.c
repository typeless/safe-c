// The core language's calls and contracts (safe-c-notes/core-language.md): a
// direct call checks the callee's _Pre before it and assumes its _Post after
// it; an indirect call is a call of a function with no body and the pointer
// type's contract, the loaded pointer its first argument; a body assumes its
// own _Pre and the counts of its parameters at entry, and checks its _Post
// before each return.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s
// expected-no-diagnostics

int callee(int n) _Pre(n >= 1) _Post(return < n);

// CHECK-LABEL: core direct
// CHECK: = global callee
// CHECK: [[A:%[0-9]+]] = load int
// CHECK-NEXT: assume ge int [[A]], {{-?[0-9]+}} type-range
// CHECK-NEXT: assume le int [[A]], {{[0-9]+}} type-range
// CHECK-NEXT: check ge int [[A]], 1 pre 'callee(k)'
// CHECK-NEXT: [[R:%[0-9]+]] = call callee([[A]])
// CHECK-NEXT: assume ge int [[R]], -2147483648 type-range
// CHECK-NEXT: assume le int [[R]], 2147483647 type-range
// CHECK-NEXT: [[N:%[0-9]+]] = add long long [[A]], 0
// CHECK-NEXT: assume lt long long [[R]], [[N]] post-after-call
int direct(int k) {
  if (k < 1)
    return 0;
  return callee(k);
}

typedef int (*op_t)(int n) _Pre(n >= 2) _Post(return >= 0);

// CHECK-LABEL: core indirect
// CHECK: [[F:%[0-9]+]] = load int (*__single)(int)
// CHECK-NEXT: = slot
// CHECK-NEXT: [[A:%[0-9]+]] = load int
// CHECK: check ge int [[A]], 2 pre 'f(k)'
// CHECK-NEXT: [[R:%[0-9]+]] = call indirect<{{.*}}>([[F]], [[A]])
// CHECK-NEXT: assume ge int [[R]], -2147483648 type-range
// CHECK-NEXT: assume le int [[R]], 2147483647 type-range
// CHECK: assume ge long long [[R]], 0 post-after-call
int indirect(op_t f, int k) {
  if (k < 2)
    return 0;
  return f(k);
}

// CHECK-LABEL: core own
// CHECK: bb0:
// CHECK: assume ge int %1, 1 pre-at-entry
// CHECK: assume bounds(%0, {{%[0-9]+}}) count
// CHECK: check ge long long {{%[0-9]+}}, 0 post 'v'
// CHECK-NEXT: ret
int own(const int *__counted_by(n) s, int n) _Pre(n >= 1) _Post(return >= 0) {
  int v = s[0];
  if (v < 0)
    return 0;
  return v;
}
