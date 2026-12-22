// A null pointer with a count of 0 passes for a counted parameter, so a
// function that tests it does run the other branch.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

struct v {
  int n;
  int *__counted_by(n) p;
};

int indexed_if_null(int *__counted_by(n) p, int n, int i) {
  int a[4] = {0};
  if (!p)
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= i && i < 4' for 'a[i]' ('a' holds 4 elements)
    return a[i];
  return 0;
}

int passes_null(int i) {
  struct v v = {0};
  return indexed_if_null(v.p, v.n, i);
}

int null_field(int i) {
  struct v v = {0};
  int a[4] = {0};
  if (!v.p)
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= i && i < 4' for 'a[i]' ('a' holds 4 elements)
    return a[i];
  return 0;
}

int null_field_of(struct v *v, int i) {
  int a[4] = {0};
  if (!v->p)
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= i && i < 4' for 'a[i]' ('a' holds 4 elements)
    return a[i];
  return 0;
}
