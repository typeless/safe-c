// A comparison with a pointer's own lower or upper bound places the pointer in
// its object, and __builtin_assume holds after it.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

#define LO __builtin_get_pointer_lower_bound
#define UP __builtin_get_pointer_upper_bound

int only_not_below(char *__bidi_indexable p) {
  if (p < LO(p))
    return 0;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[0]' is in bounds
  return p[0];
}

int only_not_above(char *__bidi_indexable p) {
  if (p >= UP(p))
    return 0;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[0]' is in bounds
  return p[0];
}

int at_most_upper(char *__bidi_indexable p) {
  if (p < LO(p) || p > UP(p))
    return 0;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[0]' is in bounds
  return p[0];
}

int next_byte(char *__bidi_indexable p) {
  if (p < LO(p) || p >= UP(p))
    return 0;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[1]' is in bounds
  return p[1];
}

int whole_int(int *__bidi_indexable p) {
  if (p < LO(p) || p >= UP(p))
    return 0;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[0]' is in bounds
  return p[0];
}

int bounds_of_another(char *__bidi_indexable p, char *__bidi_indexable q) {
  if (p < LO(q) || p >= UP(q))
    return 0;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[0]' is in bounds
  return p[0];
}

int walk_to_upper(char *__bidi_indexable p) {
  char *__bidi_indexable e = UP(p);
  int n = 0;
  if (p < LO(p))
    return 0;
  while (p < e)
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p++' is in bounds
    n += *p++;
  return n;
}

int from_lower(char *__bidi_indexable p) {
  p = LO(p);
  if (p == UP(p))
    return 0;
  // CHECK: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove 'p[0]' is in bounds
  // CHECK: compare gained subscript {{.*}}:[[@LINE+1]]:10
  return p[0];
}

int from_lower_untested(char *__bidi_indexable p) {
  p = LO(p);
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[0]' is in bounds
  return p[0];
}

int one_past_last(void) {
  char a[4] = "abc";
  char *p = a + 1;
  char *u = UP(p);
  // CHECK: :[[@LINE+3]]:{{[0-9]+}}: error: Safe C cannot prove 'u[-1]' is in bounds
  // CHECK: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove 'u[0]' is in bounds
  // CHECK: compare gained subscript {{.*}}:[[@LINE+1]]:10
  return u[-1] + u[0];
}

int before_first(void) {
  char a[4] = "abc";
  char *p = a + 1;
  char *u = LO(p);
  // CHECK: :[[@LINE+3]]:{{[0-9]+}}: error: Safe C cannot prove 'u[3]' is in bounds
  // CHECK: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove 'u[-1]' is in bounds
  // CHECK: compare gained subscript {{.*}}:[[@LINE+1]]:10
  return u[3] + u[-1];
}

int assumed_index(int i) {
  int a[4] = {0};
  __builtin_assume(i >= 0 && i < 4);
  // CHECK: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= i && i < 4' for 'a[i]' ('a' holds 4 elements)
  // CHECK: compare gained subscript {{.*}}:[[@LINE+1]]:10
  return a[i];
}

int assumed_one_past(int i) {
  int a[4] = {0};
  __builtin_assume(i >= 0 && i <= 4);
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= i && i < 4' for 'a[i]' ('a' holds 4 elements)
  return a[i];
}
