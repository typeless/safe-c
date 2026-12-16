// The core prover's facts from assume sources: an 'assume bounds(p, n)' gives
// p n bytes from its offset, so a counted pointer read back from its slot is
// as wide as its count. Each key here is one the old prover proves, so a
// 'lost' line is a regression.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained

int count_constant(int *__counted_by(4) p) {
  return p[2];
}

int count_constant_last(int *__counted_by(4) p) {
  return p[3];
}

int count_constant_one_past(int *__counted_by(4) p, int i) {
  if (i >= 0 && i <= 4)
    // CHECK: [[@LINE+1]]:12: error: Safe C cannot prove 'i < 4' for 'p[i]'
    return p[i];
  return 0;
}

typedef __SIZE_TYPE__ size_t;

char count_register_bytes(char *__counted_by(n) p, size_t n, size_t i) {
  if (i < n)
    return p[i];
  return 0;
}

int count_register_elements(int *__counted_by(n) p, size_t n, size_t i) {
  if (i < n)
    return p[i];
  return 0;
}

int count_register_loop(int *__counted_by(n) p, size_t n) {
  int s = 0;
  for (size_t i = 0; i < n; i++)
    s += p[i];
  return s;
}

int count_register_int(int *__counted_by(n) p, int n, int i) {
  if (i >= 0 && i < n)
    return p[i];
  return 0;
}

int count_register_constant_index(int *__counted_by(n) p, int n) {
  if (n > 2)
    return p[2];
  return 0;
}

int count_register_one_past(int *__counted_by(n) p, size_t n, size_t i) {
  if (i <= n)
    // CHECK: [[@LINE+1]]:12: error: Safe C cannot prove 'i < n' for 'p[i]'
    return p[i];
  return 0;
}

int count_register_unbounded_index(int *__counted_by(n) p, size_t n, size_t i) {
  if (n > 0)
    // CHECK: [[@LINE+1]]:12: error: Safe C cannot prove 'i < n' for 'p[i]'
    return p[i];
  return 0;
}

int count_register_shrunk(int *__counted_by(n) p, size_t n, size_t i) {
  if (i < n) {
    n = i;
    p = p;
    // CHECK: [[@LINE+1]]:12: error: Safe C cannot prove 'i < n' for 'p[i]'
    return p[i];
  }
  return 0;
}

int count_register_wide_index(char *__counted_by(n) p, size_t n, long i) {
  if (i < 0 || (size_t)i >= n)
    return 0;
  return p[i];
}

int forge_wider_than_array(void) {
  int a[2] = {0};
  int *p;
  __unsafe { p = __unsafe_forge_bidi_indexable(int *, a, 100); }
  return p[20];
}
