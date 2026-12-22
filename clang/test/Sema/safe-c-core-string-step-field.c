// A step over a string a struct points to, or one arm of a branch takes, needs
// a byte that is not the terminator.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;
typedef struct {
  const char *__null_terminated p;
} rd;

int to_quote(rd *r) {
  while (*r->p != '"') {
    if (*r->p == 0)
      return 1;
    r->p++;
  }
  r->p++;
  return 0;
}

int quoted_length(rd *r, size_t *__single n) {
  if (*r->p != '"')
    return 1;
  r->p++;
  while (*r->p != '"') {
    if (*r->p == 0)
      return 1;
    else if (*r->p == '\\') {
      r->p++;
      (*n)++;
      if (*r->p == 0)
        return 1;
    }
    r->p++;
    (*n)++;
  }
  r->p++;
  return 0;
}

int step_or_two(const char *__null_terminated p, int c) {
  if (*p == 0)
    return 1;
  if (c & 1) {
    p++;
    if (*p == 0)
      return 1;
  }
  p++;
  return 0;
}

int step_untested(rd *r, int c) {
  while (*r->p != '"') {
    if (c)
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'r->p++' does not step past the terminator
      r->p++;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'r->p++' does not step past the terminator
    r->p++;
  }
  return 0;
}
