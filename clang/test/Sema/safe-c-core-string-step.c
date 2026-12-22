// Two steps over a string each need a byte that is not the terminator.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;
typedef struct {
  const char *__null_terminated p;
} rd;

int quoted(rd *r) {
  while (*r->p != '"') {
    if (*r->p == 0)
      return 1;
    else if (*r->p == '\\') {
      r->p++;
      if (*r->p == 0)
        return 1;
    }
    r->p++;
  }
  r->p++;
  return 0;
}

int counted_first(rd *r, size_t *__single n) {
  while (*r->p != '"') {
    (*n)++;
    if (*r->p == 0)
      return 1;
    r->p++;
  }
  r->p++;
  return 0;
}

int second_untested(rd *r, int c) {
  if (*r->p == 0)
    return 1;
  if (c) {
    r->p++;
  }
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'r->p++' does not step past the terminator
  r->p++;
  return 0;
}

int each_tested(rd *r, int c) {
  if (*r->p == 0)
    return 1;
  if (c) {
    r->p++;
    if (*r->p == 0)
      return 1;
    r->p++;
  }
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'r->p++' does not step past the terminator
  r->p++;
  return 0;
}

int third_untested(rd *r, int c) {
  if (*r->p == 0)
    return 1;
  if (c) {
    r->p++;
    if (*r->p == 0)
      return 1;
  }
  r->p++;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'r->p++' does not step past the terminator
  r->p++;
  return 0;
}

int tested_in_loop(const char *__null_terminated p, int c) {
  if (*p == 0)
    return 1;
  while (c--) {
    p++;
    if (*p == 0)
      return 1;
  }
  p++;
  return *p;
}

int untested_in_loop(const char *__null_terminated p, int c) {
  if (*p == 0)
    return 1;
  while (c--) {
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'p++' does not step past the terminator
    p++;
  }
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'p++' does not step past the terminator
  p++;
  return *p;
}
