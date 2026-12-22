// A call that borrows a string and keeps no pointer to it leaves the string
// terminated; one that may keep or write it does not.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

#include <safec.h>
struct _View v {
  char *__counted_by(n) p;
  int n;
};
static void w0(void) {}

static int read_first(const char *__bidi_indexable s) _Pre(_Terminated(s)) {
  return s[0];
}

static void keep(struct v *o, char *__counted_by(n) p, int n) {
  *o = (struct v){p, n};
}

static void write_kept(struct v *o) {
  if (o->n > 1)
    o->p[1] = 'x';
}

static void fill(char *__counted_by(n) p, int n) {
  if (n > 1)
    p[1] = 'x';
}

static char *__bidi_indexable same(char *__bidi_indexable p) { return p; }

static const char *__bidi_indexable same_const(const char *__bidi_indexable p) {
  return p;
}

int kept_then_written(void) {
  char a[2] = "a";
  struct v x = {0};
  keep(&x, a, 2);
  write_kept(&x);
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '_Terminated(a)' for this call to 'read_first'
  return read_first(a);
}

int filled(void) {
  char a[2] = "a";
  fill(a, 2);
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '_Terminated(a)' for this call to 'read_first'
  return read_first(a);
}

int returned_then_written(void) {
  char a[2] = "a";
  char *q = same(a);
  w0();
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'q[1]' is in bounds
  q[1] = 'x';
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '_Terminated(a)' for this call to 'read_first'
  return read_first(a);
}

int returned_then_filled(void) {
  char a[2] = "a";
  char *q = same(a);
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove the buffer passed to 'fill' holds as much as the size or count passed with it
  fill(q, 2);
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '_Terminated(a)' for this call to 'read_first'
  return read_first(a);
}

int borrowed_twice(void) {
  char a[2] = "a";
  int r = read_first(a);
  w0();
  // CHECK: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove '_Terminated(a)' for this call to 'read_first'
  // CHECK: compare gained pre {{.*}}:[[@LINE+1]]:10
  return read_first(a) + r;
}

int const_result(void) {
  char a[2] = "a";
  const char *q = same_const(a);
  w0();
  // CHECK: :[[@LINE+3]]:{{[0-9]+}}: error: Safe C cannot prove '_Terminated(a)' for this call to 'read_first'
  // CHECK: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove '_Terminated(q)' for this call to 'read_first'
  // CHECK: compare gained pre {{.*}}:[[@LINE+1]]:10
  return read_first(a) + read_first(q);
}

static int apart(char *__bidi_indexable restrict d,
                 const char *__bidi_indexable s, int i) _Pre(_Terminated(s))
    _Pre(_Terminated(d)) {
  if (!*s)
    return 0;
  d[0] = 'x';
  return s[1];
}

static int maybe_same(char *__bidi_indexable d, const char *__bidi_indexable s)
    _Pre(_Terminated(s)) _Pre(_Terminated(d)) {
  if (!*s)
    return 0;
  d[0] = 'x';
  return s[1];
}

static int restrict_reassigned(char *__bidi_indexable restrict d,
                               const char *__bidi_indexable s)
    _Pre(_Terminated(s)) _Pre(_Terminated(d)) {
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: casting 'const char *__bidi_indexable' to 'char *' removes 'const', so memory that must not change (a const global, a string literal) could be written; keep 'const' on the result, or copy the data into a writable buffer
  d = (char *)s;
  if (!*s)
    return 0;
  d[1] = 'x';
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 's[2]' is in bounds
  return s[2];
}
