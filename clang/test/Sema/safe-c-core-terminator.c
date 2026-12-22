// A terminator stays known at the position it was found, through stores that
// cannot reach it, and a write that may reach it forgets it.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

#include "Inputs/safe-c-static-bounds-libc-types.h"

typedef __SIZE_TYPE__ size_t;
int st(const char *__null_terminated s _Noescape);
int take_string(const char *s _Noescape);
int read_into(char *__counted_by(n) s, int n)
    _Post(return == 0 || _Terminated(s));
int rd(char *__counted_by(n) s, int n) _Post(return == 0 || _Terminated(s));
int wr(char *__counted_by(n) s, int n);

int skip_word(const char *__counted_by(n) src, unsigned long n) {
  char buf[16];
  unsigned long i = 0;
  for (; i < 15 && i < n; i++)
    buf[i] = src[i];
  if (i >= 16)
    return 0;
  buf[i] = 0;
  char *p = buf;
  while (*p && *p != ' ')
    p++;
  return *p;
}

static char *__bidi_indexable skip_to(char *__bidi_indexable s, char c)
    _Pre(_Terminated(s)) _Post(_Terminated(return)) {
  char *__bidi_indexable p = s;
  while (*p && *p != c)
    p++;
  return p;
}

int cut_twice(char *__bidi_indexable s) _Pre(_Terminated(s)) {
  char *q = skip_to(s, 'a');
  if (*q != 'a')
    return 0;
  *q = 0;
  q = skip_to(q + 1, 'b');
  return *q;
}

static size_t copy_name(char *__counted_by(size) dest _Noescape,
                        const char *__null_terminated src _Noescape,
                        size_t size) _Pre(size >= 1) _Post(_Terminated(dest)) {
  size_t i;
  for (i = 0; i < size - 1 && *src; i++)
    dest[i] = *src++;
  dest[i] = 0;
  return i;
}

int copied(void) {
  char key[16] = "";
  copy_name(key, "k", sizeof key);
  return take_string(key);
}

int read_checked(void) {
  char a[8];
  if (read_into(a, 8))
    return take_string(a);
  return 0;
}

int byte_at_length(void) {
  char a[8] = "x";
  size_t len = strlen(a);
  return a[len];
}

static int clear_first(char *__counted_by(n) d, size_t n) _Pre(n >= 1)
    _Post(_Terminated(d)) {
  d[0] = 0;
  return 1;
}

size_t cleared_length(char *__counted_by(n) s, size_t n) {
  if (n < 1)
    return 0;
  clear_first(s, n);
  return strlen(s);
}

int byte_past_length(void) {
  char a[8] = "x";
  size_t n = strlen(a);
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'n + 1 < 8' for 'a[n + 1]' ('a' holds 8 elements)
  return a[n + 1];
}

int first_overwritten(void) {
  char a[2];
  a[0] = 0;
  a[0] = 'x';
  a[1] = 'y';
  char *p = a;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  while (*p)
    p++;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  return *p;
}

int last_overwritten(void) {
  char a[4];
  a[3] = 0;
  char *q = a + 3;
  *q = 'x';
  a[0] = 'x';
  a[1] = 'x';
  a[2] = 'x';
  char *p = a;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  while (*p)
    p++;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  return *p;
}

int written_by_call(int c) {
  char a[4];
  a[3] = 0;
  wr(a, 4);
  char *p = a;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  while (*p)
    p++;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  return *p;
}

int written_anywhere(int c, int i) {
  char a[4];
  a[3] = 0;
  if (i < 0 || i > 3)
    return 0;
  a[i] = 'x';
  char *p = a;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  while (*p)
    p++;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  return *p;
}

int second_overwritten(char *__counted_by(n) s, int n) _Pre(_Terminated(s)) {
  if (n < 2)
    return 0;
  s[1] = 'x';
  char *p = s;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  while (*p)
    p++;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  return *p;
}

int written_through_another(char *__bidi_indexable s, char *__bidi_indexable t)
    _Pre(_Terminated(s)) {
  char *p = s;
  if (*s)
    p++;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 't[0]' is in bounds
  t[0] = 'x';
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  while (*p)
    p++;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  return *p;
}

int step_past(char *__bidi_indexable s) _Pre(_Terminated(s)) {
  char *p = s;
  while (*p)
    p++;
  p++;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  return *p;
}

int changed_after_read(void) {
  char a[8];
  char *q = a;
  int r = rd(a, 8);
  if (r) {
    q[0] = 'x';
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time
    return st(a);
  }
  return 0;
}

int set_somewhere(int j, int i) {
  char a[8];
  char *p = a + (j & 3);
  p[i & 3] = 0;
  // CHECK: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time
  // CHECK: compare gained term-from-indexable {{.*}}:[[@LINE+1]]:13
  return st(a);
}

int other_array_written(const char *in, unsigned i) {
  char line[4];
  char key[16] = "";
  if (i > 3)
    return 0;
  line[i] = *in;
  return st(key);
}
