// A terminator one of two paths writes, or that a loop writes again, is at a
// place that depends on the path, and still in the array.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;
int more(void);
int take_string(const char *__null_terminated s _Noescape);
int rd(char *__counted_by(n) s, int n) _Post(return == 0 || _Terminated(s));
void put(char *__counted_by(n) b, size_t n) _Writes(b);

int either_place(int c) {
  char b[8];
  if (c)
    b[3] = 0;
  else
    b[5] = 0;
  return take_string(b);
}

int either_index(int c, unsigned i, unsigned j) {
  char b[8];
  if (i > 7 || j > 7)
    return 0;
  if (c)
    b[i] = 0;
  else
    b[j] = 0;
  return take_string(b);
}

int written_each_turn(void) {
  char b[8] = "";
  int t = 0;
  while (more()) {
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time
    t += take_string(b);
    b[2] = 'x';
    b[4] = 0;
  }
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time
  return t + take_string(b);
}
// CHECK: compare gained term-from-indexable {{.*}}:[[@LINE-7]]:22
// CHECK: compare gained term-from-indexable {{.*}}:[[@LINE-3]]:26

int index_each_turn(unsigned i) {
  char b[8] = "";
  int t = 0;
  while (more()) {
    if (i > 7)
      return 0;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time
    t += take_string(b);
    b[0] = 'x';
    b[i] = 0;
    i++;
  }
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time
  return t + take_string(b);
}
// CHECK: compare gained term-from-indexable {{.*}}:[[@LINE-8]]:22
// CHECK: compare gained term-from-indexable {{.*}}:[[@LINE-3]]:26

int first_overwritten(void) {
  char a[2];
  a[0] = 0;
  a[0] = 'x';
  a[1] = 'y';
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time
  return take_string(a);
}

int behind_two_stores(void) {
  char a[8];
  a[7] = 0;
  a[0] = 'x';
  a[1] = 'y';
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time
  return take_string(a);
}

int behind_index_store(unsigned i) {
  char a[8];
  if (i > 6)
    return 0;
  a[7] = 0;
  a[i] = 'x';
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time
  return take_string(a);
}

int index_after_first(unsigned i) {
  char a[8];
  if (i < 1 || i > 7)
    return 0;
  a[0] = 0;
  a[i] = 'x';
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time
  return take_string(a);
}

int inner_overwritten(void) {
  char a[8];
  a[7] = 0;
  char *__counted_by(4) q = a + 4;
  q[3] = 'x';
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time
  return take_string(a);
}

int filled(void) {
  char a[8] = "";
  if (rd(a, 8))
    return take_string(a);
  return 0;
}

int walk_text(void) {
  char b[8] = "abc";
  char *p = b;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  while (*p)
    p++;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  return *p;
}
// CHECK: compare gained deref {{.*}}:[[@LINE-5]]:10
// CHECK: compare gained deref {{.*}}:[[@LINE-3]]:10

int walk_either_array(int c) {
  char a[2], b[2];
  char *p = a;
  if (c)
    p = b;
  *p = 0;
  a[0] = 'x';
  a[1] = 'x';
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  while (*p)
    p++;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  return *p;
}

int other_filled(void) {
  char a[8] = "", o[8] = "";
  put(o, 8);
  return take_string(a);
}

int copied_line(const char *__counted_by(n) in, size_t n) {
  char line[64];
  char key[16] = "";
  size_t i = 0;
  for (; i < 63 && i < n; i++)
    line[i] = in[i];
  if (i >= 64)
    return 0;
  line[i] = 0;
  return take_string(line) + take_string(key);
}

int walk_either_place(int c) {
  char b[8];
  if (c)
    b[3] = 0;
  else
    b[5] = 0;
  char *p = b;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  while (*p)
    p++;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  return *p;
}
// CHECK: compare gained deref {{.*}}:[[@LINE-5]]:10
// CHECK: compare gained deref {{.*}}:[[@LINE-3]]:10

int walk_index(unsigned i) {
  char b[16];
  if (i < 3 || i > 15)
    return 0;
  b[i] = 0;
  char *p = b;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  while (*p)
    p++;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  return *p;
}
// CHECK: compare gained deref {{.*}}:[[@LINE-5]]:10
// CHECK: compare gained deref {{.*}}:[[@LINE-3]]:10

int walk_constant(void) {
  char b[16];
  b[9] = 0;
  char *p = b;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  while (*p)
    p++;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  return *p;
}
// CHECK: compare gained deref {{.*}}:[[@LINE-5]]:10
// CHECK: compare gained deref {{.*}}:[[@LINE-3]]:10

int walk_maybe_two(unsigned i, int c) {
  char b[16];
  if (i < 3 || i > 15)
    return 0;
  b[i] = 0;
  if (c)
    b[2] = 0;
  char *p = b;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  while (*p)
    p++;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  return *p;
}
// CHECK: compare gained deref {{.*}}:[[@LINE-5]]:10
// CHECK: compare gained deref {{.*}}:[[@LINE-3]]:10

int walk_index_or_constant(unsigned i, int c) {
  char b[16];
  if (i > 15)
    return 0;
  if (c)
    b[i] = 0;
  else
    b[4] = 0;
  char *p = b;
  while (*p)
    p++;
  return *p;
}

int walk_after_index(unsigned i) {
  char b[16];
  if (i > 14)
    return 0;
  b[15] = 0;
  b[i] = 0;
  char *p = b + i + 1;
  while (*p)
    p++;
  return *p;
}
