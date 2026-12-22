// snprintf with a constant size from 1 to its local char array's size
// ends what it writes with a 0, unless its result is negative; the array
// holds the 0 until a store into it, or a call that writes through it. A
// library function given a handle that may hold a pointer, as an incomplete
// struct may, can keep the array, so the fact is not made.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -I %S/Inputs/safe-c-core-snprintf-types \
// RUN:   -isystem %resource_dir/safe-c-libc -isystem %S/Inputs/safe-c-core-stdio \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=error:

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>
#include <lib20.h>

int open_written(int k) {
  char tmp[16];
  int n = snprintf(tmp, sizeof tmp, "%d", k);
  if (n < 0 || (size_t)n >= sizeof tmp)
    return -1;
  FILE *_Nullable f = fopen(tmp, "r");
  if (!f)
    return -1;
  fclose(f);
  return remove(tmp);
}

int open_unguarded(int k) {
  char tmp[16];
  snprintf(tmp, sizeof tmp, "%d", k);
  FILE *_Nullable f = fopen(tmp, "r");
  if (f)
    fclose(f);
  return 0;
}
// COMPARE: [[@LINE-5]]:29: error: Safe C cannot prove a terminator

int open_overwritten(int k, unsigned i) {
  char tmp[16];
  int n = snprintf(tmp, sizeof tmp, "%d", k);
  if (n < 0 || i >= sizeof tmp)
    return -1;
  tmp[i] = 'x';
  FILE *_Nullable f = fopen(tmp, "r");
  if (f)
    fclose(f);
  return 0;
}
// COMPARE: [[@LINE-5]]:29: error: Safe C cannot prove a terminator

int open_streamed(const char *__counted_by(20) junk) {
  char tmp[16];
  FILE *_Nullable s = fmemopen(tmp, sizeof tmp, "w");
  if (!s)
    return -1;
  int n = snprintf(tmp, sizeof tmp, "%d", 1);
  if (n < 0) {
    fclose(s);
    return -1;
  }
  fwrite(junk, 1, 20, s);
  fclose(s);
  FILE *_Nullable f = fopen(tmp, "r");
  if (f)
    fclose(f);
  return 0;
}
// COMPARE: compare lost term-from-indexable {{.*}}safe-c-core-snprintf.c:[[@LINE-5]]:29 'tmp'

int open_aliased(int k, unsigned i) {
  char tmp[16];
  char *p = &tmp[0];
  int n = snprintf(tmp, sizeof tmp, "%d", k);
  if (n < 0 || i >= sizeof tmp)
    return -1;
  p[i] = 'x';
  FILE *_Nullable f = fopen(tmp, "r");
  if (f)
    fclose(f);
  return 0;
}
// COMPARE: [[@LINE-5]]:29: error: Safe C cannot prove a terminator

int open_scribbled_unsafe(int k) {
  char tmp[16];
  int n = snprintf(tmp, sizeof tmp, "%d", k);
  if (n < 0)
    return -1;
  __unsafe { lib_scribble(tmp, sizeof tmp); }
  FILE *_Nullable f = fopen(tmp, "r");
  if (f)
    fclose(f);
  return 0;
}
// COMPARE: [[@LINE-5]]:29: error: Safe C cannot prove a terminator

int open_next_round(int k) {
  for (int j = 0; j < 2; j++) {
    char tmp[16];
    if (j) {
      FILE *_Nullable f = fopen(tmp, "r");
      if (f)
        fclose(f);
    }
    if (snprintf(tmp, sizeof tmp, "%d", k) < 0)
      return -1;
  }
  return 0;
}
// COMPARE: [[@LINE-9]]:33: error: Safe C cannot prove a terminator

long open_after_parse(const char *__counted_by(16) junk, int k) {
  char tmp[16];
  char *__null_terminated _Nullable end = 0;
  if (snprintf(tmp, sizeof tmp, "%d", k) < 0)
    return -1;
  long v = strtol(tmp, &end, 10);
// COMPARE: [[@LINE-1]]:19: error: the result is a string inside a buffer
  if (!end)
    return -1;
  char *q = __null_terminated_to_indexable(end);
  memcpy(q, junk, 0);
  FILE *_Nullable f = fopen(tmp, "r");
  if (f)
    fclose(f);
  return v;
}
// COMPARE: [[@LINE-5]]:29: error: Safe C cannot prove a terminator
// COMPARE: compare lost term-from-indexable {{.*}}safe-c-core-snprintf.c:[[@LINE-12]]:19 'tmp'

int open_after_sized(const char *__counted_by(16) junk, int k, int m) {
  char tmp[16];
  char *p = 0;
  if (m < 1 || m > 4)
    return -1;
  size_t sized = sizeof(char[(p = tmp, m)]);
  if (snprintf(tmp, sizeof tmp, "%d", k) < 0)
    return -1;
  memcpy(p, junk, 16);
  FILE *_Nullable f = fopen(tmp, "r");
  if (f)
    fclose(f);
  return (int)sized;
}
// COMPARE: [[@LINE-5]]:29: error: Safe C cannot prove a terminator

int remove_viewed(int k) {
  char tmp[16];
  struct view v = lib_fill(tmp, sizeof tmp);
  int n = snprintf(tmp, sizeof tmp, "%d", k);
  if (n < 0 || (size_t)n >= sizeof tmp)
    return -1;
  memset(v.p, 'A', v.n);
  return remove(tmp);
}
// COMPARE: [[@LINE-2]]:17: error: Safe C cannot prove a terminator

int remove_noded(int k) {
  char tmp[16];
  struct node *_Nullable v = lib_node(tmp, sizeof tmp);
  int n = snprintf(tmp, sizeof tmp, "%d", k);
  if (!v || n < 0 || (size_t)n >= sizeof tmp)
    return -1;
  memset(v->p, 'A', v->n);
  return remove(tmp);
}
// COMPARE: [[@LINE-2]]:17: error: Safe C cannot prove a terminator

int remove_after_va_arg(int k, ...) {
  char tmp[16];
  char *p = 0;
  __unsafe {
    va_list ap;
    va_start(ap, k);
    (void)va_arg(ap, char (*)[(p = tmp, 1)]);
    va_end(ap);
  }
  int n = snprintf(tmp, sizeof tmp, "%d", k);
  if (n < 0 || (size_t)n >= sizeof tmp)
    return -1;
  if (p)
    memset(p, 'A', 16);
// COMPARE: [[@LINE-1]]:5: error: Safe C cannot prove the buffer passed
  return remove(tmp);
}
// COMPARE: [[@LINE-2]]:17: error: Safe C cannot prove a terminator
// COMPARE: compare gained bounds-check {{.*}}safe-c-core-snprintf.c:[[@LINE-5]]:5

int open_overwritten_result(int k) {
  char tmp[16];
  int n = snprintf(tmp, sizeof tmp, "%d", k);
  n = 0;
  if (n < 0)
    return -1;
  return remove(tmp);
}
// COMPARE: [[@LINE-2]]:17: error: Safe C cannot prove a terminator

int open_narrowed_result(int k) {
  char tmp[16];
  unsigned char n = snprintf(tmp, sizeof tmp, "%d", k);
  if (n > 200)
    return -1;
  return remove(tmp);
}
// COMPARE: [[@LINE-2]]:17: error: Safe C cannot prove a terminator

int remove_attached(struct sink *s, const char *__counted_by(20) junk) {
  char tmp[16];
  lib_attach(s, tmp, sizeof tmp);
  int n = snprintf(tmp, sizeof tmp, "%d", 1);
  if (n < 0)
    return -1;
  lib_push(s, junk, 20);
  return remove(tmp);
}
// COMPARE: [[@LINE-2]]:17: error: Safe C cannot prove a terminator

int remove_tokenized(int k) {
  char tmp[16];
  if (snprintf(tmp, sizeof tmp, "%d", k) < 0)
    return -1;
  struct token *_Nullable t = lib_first(tmp);
  if (t)
    lib_chop(t);
  return remove(tmp);
}
// COMPARE: [[@LINE-2]]:17: error: Safe C cannot prove a terminator
// COMPARE: compare lost term-from-indexable {{.*}}safe-c-core-snprintf.c:[[@LINE-6]]:41 'tmp'
