// A terminated result keeps its terminator, in the array it points into and in
// the array the call was given.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

#include <safec.h>
typedef __SIZE_TYPE__ size_t;
static int take_string(const char *__null_terminated s) { return s[0]; }

static char *__bidi_indexable find(char *__bidi_indexable s)
    _Pre(_Terminated(s)) _Post(_Terminated(return)) _Writes() {
  while (*s && *s != '=')
    s++;
  return s;
}

static size_t copy(char *__counted_by(size) restrict dest,
                   const char *__bidi_indexable src, size_t size)
    _Pre(size >= 1) _Pre(_Terminated(src)) _Post(_Terminated(dest))
        _Writes(dest) {
  size_t i;
  for (i = 0; i < size - 1 && src[i]; i++)
    dest[i] = src[i];
  dest[i] = '\0';
  return i;
}

int copies(void) {
  char a[8] = "x", b[8];
  copy(b, a, sizeof b);
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time
  return take_string(b) + take_string(a);
}
// CHECK: compare gained term-from-indexable {{.*}}:[[@LINE-2]]:39

int finds(void) {
  char a[8] = "x";
  char *v = find(a);
  return take_string(v);
}

static char *__bidi_indexable to_end(char *__bidi_indexable s)
    _Pre(_Terminated(s)) _Post(_Terminated(return)) _Writes() {
  while (*s)
    s++;
  return s;
}

static char *__bidi_indexable one_step(char *__bidi_indexable s)
    _Pre(_Terminated(s)) _Post(_Terminated(return)) _Writes() {
  if (*s)
    s++;
  return s;
}

static char *__bidi_indexable walk_copy(char *__counted_by(n) s, int n)
    _Pre(_Terminated(s)) _Post(_Terminated(return)) _Writes() {
  char *p = s;
  while (*p && *p != '=')
    p++;
  return p;
}
