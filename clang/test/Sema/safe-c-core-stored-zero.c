// A store of a constant 0 into a local char array, proven in bounds,
// terminates the array until a store into it, or a call that writes
// through it or through a pointer of a type it names.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -I %S/Inputs/safe-c-core-snprintf-types \
// RUN:   -isystem %resource_dir/safe-c-libc -isystem %S/Inputs/safe-c-core-stdio \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=error:

#include <stdio.h>
#include <string.h>
#include <lib20.h>

size_t init_literal(void) {
  char buf[8] = "hi";
  return strlen(buf) + (size_t)strcmp(buf, "hi");
}

int stored_at_index(const char *__counted_by(8) s) {
  char t[8];
  size_t n = 0;
  while (n < sizeof t - 1 && s[n] != ' ') {
    t[n] = s[n];
    n++;
  }
  t[n] = 0;
  return printf("%s\n", t);
}

size_t stored_then_written(unsigned i) {
  char t[8];
  t[7] = 0;
  if (i >= sizeof t)
    return 0;
  t[i] = 'x';
  return strlen(t);
}
// COMPARE: [[@LINE-2]]:17: error: Safe C cannot prove a terminator

size_t stored_then_scribbled(void) {
  char t[8];
  t[7] = 0;
  lib_scribble(t, sizeof t);
  return strlen(t);
}
// COMPARE: [[@LINE-2]]:17: error: Safe C cannot prove a terminator

size_t stored_in_other_array(void) {
  char t[8];
  char u[8];
  u[7] = 0;
  return strlen(t);
}
// COMPARE: [[@LINE-2]]:17: error: Safe C cannot prove a terminator

size_t stored_on_one_arm(int c) {
  char t[8];
  if (c)
    t[0] = 0;
  return strlen(t);
}
// COMPARE: [[@LINE-2]]:17: error: Safe C cannot prove a terminator

size_t stored_unchecked(unsigned i) {
  char t[8];
  __unsafe { t[i] = 0; }
  return strlen(t);
}
// COMPARE: [[@LINE-2]]:17: error: Safe C cannot prove a terminator

size_t braced_unterminated(void) { return strlen((char[2]){"ab"}); }
// COMPARE: [[@LINE-1]]:50: error: Safe C cannot prove a terminator

size_t braced_terminated(void) {
  char b[4] = {"ab"};
  return strlen(b);
}

size_t stored_then_aliased(void) {
  char t[8];
  t[7] = 0;
  char *__bidi_indexable p = t;
  p[7] = 'x';
  return strlen(t);
}
// COMPARE: [[@LINE-2]]:17: error: Safe C cannot prove a terminator
