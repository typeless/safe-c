// Static bounds: a weak table may be replaced at link time, so a read of it
// gives no range. Safe C rejects 'weak' outside system headers; this one
// comes from one.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -verify %s

#include <safe-c-weak-table.h>

const unsigned strong_table[4] = {0, 1, 2, 3};

int weak_table_read(const unsigned char *__counted_by(n) p, unsigned long n, unsigned i) {
  if (i >= 4 || n < 8)
    return 0;
  return p[strong_table[i] + 4]
       + p[weak_table[i] + 4]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
