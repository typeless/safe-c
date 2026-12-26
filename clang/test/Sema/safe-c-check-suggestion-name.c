// The variable a suggested check introduces has a name the file does not use.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

int ordered(int a, int b) _Pre(a < b); // expected-note {{the '_Pre' is here}}
int taken(int x, int checked) {
  return ordered(x & 7, checked); // expected-error {{Safe C cannot prove '(x & 7) < checked', which 'ordered' requires of every caller}} \
                                  // expected-note {{for example: int checked2 = x & 7; if (checked2 >= checked) return -1; and use 'checked2' in place of 'x & 7'}}
}
