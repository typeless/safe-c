// What the C library's types files say of a 0: isspace(0) is 0, so a byte it
// accepts is not a terminator, and fgets ends its buffer with a 0 wherever its
// result is not null.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem \
// RUN:   %resource_dir/safe-c-libc -isystem %S/Inputs/safe-c-core-stdio \
// RUN:   -verify -verify-ignore-unexpected=note %s

#include <ctype.h>
#include <stdio.h>

void ask(const char *__bidi_indexable s) _Pre(_Terminated(s)) _Writes();

int skip(const char *s) {
  while (isspace((unsigned char)*s))
    s++;
  return *s;
}
int skip_letters(const char *s) {
  while (isalpha((unsigned char)*s))
    s++; // expected-error {{cannot prove 's++' does not step past the terminator}}
  return *s;
}
int skip_others(const char *s) {
  while (!isspace((unsigned char)*s))
    s++; // expected-error {{cannot prove 's++' does not step past the terminator}}
  return *s;
}

void line(FILE *f) {
  char b[16];
  if (fgets(b, sizeof b, f))
    ask(b);
}
void line_not_tested(FILE *f) {
  char b[16];
  fgets(b, sizeof b, f);
  ask(b); // expected-error {{Safe C cannot prove '_Terminated(b)'}}
}
void no_line(FILE *f) {
  char b[16];
  if (!fgets(b, sizeof b, f))
    ask(b); // expected-error {{Safe C cannot prove '_Terminated(b)'}}
}
void next_line(FILE *f) {
  char b[16];
  if (!fgets(b, sizeof b, f))
    return;
  fgets(b, sizeof b, f);
  ask(b); // expected-error {{Safe C cannot prove '_Terminated(b)'}}
}
