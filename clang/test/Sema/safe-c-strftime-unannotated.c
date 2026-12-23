// glibc and musl declare strftime with no bounds: Safe C sizes its buffer
// (safec-libc.apinotes) and requires a terminated format, as Apple's header
// says. Before, a char array format and an oversized count compiled on Linux.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang_cc1 -isystem %t/sys -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -triple aarch64-unknown-linux-gnu -verify %t/a.c

//--- sys/time.h
typedef __SIZE_TYPE__ size_t;
struct tm { int tm_sec; const char *tm_zone; };
extern size_t strftime( // expected-note {{no types file declares 'strftime'}}
                       char *__restrict s, size_t max, const char *__restrict f,
                       const struct tm *__restrict tp);

//--- a.c
#include <time.h>
void ok(void) {
  char o[64];
  struct tm z = {0};
  strftime(o, sizeof o, "%Y", &z);
}
void format(void) {
  char o[64];
  char f[4] = {'%', 'Y', '%', 'm'};
  struct tm z = {0};
  strftime(o, sizeof o, f, &z); // expected-error {{nothing says how much memory 'strftime' accesses or keeps}}
}
void size(size_t n) {
  char o[64];
  struct tm z = {0};
  strftime(o, n, "%Y", &z); // expected-error {{Safe C cannot prove the buffer passed to the C library function 'strftime' holds as much as the size or count passed with it}} \
                               // expected-note {{compare the size or count}}
}
