// The compiler's types files for <string.h> and <strings.h> describe the C
// library's string functions: on a libc that annotates nothing (glibc, musl,
// picolibc) a returned string is terminated and a buffer is as long as its
// count; on Apple's, whose own declarations write '__unsafe_indexable' where
// safec.h does not, the restatements spell what Apple's do. A function the
// libc does not declare is restated to nothing, though safec.h declares it.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c --target=aarch64-linux-gnu -nostdlibinc -isystem %t/plain -fsyntax-only -Xclang -verify -Xclang -verify-ignore-unexpected=note %t/t.c
// RUN: %clang -fsafe-c --target=aarch64-linux-gnu -nostdlibinc -isystem %t/sparse -fsyntax-only -Xclang -verify %t/sparse.c
// RUN: %clang -fsafe-c --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -fsyntax-only -Xclang -verify -Xclang -verify-ignore-unexpected=note %t/t.c
// RUN: %clang -fsafe-c --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -fsyntax-only -Xclang -ast-dump -Xclang -ast-dump-filter=bzero %t/zero.c | FileCheck %s --check-prefix=APPLE
// RUN: %clang -fsafe-c --target=aarch64-linux-gnu -nostdlibinc -isystem %t/plain -fsyntax-only -Xclang -ast-dump -Xclang -ast-dump-filter=bzero %t/zero.c | FileCheck %s --check-prefix=PLAIN
// RUN: %clang -fsafe-c --target=aarch64-linux-gnu -nostdlibinc -isystem %t/plain -fsyntax-only -Xclang -verify %t/no-under.c
// RUN: %clang -fsafe-c --target=aarch64-linux-gnu -nostdlibinc -isystem %t/plain -fsyntax-only -Xclang -verify -Xclang -verify-ignore-unexpected=note %t/search.c
// RUN: %clang -fsafe-c --target=aarch64-linux-gnu -nostdlibinc -isystem %t/empty -fsyntax-only -Xclang -verify %t/absent.c
// RUN: %clang -fsafe-c --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -pedantic -Werror -fsyntax-only -Xclang -verify %t/pedantic.c
// RUN: %clang -fsafe-c --target=arm64-apple-macos -nostdlibinc -isystem %t/vendor -Wno-fortify-source -Wno-stringop-overread -fsyntax-only -Xclang -verify -Xclang -verify-ignore-unexpected=note %t/vendor.c
// RUN: %clang -fsafe-c --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -fsyntax-only -Xclang -ast-dump -Xclang -ast-dump-filter=memset_ %t/pattern.c | FileCheck %s --check-prefix=PATTERN
// PATTERN: FunctionDecl {{.*}}safe-c-libc{{/|\\}}string.h{{.*}} memset_pattern4
// PATTERN: AnnotateAttr {{.*}} "safec_types"
// PATTERN: FunctionDecl {{.*}}safe-c-libc{{/|\\}}string.h{{.*}} memset_pattern8
// PATTERN: AnnotateAttr {{.*}} "safec_types"
// PATTERN: FunctionDecl {{.*}}safe-c-libc{{/|\\}}string.h{{.*}} memset_pattern16
// PATTERN: AnnotateAttr {{.*}} "safec_types"
// PATTERN: FunctionDecl {{.*}}safe-c-libc{{/|\\}}string.h{{.*}} memset_s
// PATTERN: AnnotateAttr {{.*}} "safec_types"
// APPLE: FunctionDecl {{.*}}safe-c-libc{{/|\\}}_strings.h{{.*}} bzero
// APPLE: AnnotateAttr {{.*}} "safec_types"
// PLAIN: FunctionDecl {{.*}}safe-c-libc{{/|\\}}strings.h{{.*}} bzero
// PLAIN: AnnotateAttr {{.*}} "safec_types"

//--- plain/string.h
typedef __SIZE_TYPE__ size_t;
void *memcpy(void *, const void *, size_t);
size_t strlen(const char *);
int strcmp(const char *, const char *);
char *strchr(const char *, int);
char *strrchr(const char *, int);
char *strstr(const char *, const char *);
char *strdup(const char *);
char *strndup(const char *, size_t);
char *strcpy(char *, const char *);
char *strcat(char *, const char *);
int strncmp(const char *, const char *, size_t);
char *strcasestr(const char *, const char *);
char *strpbrk(const char *, const char *);
char *strsignal(int);
char *strchrnul(const char *s, int c);
#include <strings.h>

//--- plain/strings.h
typedef __SIZE_TYPE__ size_t;
void bzero(void *, size_t);
char *index(const char *, int);

//--- sparse/string.h
typedef __SIZE_TYPE__ size_t;
size_t strlen(const char *);

//--- sparse/strings.h

//--- sparse.c
// expected-no-diagnostics
#include <string.h>
int g(const char *__null_terminated s) {
  return strcmp(s, "a") + (strchr(s, 'b') != 0) + (int)strlen(s);
}

//--- apple/string.h
#include <ptrcheck.h>
typedef __SIZE_TYPE__ size_t;
void *__sized_by(n) memcpy(void *__sized_by(n) d, const void *__sized_by(n) s, size_t n);
size_t strlen(const char *s);
char *__null_terminated strcpy(char *__unsafe_indexable d, const char *s);
char *__null_terminated strcat(char *__unsafe_indexable d, const char *s);
int strncmp(const char *__unsafe_indexable a, const char *__unsafe_indexable b, size_t n);
char *__null_terminated strcasestr(const char *s, const char *t);
char *__null_terminated strpbrk(const char *s, const char *set);
char *__null_terminated strsignal(int sig);
void memset_pattern4(void *__sized_by(n) b, const void *__sized_by(4) p, size_t n);
void memset_pattern8(void *__sized_by(n) b, const void *__sized_by(8) p, size_t n);
void memset_pattern16(void *__sized_by(n) b, const void *__sized_by(16) p, size_t n);
#if defined(__STDC_WANT_LIB_EXT1__) && __STDC_WANT_LIB_EXT1__ >= 1
typedef size_t rsize_t;
typedef int errno_t;
errno_t memset_s(void *__sized_by(m) b, rsize_t m, int c, rsize_t n);
#endif
#include <_strings.h>

//--- apple/strings.h
#include <_strings.h>

//--- apple/_strings.h
#include <ptrcheck.h>
typedef __SIZE_TYPE__ size_t;
void bzero(void *__sized_by(n) b, size_t n);
char *__null_terminated index(const char *s, int c);

//--- t.c
#include <string.h>
int f(int e, const char *__null_terminated s) {
  const char *__null_terminated m = strcasestr(s, "x");
  const char *__null_terminated p = strpbrk(s, "ab");
  const char *__null_terminated g = strsignal(e);
  const char *__null_terminated i = index(s, 'a');
  char b[4];
  bzero(b, 4);
  bzero(b, 8); // expected-error {{always fails}}
  return (int)strlen(m) + (p != 0) + (g != 0) + (i != 0) + b[0];
}

//--- zero.c
#include <string.h>
#include <strings.h>
void z(char *__counted_by(8) b) { bzero(b, 8); }

//--- no-under.c
// expected-no-diagnostics
#if __has_include(<_strings.h>)
#include <_strings.h>
#endif
#include <strings.h>

//--- pattern.c
#define __STDC_WANT_LIB_EXT1__ 1
#include <string.h>
void p(char *__counted_by(16) b, const char *__counted_by(16) q) { memset_pattern4(b, q, 16); memset_pattern8(b, q, 16); memset_pattern16(b, q, 16); memset_s(b, 16, 0, 16); }

//--- search.c
#define _GNU_SOURCE
#include <string.h>
static const char k[] = "abc";
void w(void) {
  char *p = strchrnul(k, 'b'); // expected-error {{incompatible}}
  char *q = strchr(k, 'b'); // expected-error {{incompatible}}
  (void)p; (void)q;
}

//--- vendor/vmem.h
typedef __SIZE_TYPE__ size_t;
void bzero(void *b, size_t n);
void bcopy(const void *s, void *d, size_t n);
int memcmp(const void *a, const void *b, size_t n);
void *memchr(const void *s, int c, size_t n);
char *strndup(const char *s, size_t n);

//--- vendor.c
#include <vmem.h>
int v(void) {
  char b[4], c[4] = {0};
  bzero(b, 8); // expected-error {{nothing says how much memory 'bzero'}}
  bcopy(c, b, 8); // expected-error {{nothing says how much memory 'bcopy'}}
  return memcmp(b, c, 8) + // expected-error {{nothing says how much memory 'memcmp'}}
         (memchr(b, 0, 8) != 0); // expected-error {{nothing says how much memory 'memchr'}}
}
char *v2(void) {
  char b[4] = {0};
  return strndup(b, 8); // expected-error {{nothing says how much memory 'strndup'}}
}

//--- empty/libc.txt
//--- absent.c
// expected-no-diagnostics
#if __has_include(<string.h>)
#include <string.h>
#endif
#if __has_include(<strings.h>)
#include <strings.h>
#endif
#if __has_include(<_strings.h>)
#include <_strings.h>
#endif
int none(void) { return 0; }

//--- pedantic.c
// expected-no-diagnostics
#include <_strings.h>
#include <string.h>
#include <strings.h>
int one(void) { return 1; }
