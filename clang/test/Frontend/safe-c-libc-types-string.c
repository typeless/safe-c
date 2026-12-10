// The compiler's types files for <string.h> and <strings.h> describe the C
// library's string functions: on a libc that annotates nothing (glibc, musl,
// picolibc) a returned string is terminated and a buffer is as long as its
// count; on Apple's, whose own declarations write '__unsafe_indexable' where
// safec.h does not, the restatements spell what Apple's do. A function the libc
// does not declare is restated to nothing, though safec.h declares it. A
// pointer argument C and POSIX require may not be null, while strtok's and
// strtok_r's string may be, and strlcpy's, strlcat's and strxfrm's destination
// may be with a size of 0, and a search's or a copy's result (strcasestr,
// strnstr, memmem, index, rindex) may be null; a staged Apple declaration is
// pinned on the Apple fake.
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
// RUN: %clang -fsafe-c -mllvm -safe-c-ownership=false --target=aarch64-linux-gnu -nostdlibinc -isystem %t/full -Wno-nonnull -fsyntax-only -Xclang -verify -Xclang -verify-ignore-unexpected=note %t/nonnull.c
// RUN: %clang -fsafe-c --target=aarch64-linux-gnu -nostdlibinc -isystem %t/full -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=FULL
// RUN: %clang -fsafe-c --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=STAGED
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
// FULL: FunctionDecl {{.*}} prev {{.*}}safe-c-libc{{/|\\}}strings.h{{.*}} bcopy 'void (const void *__single __sized_by(n) _Nonnull, void *__single __sized_by(n) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} bzero 'void (void *__single __sized_by(n) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} index 'char *__single __terminated_by(0) _Nullable (const char *__single __terminated_by(0) _Nonnull, int)'
// FULL: FunctionDecl {{.*}} prev {{.*}} rindex 'char *__single __terminated_by(0) _Nullable (const char *__single __terminated_by(0) _Nonnull, int)'
// FULL: FunctionDecl {{.*}} prev {{.*}} ffs 'int (int)'
// FULL: FunctionDecl {{.*}} prev {{.*}}safe-c-libc{{/|\\}}string.h{{.*}} memcpy 'void *__single __sized_by(n)(void *__single __sized_by(n) _Nonnull, const void *__single __sized_by(n) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} memmove 'void *__single __sized_by(n)(void *__single __sized_by(n) _Nonnull, const void *__single __sized_by(n) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} memset 'void *__single __sized_by(n)(void *__single __sized_by(n) _Nonnull, int, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} memcmp 'int (const void *__single __sized_by(n) _Nonnull, const void *__single __sized_by(n) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} memchr 'void *__single _Nullable (const void *__single __sized_by(n) _Nonnull, int, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} memset_pattern4 'void (void *__single __sized_by(n) _Nonnull, const void *__single __sized_by(4) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} memset_pattern8 'void (void *__single __sized_by(n) _Nonnull, const void *__single __sized_by(8) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} memset_pattern16 'void (void *__single __sized_by(n) _Nonnull, const void *__single __sized_by(16) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} memset_s 'int (void *__single __sized_by(smax) _Nonnull, size_t, int, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strlen 'size_t (const char *__single __terminated_by(0) _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strnlen 'size_t (const char *__single __counted_by(n) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strcmp 'int (const char *__single __terminated_by(0) _Nonnull, const char *__single __terminated_by(0) _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strcoll 'int (const char *__single __terminated_by(0) _Nonnull, const char *__single __terminated_by(0) _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strchr 'char *__single __terminated_by(0) _Nullable (const char *__single __terminated_by(0) _Nonnull, int)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strrchr 'char *__single __terminated_by(0) _Nullable (const char *__single __terminated_by(0) _Nonnull, int)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strchrnul 'char *__single __terminated_by(0)(const char *__single __terminated_by(0) _Nonnull, int)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strstr 'char *__single __terminated_by(0) _Nullable (const char *__single __terminated_by(0) _Nonnull, const char *__single __terminated_by(0) _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strcasestr 'char *__single __terminated_by(0) _Nullable (const char *__single __terminated_by(0) _Nonnull, const char *__single __terminated_by(0) _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strnstr 'char *__single __terminated_by(0) _Nullable (const char *__single __counted_by(n) _Nonnull, const char *__single __terminated_by(0) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strpbrk 'char *__single __terminated_by(0) _Nullable (const char *__single __terminated_by(0) _Nonnull, const char *__single __terminated_by(0) _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strspn 'size_t (const char *__single __terminated_by(0) _Nonnull, const char *__single __terminated_by(0) _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strcspn 'size_t (const char *__single __terminated_by(0) _Nonnull, const char *__single __terminated_by(0) _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strdup 'char *__single __terminated_by(0) _Nullable (const char *__single __terminated_by(0) _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strndup 'char *__single __terminated_by(0) _Nullable (const char *__single __counted_by(n) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strncpy 'char *__single __counted_by(n)(char *__single __counted_by(n) _Nonnull, const char *__unsafe_indexable _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strncat 'char *__single __terminated_by(0)(char *__unsafe_indexable _Nonnull, const char *__single __counted_by(n) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strlcpy 'size_t (char *__single __counted_by(n), const char *__single __terminated_by(0) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strlcat 'size_t (char *__single __counted_by(n), const char *__single __terminated_by(0) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strxfrm 'size_t (char *__single __counted_by(n), const char *__single __terminated_by(0) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strerror 'char *__single __terminated_by(0)(int)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strsignal 'char *__single __terminated_by(0) _Nullable (int)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strtok 'char *__single __terminated_by(0) _Nullable (char *__single __terminated_by(0) _Nullable, const char *__single __terminated_by(0) _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strtok_r 'char *__single __terminated_by(0) _Nullable (char *__single __terminated_by(0) _Nullable, const char *__single __terminated_by(0) _Nonnull, char *__single __terminated_by(0)*__single _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strsep 'char *__single __terminated_by(0) _Nullable (char *__single __terminated_by(0)*__single _Nonnull, const char *__single __terminated_by(0) _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strcpy 'char *__single(char *__single _Nonnull, const char *__single __terminated_by(0) _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strcat 'char *__single(char *__single _Nonnull, const char *__single __terminated_by(0) _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strncmp 'int (const char *__single __terminated_by(0) _Nonnull, const char *__single __terminated_by(0) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} memmem 'void *__single _Nullable (const void *__single __sized_by(n) _Nonnull, size_t, const void *__single __sized_by(m) _Nonnull, size_t)'
// STAGED: FunctionDecl {{.*}} prev {{.*}}safe-c-libc{{/|\\}}_strings.h{{.*}} bcopy 'void (const void *__single __sized_by(n) _Nonnull, void *__single __sized_by(n) _Nonnull, size_t)'
// STAGED: FunctionDecl {{.*}} prev {{.*}} bzero 'void (void *__single __sized_by(n) _Nonnull, size_t)'
// STAGED: FunctionDecl {{.*}} prev {{.*}} index 'char *__single __terminated_by(0) _Nullable (const char *__single __terminated_by(0) _Nonnull, int)'
// STAGED: FunctionDecl {{.*}} prev {{.*}} rindex 'char *__single __terminated_by(0) _Nullable (const char *__single __terminated_by(0) _Nonnull, int)'
// STAGED: FunctionDecl {{.*}} prev {{.*}}safe-c-libc{{/|\\}}string.h{{.*}} memcpy 'void *__single __sized_by(n)(void *__single __sized_by(n) _Nonnull, const void *__single __sized_by(n) _Nonnull, size_t)'
// STAGED: FunctionDecl {{.*}} prev {{.*}} memset_pattern4 'void (void *__single __sized_by(n) _Nonnull, const void *__single __sized_by(4) _Nonnull, size_t)'
// STAGED: FunctionDecl {{.*}} prev {{.*}} memset_pattern8 'void (void *__single __sized_by(n) _Nonnull, const void *__single __sized_by(8) _Nonnull, size_t)'
// STAGED: FunctionDecl {{.*}} prev {{.*}} memset_pattern16 'void (void *__single __sized_by(n) _Nonnull, const void *__single __sized_by(16) _Nonnull, size_t)'
// STAGED: FunctionDecl {{.*}} prev {{.*}} strlen 'size_t (const char *__single __terminated_by(0) _Nonnull)'
// STAGED: FunctionDecl {{.*}} prev {{.*}} strcasestr 'char *__single __terminated_by(0) _Nullable (const char *__single __terminated_by(0) _Nonnull, const char *__single __terminated_by(0) _Nonnull)'
// STAGED: FunctionDecl {{.*}} prev {{.*}} strpbrk 'char *__single __terminated_by(0) _Nullable (const char *__single __terminated_by(0) _Nonnull, const char *__single __terminated_by(0) _Nonnull)'
// STAGED: FunctionDecl {{.*}} prev {{.*}} strsignal 'char *__single __terminated_by(0) _Nullable (int)'
// STAGED: FunctionDecl {{.*}} prev {{.*}} strcpy 'char *__single __terminated_by(0)(char *__unsafe_indexable _Nonnull, const char *__single __terminated_by(0) _Nonnull)'
// STAGED: FunctionDecl {{.*}} prev {{.*}} strcat 'char *__single __terminated_by(0)(char *__unsafe_indexable _Nonnull, const char *__single __terminated_by(0) _Nonnull)'
// STAGED: FunctionDecl {{.*}} prev {{.*}} strncmp 'int (const char *__unsafe_indexable _Nonnull, const char *__unsafe_indexable _Nonnull, size_t)'
// STAGED: FunctionDecl {{.*}} prev {{.*}} memmem 'void *__unsafe_indexable _Nullable (const void *__single __sized_by(n) _Nonnull, size_t, const void *__single __sized_by(m) _Nonnull, size_t)'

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
void *__unsafe_indexable memmem(const void *__sized_by(n) big, size_t n, const void *__sized_by(m) little, size_t m);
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
void bcopy(const void *__sized_by(n) s, void *__sized_by(n) d, size_t n);
void bzero(void *__sized_by(n) b, size_t n);
char *__null_terminated index(const char *s, int c);
char *__null_terminated rindex(const char *s, int c);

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
  return (m ? (int)strlen(m) : 0) + (p != 0) + (g != 0) + (i != 0) + b[0];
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

//--- full/string.h
typedef __SIZE_TYPE__ size_t;
void *memcpy(void *, const void *, size_t);
void *memmove(void *, const void *, size_t);
void *memset(void *, int, size_t);
int memcmp(const void *, const void *, size_t);
void *memchr(const void *, int, size_t);
void memset_pattern4(void *, const void *, size_t);
void memset_pattern8(void *, const void *, size_t);
void memset_pattern16(void *, const void *, size_t);
int memset_s(void *, size_t, int, size_t);
size_t strlen(const char *);
size_t strnlen(const char *, size_t);
int strcmp(const char *, const char *);
int strcoll(const char *, const char *);
char *strchr(const char *, int);
char *strrchr(const char *, int);
char *strchrnul(const char *, int);
char *strstr(const char *, const char *);
char *strcasestr(const char *, const char *);
char *strnstr(const char *, const char *, size_t);
char *strpbrk(const char *, const char *);
size_t strspn(const char *, const char *);
size_t strcspn(const char *, const char *);
char *strdup(const char *);
char *strndup(const char *, size_t);
char *strncpy(char *, const char *, size_t);
char *strncat(char *, const char *, size_t);
size_t strlcpy(char *, const char *, size_t);
size_t strlcat(char *, const char *, size_t);
size_t strxfrm(char *, const char *, size_t);
char *strerror(int);
char *strsignal(int);
char *strtok(char *, const char *);
char *strtok_r(char *, const char *, char **);
char *strsep(char **, const char *);
char *strcpy(char *, const char *);
char *strcat(char *, const char *);
int strncmp(const char *, const char *, size_t);
void *memmem(const void *, size_t, const void *, size_t);
#include <strings.h>

//--- full/strings.h
typedef __SIZE_TYPE__ size_t;
void bcopy(const void *, void *, size_t);
void bzero(void *, size_t);
char *index(const char *, int);
char *rindex(const char *, int);
int ffs(int);

//--- all.c
#include <string.h>

//--- nonnull.c
#include <string.h>
void need(const void *_Nonnull p);
void needs(const char *__null_terminated _Nonnull p);
void f(const char *__null_terminated s, char *__counted_by(8) b) {
  (void)strlcpy(0, s, 0);
  (void)strlcat(0, s, 0);
  (void)strchrnul(0, 'a'); // expected-error {{nonnull parameter 's'}}
  (void)strcasestr(0, s); // expected-error {{nonnull parameter 'big'}}
  (void)strnstr(b, 0, 8); // expected-error {{nonnull parameter 'little'}}
  (void)strnlen(0, 0); // expected-error {{nonnull parameter 's'}}
  (void)strlcpy(b, 0, 8); // expected-error {{nonnull parameter 's'}}
  (void)strlcat(b, 0, 8); // expected-error {{nonnull parameter 's'}}
  (void)index(0, 'a'); // expected-error {{nonnull parameter 's'}}
  bcopy(0, b, 0); // expected-error {{nonnull parameter 's'}}
  needs(strcasestr(s, "a")); // expected-error {{nullable}}
  needs(strnstr(b, "a", 8)); // expected-error {{nullable}}
  need(memmem(b, 8, "a", 1)); // expected-error {{nullable}}
  needs(index(s, 'a')); // expected-error {{nullable}}
  needs(rindex(s, 'a')); // expected-error {{nullable}}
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
