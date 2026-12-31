// The compiler's types file for <stdlib.h> describes the C library's stdlib
// functions: a buffer is as long as its count, a string or a returned
// conversion is terminated, and seed48's state is three elements. realloc and
// free accept a null pointer. free is restated once in safe-c-free.h, which
// <stdlib.h> includes and picolibc's <string.h> includes where picolibc
// declares free, so free is described whichever header comes first. Apple's
// realpath buffer takes Apple's own bound, which depends on whether PATH_MAX
// was defined first; Apple's BSD functions are restated under Apple's
// condition, its pre-UNIX03 forms where Apple declares them, and picolibc's
// qsort_r in the order its mode selects. A function the libc declares in
// <unistd.h> (Apple's mkdtemp, glibc's daemon) is not restated by <stdlib.h>. A
// pointer C and POSIX require is not null; system's command, the strto
// functions' end, wcstombs's and mbstowcs's destination, realpath's buffer,
// qsort_r's context, sradixsort's table and the pointer realloc, reallocf,
// cfree and free release may be null, and realpath's and mkdtemp's results may
// be.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/full -fsyntax-only -Xclang -verify -Xclang -verify-ignore-unexpected=note %t/t.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/full -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=FULL
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/full -fsyntax-only -Xclang -verify %t/null.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/full -fsyntax-only -Xclang -ast-dump -Xclang -ast-dump-filter=daemon %t/daemon.c | FileCheck %s --check-prefix=DAEMON --implicit-check-not='safe-c-libc{{/|\\}}'
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/pico -fsyntax-only -Xclang -ast-dump -Xclang -ast-dump-filter=qsort_r %t/qsort-r.c | FileCheck %s --check-prefix=PICO-BSD
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/pico -D_GNU_SOURCE -fsyntax-only -Xclang -ast-dump -Xclang -ast-dump-filter=qsort_r %t/qsort-r.c | FileCheck %s --check-prefix=PICO-GNU
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/pico -fsyntax-only -Xclang -ast-dump -Xclang -ast-dump-filter=free %t/string-only.c | FileCheck %s --check-prefix=PICO-FREE
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/pico -fsyntax-only -Xclang -ast-dump -Xclang -ast-dump-filter=free %t/string-stdlib.c | FileCheck %s --check-prefix=PICO-FREE
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/pico -fsyntax-only -Xclang -ast-dump -Xclang -ast-dump-filter=free %t/stdlib-string.c | FileCheck %s --check-prefix=PICO-FREE
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/pico -D_POSIX_C_SOURCE=1 -fsyntax-only -Xclang -ast-dump -Xclang -ast-dump-filter=free %t/string-stdlib.c | FileCheck %s --check-prefix=PICO-FREE
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=APPLE
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -D_POSIX_C_SOURCE=200809L -fsyntax-only -Xclang -ast-dump -Xclang -ast-dump-filter=realpath %t/all.c | FileCheck %s --check-prefix=APPLE-STRICT
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -D__DARWIN_UNIX03=0 -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=APPLE-OLD
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -fsyntax-only -Xclang -ast-dump -Xclang -ast-dump-filter=mkdtemp %t/mkdtemp.c | FileCheck %s --check-prefix=APPLE-MKDTEMP --implicit-check-not='safe-c-libc{{/|\\}}'
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -pedantic -Werror -fsyntax-only -Xclang -verify %t/pedantic.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/empty -fsyntax-only -Xclang -verify %t/absent.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false --target=aarch64-linux-gnu -nostdlibinc -isystem %t/full -Wno-nonnull -fsyntax-only -Xclang -verify -Xclang -verify-ignore-unexpected=note %t/nonnull.c

// FULL: FunctionDecl {{.*}} prev {{.*}}safe-c-libc{{/|\\}}safe-c-free.h{{.*}} free 'void (void *__unsafe_indexable _Nullable)'
// FULL: FunctionDecl {{.*}} prev {{.*}}safe-c-libc{{/|\\}}stdlib.h{{.*}} malloc 'void *__single __sized_by_or_null(size) _Nullable (size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} calloc 'void *__single __sized_by_or_null(count * size) _Nullable (size_t, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} realloc 'void *__single __sized_by_or_null(size) _Nullable (void *__unsafe_indexable _Nullable, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} aligned_alloc 'void *__single __sized_by_or_null(size) _Nullable (size_t, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} abort 'void (void) __attribute__((noreturn))'
// FULL: FunctionDecl {{.*}} prev {{.*}} exit 'void (int) __attribute__((noreturn))'
// FULL: FunctionDecl {{.*}} prev {{.*}} _Exit 'void (int) __attribute__((noreturn))'
// FULL: FunctionDecl {{.*}} prev {{.*}} atexit 'int (void (*__single _Nonnull)(void))'
// FULL: FunctionDecl {{.*}} prev {{.*}} getenv 'char *__single __terminated_by(0) _Nullable (const char *__single __terminated_by(0) _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} system 'int (const char *__single __terminated_by(0) _Nullable)'
// FULL: FunctionDecl {{.*}} prev {{.*}} mkstemp 'int (char *__single __terminated_by(0) _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} getsubopt 'int (char *__single __terminated_by(0)*__single _Nonnull, char *__single __terminated_by(0)const *__single __terminated_by(0) _Nonnull, char *__single __terminated_by(0) _Nullable *__single _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} posix_openpt 'int (int)'
// FULL: FunctionDecl {{.*}} prev {{.*}} abs 'int (int)'
// FULL: FunctionDecl {{.*}} prev {{.*}} labs 'long (long)'
// FULL: FunctionDecl {{.*}} prev {{.*}} llabs 'long long (long long)'
// FULL: FunctionDecl {{.*}} prev {{.*}} div 'div_t (int, int)'
// FULL: FunctionDecl {{.*}} prev {{.*}} ldiv 'ldiv_t (long, long)'
// FULL: FunctionDecl {{.*}} prev {{.*}} atof 'double (const char *__single __terminated_by(0) _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strtod 'double (const char *__single __terminated_by(0) _Nonnull, char *__single __terminated_by(0) _Nullable *__single _Nullable)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strtof 'float (const char *__single __terminated_by(0) _Nonnull, char *__single __terminated_by(0) _Nullable *__single _Nullable)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strtold 'long double (const char *__single __terminated_by(0) _Nonnull, char *__single __terminated_by(0) _Nullable *__single _Nullable)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strtol 'long (const char *__single __terminated_by(0) _Nonnull, char *__single __terminated_by(0) _Nullable *__single _Nullable, int)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strtoul 'unsigned long (const char *__single __terminated_by(0) _Nonnull, char *__single __terminated_by(0) _Nullable *__single _Nullable, int)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strtoll 'long long (const char *__single __terminated_by(0) _Nonnull, char *__single __terminated_by(0) _Nullable *__single _Nullable, int)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strtoull 'unsigned long long (const char *__single __terminated_by(0) _Nonnull, char *__single __terminated_by(0) _Nullable *__single _Nullable, int)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strtoq 'long long (const char *__single __terminated_by(0) _Nonnull, char *__single __terminated_by(0) _Nullable *__single _Nullable, int)'
// FULL: FunctionDecl {{.*}} prev {{.*}} a64l 'long (const char *__single __terminated_by(0) _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} l64a 'char *__single(long)'
// FULL: FunctionDecl {{.*}} prev {{.*}} ecvt 'char *__single __terminated_by(0)(double, int, int *__single _Nonnull, int *__single _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} fcvt 'char *__single __terminated_by(0)(double, int, int *__single _Nonnull, int *__single _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} qsort 'void (void *__single __sized_by(n * size) _Nonnull, size_t, size_t, int (*__single _Nonnull)(const void *__single, const void *__single))'
// FULL: FunctionDecl {{.*}} prev {{.*}} bsearch 'void *__single _Nullable (const void *__single _Nonnull, const void *__single __sized_by(n * size) _Nonnull, size_t, size_t, int (*__single _Nonnull)(const void *__single, const void *__single))'
// FULL: FunctionDecl {{.*}} prev {{.*}} mbstowcs 'size_t (wchar_t *__single __counted_by_or_null(n) _Nullable, const char *__single __terminated_by(0) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} wcstombs 'size_t (char *__single __sized_by_or_null(n) _Nullable, const wchar_t *__single __terminated_by(0) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} arc4random_buf 'void (void *__single __sized_by(n) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} getloadavg 'int (double *__single __counted_by(n) _Nonnull, int)'
// FULL: FunctionDecl {{.*}} prev {{.*}} rand_r 'int (unsigned int *__single _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} lcong48 'void (unsigned short *__single _Nonnull __counted_by(7))'
// FULL: FunctionDecl {{.*}} prev {{.*}} seed48 'unsigned short *__single __counted_by(3)(unsigned short *__single _Nonnull __counted_by(3))'
// FULL: FunctionDecl {{.*}} prev {{.*}} cfree 'void (void *__unsafe_indexable _Nullable)'
// FULL: FunctionDecl {{.*}} prev {{.*}} realpath 'char *__single __terminated_by(0) _Nullable (const char *__single __terminated_by(0) _Nonnull, char *__single _Nullable)'
// FULL: FunctionDecl {{.*}} prev {{.*}} reallocf 'void *__single __sized_by_or_null(size) _Nullable (void *__unsafe_indexable _Nullable, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} gcvt 'char *__single(double, int, char *__single _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} setstate 'char *__single _Nullable (char *__single _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} initstate 'char *__single _Nullable (unsigned int, char *__single __counted_by(size) _Nonnull, size_t)'
// FULL: FunctionDecl {{.*}} prev {{.*}} qsort_r 'void (void *__single __sized_by(n * size) _Nonnull, size_t, size_t, int (*__single _Nonnull)(const void *__single, const void *__single, void *__single), void *__single _Nullable)'
// FULL: FunctionDecl {{.*}} prev {{.*}} mkdtemp 'char *__single __terminated_by(0) _Nullable (char *__single __terminated_by(0) _Nonnull)'
// APPLE: FunctionDecl {{.*}} prev {{.*}}safe-c-libc{{/|\\}}safe-c-free.h{{.*}} free 'void (void *__unsafe_indexable _Nullable)'
// APPLE: FunctionDecl {{.*}} prev {{.*}}safe-c-libc{{/|\\}}stdlib.h{{.*}} malloc 'void *__single __sized_by_or_null(size) _Nullable (size_t)'
// APPLE: FunctionDecl {{.*}} prev {{.*}} realpath 'char *__single __terminated_by(0) _Nullable (const char *__single __terminated_by(0) _Nonnull, char *__single __counted_by_or_null(1024) _Nullable)'
// APPLE: FunctionDecl {{.*}} prev {{.*}} gcvt 'char *__single __terminated_by(0)(double, int, char *__unsafe_indexable _Nonnull)'
// APPLE: FunctionDecl {{.*}} prev {{.*}} setstate 'char *__unsafe_indexable _Nullable (const char *__unsafe_indexable _Nonnull)'
// APPLE: FunctionDecl {{.*}} prev {{.*}} initstate 'char *__unsafe_indexable _Nullable (unsigned int, char *__single __counted_by(size) _Nonnull, size_t)'
// APPLE: FunctionDecl {{.*}} prev {{.*}} reallocf 'void *__single __sized_by_or_null(size) _Nullable (void *__unsafe_indexable _Nullable, size_t)'
// APPLE: FunctionDecl {{.*}} prev {{.*}} qsort_r 'void (void *__single __sized_by(n * size) _Nonnull, size_t, size_t, void *__single _Nullable, int (*__single _Nonnull)(void *__single, const void *__single, const void *__single))'
// APPLE: FunctionDecl {{.*}} prev {{.*}} heapsort 'int (void *__single __sized_by(n * size) _Nonnull, size_t, size_t, int (*__single _Nonnull)(const void *__single, const void *__single))'
// APPLE: FunctionDecl {{.*}} prev {{.*}} mergesort 'int (void *__single __sized_by(n * size) _Nonnull, size_t, size_t, int (*__single _Nonnull)(const void *__single, const void *__single))'
// APPLE: FunctionDecl {{.*}} prev {{.*}} sradixsort 'int (const unsigned char *__unsafe_indexable*__single __counted_by(n) _Nonnull, int, const unsigned char *__single __counted_by_or_null(256) _Nullable, unsigned int)'
// APPLE: FunctionDecl {{.*}} prev {{.*}} daemon 'int (int, int)'
// APPLE: FunctionDecl {{.*}} prev {{.*}} devname 'char *__single __terminated_by(0) _Nullable (dev_t, mode_t)'
// APPLE: FunctionDecl {{.*}} prev {{.*}} devname_r 'char *__single __terminated_by(0) _Nullable (dev_t, mode_t, char *__single __counted_by(len) _Nonnull, int)'
// APPLE: FunctionDecl {{.*}} prev {{.*}} getbsize 'char *__single __terminated_by(0)(int *__single _Nonnull, long *__single _Nonnull)'
// APPLE: FunctionDecl {{.*}} prev {{.*}} getprogname 'const char *__single __terminated_by(0) _Nullable (void)'
// APPLE: FunctionDecl {{.*}} prev {{.*}} setprogname 'void (const char *__single __terminated_by(0) _Nonnull)'
// APPLE: FunctionDecl {{.*}} prev {{.*}} srandomdev 'void (void)'
// APPLE-OLD: FunctionDecl {{.*}} prev {{.*}}safe-c-libc{{/|\\}}safe-c-free.h{{.*}} free 'void (void *__unsafe_indexable _Nullable)'
// APPLE-OLD: FunctionDecl {{.*}} prev {{.*}} initstate 'char *__unsafe_indexable _Nullable (unsigned long, char *__single __counted_by(size) _Nonnull, long)'
// DAEMON: FunctionDecl {{.*}}full{{/|\\}}unistd.h{{.*}} daemon
// PICO-BSD: FunctionDecl {{.*}}safe-c-libc{{/|\\}}stdlib.h{{.*}} qsort_r 'void (void *__single __sized_by(n * size) _Nonnull, size_t, size_t, void *__single _Nullable, int (*__single _Nonnull)(void *__single, const void *__single, const void *__single))'
// PICO-GNU: FunctionDecl {{.*}}safe-c-libc{{/|\\}}stdlib.h{{.*}} qsort_r 'void (void *__single __sized_by(n * size) _Nonnull, size_t, size_t, int (*__single _Nonnull)(const void *__single, const void *__single, void *__single), void *__single _Nullable)'
// PICO-FREE: FunctionDecl {{.*}}safe-c-libc{{/|\\}}safe-c-free.h{{.*}} free 'void (void *__unsafe_indexable _Nullable)'
// PICO-FREE-NOT: safe-c-libc{{/|\\}}
// APPLE-STRICT: FunctionDecl {{.*}}safe-c-libc{{/|\\}}stdlib.h{{.*}} realpath 'char *__single __terminated_by(0) _Nullable (const char *__single __terminated_by(0) _Nonnull, char *__unsafe_indexable _Nullable)'
// APPLE-MKDTEMP: FunctionDecl {{.*}}apple{{/|\\}}unistd.h{{.*}} mkdtemp

//--- full/stdlib.h
typedef __SIZE_TYPE__ size_t;
typedef __WCHAR_TYPE__ wchar_t;
typedef struct { int quot, rem; } div_t;
typedef struct { long quot, rem; } ldiv_t;
void *malloc(size_t);
void *calloc(size_t, size_t);
void *realloc(void *, size_t);
void *aligned_alloc(size_t, size_t);
void free(void *);
void abort(void);
void exit(int);
void _Exit(int);
int atexit(void (*)(void));
char *getenv(const char *);
int system(const char *);
int mkstemp(char *);
int getsubopt(char **, char *const *, char **);
int posix_openpt(int);
int abs(int);
long labs(long);
long long llabs(long long);
div_t div(int, int);
ldiv_t ldiv(long, long);
double atof(const char *);
double strtod(const char *, char **);
float strtof(const char *, char **);
long double strtold(const char *, char **);
long strtol(const char *, char **, int);
unsigned long strtoul(const char *, char **, int);
long long strtoll(const char *, char **, int);
unsigned long long strtoull(const char *, char **, int);
long long strtoq(const char *, char **, int);
long a64l(const char *);
char *l64a(long);
char *ecvt(double, int, int *, int *);
char *fcvt(double, int, int *, int *);
void qsort(void *, size_t, size_t, int (*)(const void *, const void *));
void *bsearch(const void *, const void *, size_t, size_t,
              int (*)(const void *, const void *));
size_t mbstowcs(wchar_t *, const char *, size_t);
size_t wcstombs(char *__restrict __s, const wchar_t *__restrict __pwcs, size_t __n);
void arc4random_buf(void *, size_t);
int getloadavg(double *, int);
int rand_r(unsigned *);
void lcong48(unsigned short[7]);
unsigned short *seed48(unsigned short[3]);
void cfree(void *);
char *realpath(const char *, char *);
void *reallocf(void *, size_t);
char *gcvt(double, int, char *);
char *setstate(char *);
char *initstate(unsigned, char *, size_t);
void setkey(const char *);
void qsort_r(void *, size_t, size_t, int (*)(const void *, const void *, void *),
             void *);
char *mkdtemp(char *);

//--- full/unistd.h
int daemon(int, int);

//--- pico/stdlib.h
#define __PICOLIBC__ 1
#ifdef _GNU_SOURCE
#define __GNU_VISIBLE 1
#else
#define __GNU_VISIBLE 0
#endif
#define __BSD_VISIBLE 1
typedef __SIZE_TYPE__ size_t;
typedef __WCHAR_TYPE__ wchar_t;
typedef struct { int quot, rem; } div_t;
typedef struct { long quot, rem; } ldiv_t;
void free(void *);
#if __GNU_VISIBLE
void qsort_r(void *, size_t, size_t, int (*)(const void *, const void *, void *),
             void *);
#elif __BSD_VISIBLE
void qsort_r(void *, size_t, size_t, void *,
             int (*)(void *, const void *, const void *))
    __asm__("__bsd_qsort_r");
#endif

//--- pico/string.h
#define __PICOLIBC__ 1
#ifdef _POSIX_C_SOURCE
#define __MISC_VISIBLE 0
#define __POSIX_VISIBLE _POSIX_C_SOURCE
#else
#define __MISC_VISIBLE 1
#define __POSIX_VISIBLE 200809
#endif
#define __XSI_VISIBLE 0
typedef __SIZE_TYPE__ size_t;
#if __MISC_VISIBLE || __POSIX_VISIBLE >= 200809 || __XSI_VISIBLE >= 4
void free(void *);
#endif

//--- apple/stdlib.h
#include <_stdlib.h>

//--- apple/_stdlib.h
#ifndef __DARWIN_UNIX03
#define __DARWIN_UNIX03 1
#endif
#ifdef _POSIX_C_SOURCE
#define _LIBC_COUNT__PATH_MAX __unsafe_indexable
#else
#define PATH_MAX 1024
#define _LIBC_COUNT__PATH_MAX __counted_by_or_null(PATH_MAX)
#endif
typedef __SIZE_TYPE__ size_t;
typedef __WCHAR_TYPE__ wchar_t;
typedef struct { int quot, rem; } div_t;
typedef struct { long quot, rem; } ldiv_t;
void *__sized_by_or_null(size) malloc(size_t size);
void free(void *__unsafe_indexable);
char *__null_terminated realpath(const char *,
                                 char *_LIBC_COUNT__PATH_MAX);
char *__null_terminated gcvt(double, int, char *__unsafe_indexable);
char *__unsafe_indexable setstate(const char *__unsafe_indexable);
#if __DARWIN_UNIX03
char *__unsafe_indexable initstate(unsigned, char *__counted_by(size),
                                   size_t size);
void setkey(const char *);
#else
char *__unsafe_indexable initstate(unsigned long, char *__counted_by(size),
                                   long size);
int setkey(const char *);
#endif
#if !defined(_ANSI_SOURCE) &&                                                 \
    (!defined(_POSIX_C_SOURCE) || defined(_DARWIN_C_SOURCE))
typedef int dev_t;
typedef unsigned short mode_t;
void *__sized_by_or_null(size) reallocf(void *__unsafe_indexable,
                                        size_t size);
void qsort_r(void *__sized_by(n * w), size_t n, size_t w, void *,
             int (*_Nonnull)(void *, const void *, const void *));
int heapsort(void *__sized_by(n * w), size_t n, size_t w,
             int (*_Nonnull)(const void *, const void *));
int mergesort(void *__sized_by(n * w), size_t n, size_t w,
              int (*_Nonnull)(const void *, const void *));
int sradixsort(const unsigned char *__unsafe_indexable *__counted_by(n), int n,
               const unsigned char *__counted_by_or_null(256), unsigned);
int daemon(int, int);
char *__null_terminated devname(dev_t, mode_t);
char *__null_terminated devname_r(dev_t, mode_t, char *__counted_by(len),
                                  int len);
char *__null_terminated getbsize(int *, long *);
const char *__null_terminated getprogname(void);
void setprogname(const char *);
void srandomdev(void);
#endif

//--- apple/unistd.h
char *mkdtemp(char *);

//--- t.c
#include <stdlib.h>
void f(void) {
  double loads[3];
  getloadavg(loads, 4); // expected-error {{always fails}}
  char b[4];
  arc4random_buf(b, 8); // expected-error {{always fails}}
  int point, sign;
  const char *__null_terminated digits = ecvt(1.0, 3, &point, &sign);
  unsigned short state[3] = {1, 2, 3};
  unsigned short *next = seed48(state);
  unsigned short last = next[2];
  (void)digits;
  (void)last;
}

//--- null.c
// expected-no-diagnostics
#include <stdlib.h>
void *_Owned _Nullable grow(void *_Owned _Nullable p) {
  void *_Owned _Nullable q = realloc(0, 8);
  free(q);
  free(0);
  void *_Owned _Nullable more = realloc(p, 16);
  if (!more)
    free(p);
  return more;
}

//--- nonnull.c
#include <stdlib.h>
void needs(const char *__null_terminated _Nonnull p);
int cmp(const void *a, const void *b);
void f(const char *__null_terminated s, char *__null_terminated t,
       char *__counted_by(8) st) {
  int sign = 0;
  (void)system(0);
  (void)strtol(s, 0, 10);
  (void)mbstowcs(0, s, 0);
  (void)wcstombs(0, L"a", 0);
  (void)realpath(s, 0);
  (void)a64l(0); // expected-error {{nonnull parameter 's'}}
  (void)strtoq(0, 0, 10); // expected-error {{nonnull parameter 's'}}
  (void)ecvt(1.0, 3, 0, &sign); // expected-error {{nonnull parameter 'point'}}
  (void)fcvt(1.0, 3, &sign, 0); // expected-error {{nonnull parameter 'sign'}}
  qsort(0, 0, 1, cmp); // expected-error {{nonnull parameter 'base'}}
  (void)bsearch(0, st, 8, 1, cmp); // expected-error {{nonnull parameter 'key'}}
  (void)rand_r(0); // expected-error {{nonnull parameter 'seed'}}
  (void)setstate(0); // expected-error {{nonnull parameter 'state'}}
  (void)gcvt(1.0, 3, 0); // expected-error {{nonnull parameter 'buf'}}
  (void)mkdtemp(0); // expected-error {{nonnull parameter 't'}}
  (void)realpath(0, 0); // expected-error {{nonnull parameter 'path'}}
  (void)getsubopt(0, 0, 0); // expected-error 3 {{nonnull parameter}}
  needs(realpath(s, 0)); // expected-error {{nullable}}
  needs(mkdtemp(t)); // expected-error {{nullable}}
}

//--- all.c
#include <stdlib.h>

//--- daemon.c
#include <unistd.h>
#include <stdlib.h>

//--- qsort-r.c
#include <stdlib.h>

//--- string-only.c
#include <string.h>

//--- string-stdlib.c
#include <string.h>
#include <stdlib.h>

//--- stdlib-string.c
#include <stdlib.h>
#include <string.h>

//--- mkdtemp.c
#include <unistd.h>
#include <stdlib.h>

//--- pedantic.c
// expected-no-diagnostics
#include <stdlib.h>
int one(void) { return 1; }

//--- empty/libc.txt

//--- absent.c
// expected-no-diagnostics
#include <stdlib.h>
int one(void) { return 1; }
