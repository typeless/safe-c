// The compiler's types file for <time.h> describes the C library's time
// functions: strftime's buffer is as long as its size, a format or a parsed
// string is terminated, time's result pointer and nanosleep's remainder may be
// null and every other pointer argument may not, gmtime_r's, localtime_r's and
// strptime's results may be null, and so may struct tm's zone name, which is
// terminated. A function is restated where the libc declares it: under Apple's,
// glibc's, picolibc's or musl's own condition, so a strict mode gains no
// declaration.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/full -D_GNU_SOURCE -fsyntax-only -Xclang -verify -Xclang -verify-ignore-unexpected=note %t/t.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/full -D_GNU_SOURCE -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefixes=ZONE,FULL
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/full -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=BASE --implicit-check-not=gmtime_r --implicit-check-not=localtime_r --implicit-check-not=tzset --implicit-check-not=nanosleep --implicit-check-not=clock_gettime --implicit-check-not=strptime --implicit-check-not=timegm
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/full -D_XOPEN_SOURCE=700 -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=MUSL-XOPEN --implicit-check-not=timegm
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/full -D_POSIX_C_SOURCE=200809L -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=MUSL-POSIX --implicit-check-not=strptime --implicit-check-not=timegm
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/full -D_POSIX_SOURCE -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=MUSL-POSIX --implicit-check-not=strptime --implicit-check-not=timegm
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/full -D_BSD_SOURCE -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=MUSL-BSD
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/glibc -D__USE_POSIX -D__USE_XOPEN -D__USE_MISC -D__USE_POSIX199309 -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefixes=ZONE,FULL
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/glibc -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=BASE --implicit-check-not=gmtime_r --implicit-check-not=localtime_r --implicit-check-not=tzset --implicit-check-not=nanosleep --implicit-check-not=clock_gettime --implicit-check-not=strptime --implicit-check-not=timegm
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/glibc -D__GLIBC_USE_ISOC2X=1 -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=GLIBC-C2X --implicit-check-not=tzset --implicit-check-not=nanosleep --implicit-check-not=clock_gettime --implicit-check-not=strptime
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/glibc -D__USE_POSIX -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=GLIBC-POSIX --implicit-check-not=nanosleep --implicit-check-not=clock_gettime --implicit-check-not=strptime --implicit-check-not=timegm
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/pico -D__BSD_VISIBLE=1 -D__XSI_VISIBLE=1 -D__POSIX_VISIBLE=1 -D_POSIX_TIMERS -D__TM_GMTOFF=__tm_gmtoff -D__TM_ZONE=__tm_zone -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefixes=ZONE,FULL
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/pico -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=PICO-BASE --implicit-check-not=tzset --implicit-check-not=nanosleep --implicit-check-not=clock_gettime --implicit-check-not=strptime --implicit-check-not=timegm
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/pico -D__SVID_VISIBLE=1 -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=PICO-SVID --implicit-check-not=tzset --implicit-check-not=nanosleep --implicit-check-not=clock_gettime --implicit-check-not=strptime
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/pico -D__GNU_VISIBLE=1 -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=PICO-SVID --implicit-check-not=tzset --implicit-check-not=nanosleep --implicit-check-not=clock_gettime --implicit-check-not=strptime
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/pico -D__TM_ZONE=__tm_zone -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=PICO-ZONE --implicit-check-not=GMTOFF --implicit-check-not=gmtoff
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/full -D_GNU_SOURCE -fsyntax-only -Wno-nonnull -Xclang -verify -Xclang -verify-ignore-unexpected=note %t/null.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/glibc -D__USE_POSIX -D__USE_XOPEN -D__USE_MISC -D__USE_POSIX199309 -fsyntax-only -Wno-nonnull -Xclang -verify -Xclang -verify-ignore-unexpected=note %t/null.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/pico -D__XSI_VISIBLE=1 -D_POSIX_TIMERS -D__TM_ZONE=tm_zone -fsyntax-only -Wno-nonnull -Xclang -verify -Xclang -verify-ignore-unexpected=note %t/null.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -fsyntax-only -Wno-nonnull -Xclang -verify -Xclang -verify-ignore-unexpected=note %t/null.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefixes=APPLE-ZONE,FULL
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -D_ANSI_SOURCE -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=APPLE-ANSI --implicit-check-not=tzset --implicit-check-not=nanosleep --implicit-check-not=clock_gettime --implicit-check-not=timegm
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -D_POSIX_C_SOURCE=200809L -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=APPLE-POSIX --implicit-check-not=timegm
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -D_POSIX_C_SOURCE=1 -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=APPLE-POSIX1 --implicit-check-not=timegm --implicit-check-not=clock_gettime
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -D_POSIX_C_SOURCE=200809L -D_DARWIN_C_SOURCE -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefixes=APPLE-ZONE,FULL
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -D_DARWIN_FEATURE_CLOCK_GETTIME=1 -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefixes=APPLE-ZONE,FULL
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -D_DARWIN_FEATURE_CLOCK_GETTIME=0 -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=APPLE-NOCLOCK --implicit-check-not=clock_gettime
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -pedantic -Werror -fsyntax-only -Xclang -verify %t/pedantic.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/empty -fsyntax-only -Xclang -verify %t/absent.c

// ZONE: FieldDecl {{.*}}tm_zone 'const char *__single __terminated_by(0) _Nullable {{\[\[}}clang::annotate_type(...)]]'
// APPLE-ZONE: FieldDecl {{.*}}tm_zone 'char *__single __terminated_by(0) _Nullable {{\[\[}}clang::annotate_type(...)]]'
// FULL: FunctionDecl {{.*}} prev {{.*}}safe-c-libc{{/|\\}}time.h{{.*}} time 'time_t (time_t *__single _Nullable)'
// FULL: FunctionDecl {{.*}} prev {{.*}} mktime 'time_t (struct tm *__single _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strftime 'size_t (char *__single __counted_by(maxsize) _Nonnull, size_t, const char *__single __terminated_by(0) _Nonnull, const struct tm *__single _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} gmtime_r 'struct tm *__single _Nullable (const time_t *__single _Nonnull, struct tm *__single _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} localtime_r 'struct tm *__single _Nullable (const time_t *__single _Nonnull, struct tm *__single _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} strptime 'char *__single __terminated_by(0) _Nullable (const char *__single __terminated_by(0) _Nonnull, const char *__single __terminated_by(0) _Nonnull, struct tm *__single _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} tzset 'void (void)'
// FULL: FunctionDecl {{.*}} prev {{.*}} timegm 'time_t (struct tm *__single _Nonnull)'
// FULL: FunctionDecl {{.*}} prev {{.*}} nanosleep 'int (const struct timespec *__single _Nonnull, struct timespec *__single _Nullable)'
// FULL: FunctionDecl {{.*}} prev {{.*}} clock_gettime 'int (clockid_t, struct timespec *__single _Nonnull)'

// BASE: FieldDecl {{.*}} __tm_zone 'const char *__single __terminated_by(0) _Nullable {{\[\[}}clang::annotate_type(...)]]'
// BASE: FunctionDecl {{.*}} prev {{.*}}safe-c-libc{{/|\\}}time.h{{.*}} time '
// BASE: FunctionDecl {{.*}} prev {{.*}} mktime '
// BASE: FunctionDecl {{.*}} prev {{.*}} strftime '

// MUSL-XOPEN: FunctionDecl {{.*}} prev {{.*}} gmtime_r '
// MUSL-XOPEN: FunctionDecl {{.*}} prev {{.*}} localtime_r '
// MUSL-XOPEN: FunctionDecl {{.*}} prev {{.*}} strptime '
// MUSL-XOPEN: FunctionDecl {{.*}} prev {{.*}} tzset '
// MUSL-XOPEN: FunctionDecl {{.*}} prev {{.*}} nanosleep '
// MUSL-XOPEN: FunctionDecl {{.*}} prev {{.*}} clock_gettime '

// MUSL-POSIX: FunctionDecl {{.*}} prev {{.*}} gmtime_r '
// MUSL-POSIX: FunctionDecl {{.*}} prev {{.*}} localtime_r '
// MUSL-POSIX: FunctionDecl {{.*}} prev {{.*}} tzset '
// MUSL-POSIX: FunctionDecl {{.*}} prev {{.*}} nanosleep '
// MUSL-POSIX: FunctionDecl {{.*}} prev {{.*}} clock_gettime '

// MUSL-BSD: FunctionDecl {{.*}} prev {{.*}} gmtime_r '
// MUSL-BSD: FunctionDecl {{.*}} prev {{.*}} strptime '
// MUSL-BSD: FunctionDecl {{.*}} prev {{.*}} tzset '
// MUSL-BSD: FunctionDecl {{.*}} prev {{.*}} timegm '
// MUSL-BSD: FunctionDecl {{.*}} prev {{.*}} nanosleep '
// MUSL-BSD: FunctionDecl {{.*}} prev {{.*}} clock_gettime '

// GLIBC-C2X: FunctionDecl {{.*}} prev {{.*}} gmtime_r '
// GLIBC-C2X: FunctionDecl {{.*}} prev {{.*}} localtime_r '
// GLIBC-C2X: FunctionDecl {{.*}} prev {{.*}} timegm '

// GLIBC-POSIX: FunctionDecl {{.*}} prev {{.*}} gmtime_r '
// GLIBC-POSIX: FunctionDecl {{.*}} prev {{.*}} localtime_r '
// GLIBC-POSIX: FunctionDecl {{.*}} prev {{.*}} tzset '

// PICO-ZONE: FieldDecl {{.*}} __tm_zone 'const char *__single __terminated_by(0) _Nullable {{\[\[}}clang::annotate_type(...)]]'

// PICO-BASE: FunctionDecl {{.*}} prev {{.*}} gmtime_r '
// PICO-BASE: FunctionDecl {{.*}} prev {{.*}} localtime_r '

// PICO-SVID: FunctionDecl {{.*}} prev {{.*}} timegm '

// APPLE-ANSI: FunctionDecl {{.*}} prev {{.*}} gmtime_r '
// APPLE-ANSI: FunctionDecl {{.*}} prev {{.*}} strptime '

// APPLE-POSIX: FunctionDecl {{.*}} prev {{.*}} tzset '
// APPLE-POSIX: FunctionDecl {{.*}} prev {{.*}} nanosleep '
// APPLE-POSIX: FunctionDecl {{.*}} prev {{.*}} clock_gettime '

// APPLE-POSIX1: FunctionDecl {{.*}} prev {{.*}} tzset '
// APPLE-POSIX1: FunctionDecl {{.*}} prev {{.*}} nanosleep '

// APPLE-NOCLOCK: FunctionDecl {{.*}} prev {{.*}} timegm '
// APPLE-NOCLOCK: FunctionDecl {{.*}} prev {{.*}} nanosleep '

//--- full/time.h
typedef long time_t;
typedef __SIZE_TYPE__ size_t;
#if defined(_POSIX_SOURCE) || defined(_POSIX_C_SOURCE) \
 || defined(_XOPEN_SOURCE) || defined(_GNU_SOURCE) \
 || defined(_BSD_SOURCE)
typedef int clockid_t;
#endif
#if defined(_BSD_SOURCE) || defined(_GNU_SOURCE)
#define __tm_gmtoff tm_gmtoff
#define __tm_zone tm_zone
#endif
struct tm {
  int tm_sec; int tm_min; int tm_hour; int tm_mday; int tm_mon; int tm_year;
  int tm_wday; int tm_yday; int tm_isdst;
  long __tm_gmtoff;
  const char *__tm_zone;
};
struct timespec { time_t tv_sec; long tv_nsec; };
time_t time(time_t *);
time_t mktime(struct tm *);
size_t strftime(char *, size_t, const char *, const struct tm *);
#if defined(_POSIX_SOURCE) || defined(_POSIX_C_SOURCE) \
 || defined(_XOPEN_SOURCE) || defined(_GNU_SOURCE) \
 || defined(_BSD_SOURCE)
struct tm *gmtime_r(const time_t *, struct tm *);
struct tm *localtime_r(const time_t *, struct tm *);
void tzset(void);
int nanosleep(const struct timespec *, struct timespec *);
int clock_gettime(clockid_t, struct timespec *);
#endif
#if defined(_XOPEN_SOURCE) || defined(_BSD_SOURCE) || defined(_GNU_SOURCE)
char *strptime(const char *, const char *, struct tm *);
#endif
#if defined(_GNU_SOURCE) || defined(_BSD_SOURCE)
time_t timegm(struct tm *);
#endif

//--- glibc/time.h
#define __GLIBC__ 2
#ifndef __GLIBC_USE_ISOC2X
#define __GLIBC_USE_ISOC2X 0
#endif
#define __GLIBC_USE(F) __GLIBC_USE_ ## F
typedef long time_t;
typedef __SIZE_TYPE__ size_t;
struct tm {
  int tm_sec; int tm_min; int tm_hour; int tm_mday; int tm_mon; int tm_year;
  int tm_wday; int tm_yday; int tm_isdst;
#ifdef __USE_MISC
  long tm_gmtoff;
  const char *tm_zone;
#else
  long __tm_gmtoff;
  const char *__tm_zone;
#endif
};
#if defined __USE_POSIX199309 || defined __USE_ISOC11
struct timespec { time_t tv_sec; long tv_nsec; };
#endif
#ifdef __USE_POSIX199309
typedef int clockid_t;
#endif
time_t time(time_t *);
time_t mktime(struct tm *);
size_t strftime(char *, size_t, const char *, const struct tm *);
#ifdef __USE_XOPEN
char *strptime(const char *, const char *, struct tm *);
#endif
#if defined __USE_POSIX || __GLIBC_USE (ISOC2X)
struct tm *gmtime_r(const time_t *, struct tm *);
struct tm *localtime_r(const time_t *, struct tm *);
#endif
#ifdef __USE_POSIX
void tzset(void);
#endif
#if defined __USE_MISC || __GLIBC_USE (ISOC2X)
time_t timegm(struct tm *);
#endif
#ifdef __USE_POSIX199309
int nanosleep(const struct timespec *, struct timespec *);
int clock_gettime(clockid_t, struct timespec *);
#endif

//--- pico/time.h
#define __PICOLIBC__ 1
#ifndef __POSIX_VISIBLE
#define __POSIX_VISIBLE 0
#endif
#ifndef __XSI_VISIBLE
#define __XSI_VISIBLE 0
#endif
#ifndef __BSD_VISIBLE
#define __BSD_VISIBLE 0
#endif
#ifndef __SVID_VISIBLE
#define __SVID_VISIBLE 0
#endif
#ifndef __GNU_VISIBLE
#define __GNU_VISIBLE 0
#endif
typedef long time_t;
typedef __SIZE_TYPE__ size_t;
typedef int clockid_t;
struct tm {
  int tm_sec; int tm_min; int tm_hour; int tm_mday; int tm_mon; int tm_year;
  int tm_wday; int tm_yday; int tm_isdst;
#ifdef __TM_GMTOFF
  long __TM_GMTOFF;
#endif
#ifdef __TM_ZONE
  const char *__TM_ZONE;
#endif
};
struct timespec { time_t tv_sec; long tv_nsec; };
time_t time(time_t *);
time_t mktime(struct tm *);
#if __BSD_VISIBLE || __SVID_VISIBLE || __GNU_VISIBLE
time_t timegm(struct tm *);
#endif
size_t strftime(char *, size_t, const char *, const struct tm *);
struct tm *gmtime_r(const time_t *, struct tm *);
struct tm *localtime_r(const time_t *, struct tm *);
#if __XSI_VISIBLE
char *strptime(const char *, const char *, struct tm *);
#endif
#if __POSIX_VISIBLE
void tzset(void);
#endif
#if defined(_POSIX_TIMERS)
int clock_gettime(clockid_t, struct timespec *);
int nanosleep(const struct timespec *, struct timespec *);
#endif

//--- apple/time.h
#include <_time.h>

//--- apple/_time.h
#include <ptrcheck.h>
#ifndef __DARWIN_C_LEVEL
#if defined(_ANSI_SOURCE)
#define __DARWIN_C_LEVEL 010000L
#elif defined(_POSIX_C_SOURCE) && !defined(_DARWIN_C_SOURCE)
#define __DARWIN_C_LEVEL _POSIX_C_SOURCE
#else
#define __DARWIN_C_LEVEL 900000L
#endif
#endif
typedef long time_t;
typedef __SIZE_TYPE__ size_t;
struct tm {
  int tm_sec; int tm_min; int tm_hour; int tm_mday; int tm_mon; int tm_year;
  int tm_wday; int tm_yday; int tm_isdst;
  long tm_gmtoff;
  char *__null_terminated tm_zone;
};
struct timespec { time_t tv_sec; long tv_nsec; };
char *asctime(const struct tm *);
time_t mktime(struct tm *);
size_t strftime(char *__counted_by(__maxsize), size_t __maxsize, const char *, const struct tm *);
char *__null_terminated strptime(const char *, const char *, struct tm *);
time_t time(time_t *);
#ifndef _ANSI_SOURCE
void tzset(void);
#endif
struct tm *gmtime_r(const time_t *, struct tm *);
struct tm *localtime_r(const time_t *, struct tm *);
#if !defined(_ANSI_SOURCE) && (!defined(_POSIX_C_SOURCE) || defined(_DARWIN_C_SOURCE))
time_t timegm(struct tm *const);
#endif
#if !defined(_ANSI_SOURCE)
int nanosleep(const struct timespec *__rqtp, struct timespec *__rmtp);
#endif
#if !defined(_DARWIN_FEATURE_CLOCK_GETTIME) || _DARWIN_FEATURE_CLOCK_GETTIME != 0
#if __DARWIN_C_LEVEL >= 199309L
typedef enum { _CLOCK_REALTIME = 0 } clockid_t;
int clock_getres(clockid_t __clock_id, struct timespec *__res);
int clock_gettime(clockid_t __clock_id, struct timespec *__tp);
#endif
#endif

//--- t.c
#include <time.h>
void f(void) {
  char b[8];
  struct tm tm = {0};
  strftime(b, 16, "%Y", &tm); // expected-error {{always fails}}
  strftime(b, sizeof b, "%Y", &tm);
  time_t now = time(0);
  struct tm out;
  struct tm *_Nullable r = gmtime_r(&now, &out);
  (void)r;
  struct timespec ts = {0, 1};
  nanosleep(&ts, 0);
  clock_gettime(0, &ts);
  char zone = out.tm_zone ? out.tm_zone[0] : 0;
  (void)zone;
  char unchecked = out.tm_zone[0]; // expected-error {{dereference of nullable pointer}}
  (void)unchecked;
}
char *__null_terminated _Nullable parse(const char *__null_terminated s,
                                          struct tm *tm) {
  return strptime(s, "%Y", tm);
}

//--- null.c
#include <time.h>
void f(const time_t *t, struct tm *tm, const char *__null_terminated s) {
  struct timespec ts = {0, 1};
  nanosleep(0, &ts); // expected-error {{nonnull parameter 'rqtp'}} expected-error {{'nanosleep' has no ownership contract}}
  clock_gettime(0, 0); // expected-error {{nonnull parameter 'tp'}}
  (void)gmtime_r(t, tm)->tm_year; // expected-error {{nullable}}
  (void)localtime_r(t, tm)->tm_year; // expected-error {{nullable}}
  (void)strptime(s, "%Y", tm)[0]; // expected-error {{nullable}}
  (void)tm->tm_zone[0]; // expected-error {{nullable}}
}

//--- all.c
#include <time.h>

//--- pedantic.c
// expected-no-diagnostics
#include <time.h>
int one(void) { return 1; }

//--- empty/libc.txt

//--- absent.c
// expected-no-diagnostics
#include <time.h>
int one(void) { return 1; }
