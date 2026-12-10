/* The C library's <time.h> on every libc, with the annotations Apple's SDK
   writes in _time.h: strftime's buffer is counted by its size, and a format
   or a string strptime parses or returns is terminated. time's pointer and
   nanosleep's remainder may be null, as POSIX allows. struct tm is restated
   field for field, its zone name terminated and static, and off Apple
   possibly null, since a struct tm the program fills itself has none
   (Apple's field keeps its own nullability), so a call that passes one
   (strptime) can be checked: glibc names the zone by __USE_MISC, musl
   renames it by macro, and picolibc has one only under __TM_ZONE. A function
   is restated under the condition its libc declares it with, Apple's keyed
   on its _time.h, glibc's on __GLIBC__, picolibc's on __PICOLIBC__ and
   musl's otherwise, so a strict mode gains no declaration and clockid_t is
   named only where the libc defines it. A function Safe C rejects by name
   (asctime, ctime, gmtime, localtime) is left out, since its own error comes
   first, and so is a function no gate program calls (clock, difftime,
   clock_getres and the rest). On a libc without a <time.h> this file
   declares nothing. */
#pragma once
#if __has_include_next(<time.h>)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wgnu-include-next"
#include_next <time.h>
#pragma clang diagnostic pop
#pragma clang safe_c types
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wnullability-extension"
#pragma clang diagnostic ignored "-Wc23-extensions"

time_t (time)(time_t *_Nullable t);
time_t (mktime)(struct tm *tm);
size_t (strftime)(char *__counted_by(maxsize) s, size_t maxsize,
                  const char *__null_terminated format, const struct tm *tm);

#if __has_include_next(<_time.h>)
struct tm {
  int tm_sec;
  int tm_min;
  int tm_hour;
  int tm_mday;
  int tm_mon;
  int tm_year;
  int tm_wday;
  int tm_yday;
  int tm_isdst;
  long tm_gmtoff;
  char *__null_terminated _Static tm_zone;
};
struct tm *(gmtime_r)(const time_t *t, struct tm *result);
struct tm *(localtime_r)(const time_t *t, struct tm *result);
char *__null_terminated (strptime)(const char *__null_terminated s,
                                   const char *__null_terminated format,
                                   struct tm *tm);
#ifndef _ANSI_SOURCE
void (tzset)(void);
#endif
#if !defined(_ANSI_SOURCE) &&                                                 \
    (!defined(_POSIX_C_SOURCE) || defined(_DARWIN_C_SOURCE))
time_t (timegm)(struct tm *tm);
#endif
#if !defined(_ANSI_SOURCE)
int (nanosleep)(const struct timespec *rqtp, struct timespec *_Nullable rmtp);
#endif
#if !defined(_DARWIN_FEATURE_CLOCK_GETTIME) ||                                \
    _DARWIN_FEATURE_CLOCK_GETTIME != 0
#if __DARWIN_C_LEVEL >= 199309L
int (clock_gettime)(clockid_t clock, struct timespec *tp);
#endif
#endif
#elif defined(__GLIBC__)
struct tm {
  int tm_sec;
  int tm_min;
  int tm_hour;
  int tm_mday;
  int tm_mon;
  int tm_year;
  int tm_wday;
  int tm_yday;
  int tm_isdst;
#ifdef __USE_MISC
  long tm_gmtoff;
  const char *__null_terminated _Static _Nullable tm_zone;
#else
  long __tm_gmtoff;
  const char *__null_terminated _Static _Nullable __tm_zone;
#endif
};
#if defined __USE_POSIX || __GLIBC_USE(ISOC2X)
struct tm *(gmtime_r)(const time_t *t, struct tm *result);
struct tm *(localtime_r)(const time_t *t, struct tm *result);
#endif
#ifdef __USE_XOPEN
char *__null_terminated (strptime)(const char *__null_terminated s,
                                   const char *__null_terminated format,
                                   struct tm *tm);
#endif
#ifdef __USE_POSIX
void (tzset)(void);
#endif
#if defined __USE_MISC || __GLIBC_USE(ISOC2X)
time_t (timegm)(struct tm *tm);
#endif
#ifdef __USE_POSIX199309
int (nanosleep)(const struct timespec *rqtp, struct timespec *_Nullable rmtp);
int (clock_gettime)(clockid_t clock, struct timespec *tp);
#endif
#elif defined(__PICOLIBC__)
#ifdef __TM_ZONE
struct tm {
  int tm_sec;
  int tm_min;
  int tm_hour;
  int tm_mday;
  int tm_mon;
  int tm_year;
  int tm_wday;
  int tm_yday;
  int tm_isdst;
#ifdef __TM_GMTOFF
  long __TM_GMTOFF;
#endif
  const char *__null_terminated _Static _Nullable __TM_ZONE;
};
#endif
struct tm *(gmtime_r)(const time_t *t, struct tm *result);
struct tm *(localtime_r)(const time_t *t, struct tm *result);
#if __XSI_VISIBLE
char *__null_terminated (strptime)(const char *__null_terminated s,
                                   const char *__null_terminated format,
                                   struct tm *tm);
#endif
#if __POSIX_VISIBLE
void (tzset)(void);
#endif
#if __BSD_VISIBLE || __SVID_VISIBLE || __GNU_VISIBLE
time_t (timegm)(struct tm *tm);
#endif
#if defined(_POSIX_TIMERS)
int (nanosleep)(const struct timespec *rqtp, struct timespec *_Nullable rmtp);
int (clock_gettime)(clockid_t clock, struct timespec *tp);
#endif
#else
struct tm {
  int tm_sec;
  int tm_min;
  int tm_hour;
  int tm_mday;
  int tm_mon;
  int tm_year;
  int tm_wday;
  int tm_yday;
  int tm_isdst;
  long __tm_gmtoff;
  const char *__null_terminated _Static _Nullable __tm_zone;
};
#if defined(_POSIX_SOURCE) || defined(_POSIX_C_SOURCE) ||                     \
    defined(_XOPEN_SOURCE) || defined(_GNU_SOURCE) || defined(_BSD_SOURCE)
struct tm *(gmtime_r)(const time_t *t, struct tm *result);
struct tm *(localtime_r)(const time_t *t, struct tm *result);
#endif
#if defined(_XOPEN_SOURCE) || defined(_BSD_SOURCE) || defined(_GNU_SOURCE)
char *__null_terminated (strptime)(const char *__null_terminated s,
                                   const char *__null_terminated format,
                                   struct tm *tm);
#endif
#if defined(_POSIX_SOURCE) || defined(_POSIX_C_SOURCE) ||                     \
    defined(_XOPEN_SOURCE) || defined(_GNU_SOURCE) || defined(_BSD_SOURCE)
void (tzset)(void);
#endif
#if defined(_GNU_SOURCE) || defined(_BSD_SOURCE)
time_t (timegm)(struct tm *tm);
#endif
#if defined(_POSIX_SOURCE) || defined(_POSIX_C_SOURCE) ||                     \
    defined(_XOPEN_SOURCE) || defined(_GNU_SOURCE) || defined(_BSD_SOURCE)
int (nanosleep)(const struct timespec *rqtp, struct timespec *_Nullable rmtp);
int (clock_gettime)(clockid_t clock, struct timespec *tp);
#endif
#endif

#pragma clang diagnostic pop
#endif
