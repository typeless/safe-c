/* The C library's <stdlib.h> on every libc, with the annotations Apple's
   SDK writes in _stdlib.h, malloc/_malloc.h and _abort.h (_assert.h
   includes _abort.h only without __GNUC__, which clang defines). malloc,
   calloc, realloc, aligned_alloc, qsort, bsearch, mbstowcs and wcstombs
   keep the bounds an earlier declaration states (Apple's header, or safec.h
   and safec-libc.apinotes on another libc), which name their parameters
   differently. Apple's realpath buffer is bounded by PATH_MAX only where
   PATH_MAX is defined first, so it is restated with Apple's own macro, and
   its BSD functions (reallocf, qsort_r, devname and the rest) under Apple's
   condition, since devname's types exist only there. realloc, reallocf,
   cfree and free take an __unsafe_indexable pointer on every libc, as Apple
   writes it, so a string or an array is freed without a conversion, and a
   _Nullable one, since each accepts a null pointer; reallocf's result takes
   Apple's bound on every libc, since picolibc's states none; free is
   restated in safe-c-free.h, which another header's types file also
   includes. The strto functions' end and getsubopt's value store a string
   into a pointer that may be null before the call. A pointer parameter is
   _Nonnull, as C and POSIX require, except where the function's description
   lets it be null: system's command, the strto functions' end, mbstowcs's
   and wcstombs's destination, realpath's buffer, qsort_r's context,
   sradixsort's table, and the pointer realloc, reallocf, cfree and free
   release; a result that is null on failure or when nothing is found (the
   allocators, getenv, bsearch, realpath, setstate, initstate, devname,
   devname_r, getprogname, mkdtemp) is _Nullable. Where Apple's pointer is
   __unsafe_indexable (gcvt, initstate, setstate, sradixsort) or its
   signature differs (setstate's const, setkey's and initstate's older
   forms), and for qsort_r, whose comparator comes last outside Apple's and
   picolibc's BSD form, a function is restated per libc, Apple's keyed on
   its _stdlib.h. A function only Apple's <stdlib.h> declares (daemon,
   devname and the rest) is restated only there, and mkdtemp, which Apple
   declares in <unistd.h>, everywhere else. A function Safe C rejects by
   name (atoi, atol, atoll, rand, srand, random, srandom, drand48, lrand48,
   mrand48, srand48, mblen, mbtowc, wctomb, valloc, putenv, setenv,
   unsetenv, ptsname, mktemp) is left out, since its own error comes first,
   and so is a function no gate program calls (posix_memalign, lldiv,
   grantpt and the rest). On a libc without a <stdlib.h> this file declares
   nothing. */
#pragma once
#if __has_include_next(<stdlib.h>)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wgnu-include-next"
#include_next <stdlib.h>
#pragma clang diagnostic pop
#pragma clang safe_c types
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wnullability-extension"

#include "safe-c-free.h"

void *_Nullable (malloc)(size_t size) _Writes();
void *_Nullable (calloc)(size_t count, size_t size) _Writes();
void *_Nullable (realloc)(void *_Nullable __unsafe_indexable p, size_t size);
void *_Nullable (aligned_alloc)(size_t alignment, size_t size) _Writes();

void (abort)(void);
void (exit)(int status);
void (_Exit)(int status);
int (atexit)(void (*_Nonnull f)(void));
char *__null_terminated _Nullable (getenv)(
    const char *__null_terminated _Nonnull name);
int (system)(const char *__null_terminated _Nullable command);
int (mkstemp)(char *__null_terminated _Nonnull t);
int (getsubopt)(
    char *__null_terminated *_Nonnull option,
    char *__null_terminated const *__null_terminated _Nonnull tokens,
    char *__null_terminated _Nullable *_Nonnull value);
int (posix_openpt)(int flags);

int (abs)(int n) _Writes();
long (labs)(long n) _Writes();
long long (llabs)(long long n) _Writes();
div_t (div)(int a, int b);
ldiv_t (ldiv)(long a, long b);

double (atof)(const char *__null_terminated _Nonnull s);
double (strtod)(const char *__null_terminated _Nonnull s,
                char *__null_terminated _Nullable *_Nullable end) _Writes(end);
float (strtof)(const char *__null_terminated _Nonnull s,
               char *__null_terminated _Nullable *_Nullable end) _Writes(end);
long double (strtold)(const char *__null_terminated _Nonnull s,
                      char *__null_terminated _Nullable *_Nullable end)
    _Writes(end);
long (strtol)(const char *__null_terminated _Nonnull s,
              char *__null_terminated _Nullable *_Nullable end, int base)
    _Writes(end);
unsigned long (strtoul)(const char *__null_terminated _Nonnull s,
                        char *__null_terminated _Nullable *_Nullable end,
                        int base) _Writes(end);
long long (strtoll)(const char *__null_terminated _Nonnull s,
                    char *__null_terminated _Nullable *_Nullable end, int base)
    _Writes(end);
unsigned long long (strtoull)(const char *__null_terminated _Nonnull s,
                              char *__null_terminated _Nullable *_Nullable end,
                              int base) _Writes(end);
long long (strtoq)(const char *__null_terminated _Nonnull s,
                   char *__null_terminated _Nullable *_Nullable end, int base);
long (a64l)(const char *__null_terminated _Nonnull s);
char *(l64a)(long n);
char *__null_terminated (ecvt)(double v, int digits, int *_Nonnull point,
                               int *_Nonnull sign);
char *__null_terminated (fcvt)(double v, int digits, int *_Nonnull point,
                               int *_Nonnull sign);

void (qsort)(void *_Nonnull base, size_t n, size_t size,
             int (*_Nonnull compare)(const void *, const void *));
void *_Nullable (bsearch)(const void *_Nonnull key, const void *_Nonnull base,
                          size_t n, size_t size,
                          int (*_Nonnull compare)(const void *, const void *));
size_t (mbstowcs)(wchar_t *_Nullable d,
                  const char *__null_terminated _Nonnull s, size_t n);
size_t (wcstombs)(char *_Nullable d,
                  const wchar_t *__null_terminated _Nonnull s, size_t n);

void (arc4random_buf)(void *__sized_by(n) _Nonnull buf, size_t n);
int (getloadavg)(double *__counted_by(n) _Nonnull loads, int n);
int (rand_r)(unsigned *_Nonnull seed);
void (lcong48)(unsigned short p[_Nonnull 7]);
unsigned short *__counted_by(3) (seed48)(unsigned short s[_Nonnull 3]);
void (cfree)(void *_Nullable __unsafe_indexable p);

#if __has_include_next(<_stdlib.h>)
char *__null_terminated _Nullable (realpath)(
    const char *__null_terminated _Nonnull path,
    char *_LIBC_COUNT__PATH_MAX _Nullable resolved);
char *__null_terminated (gcvt)(double v, int digits,
                               char *__unsafe_indexable _Nonnull buf);
char *__unsafe_indexable _Nullable (setstate)(
    const char *__unsafe_indexable _Nonnull state);
#if __DARWIN_UNIX03
char *__unsafe_indexable _Nullable (initstate)(
    unsigned seed, char *__counted_by(size) _Nonnull state, size_t size);
void (setkey)(const char *__null_terminated _Nonnull key);
#else
char *__unsafe_indexable _Nullable (initstate)(
    unsigned long seed, char *__counted_by(size) _Nonnull state, long size);
int (setkey)(const char *__null_terminated _Nonnull key);
#endif
#if !defined(_ANSI_SOURCE) &&                                                 \
    (!defined(_POSIX_C_SOURCE) || defined(_DARWIN_C_SOURCE))
void *_Nullable (reallocf)(void *_Nullable __unsafe_indexable p, size_t size);
void (qsort_r)(void *__sized_by(n * size) _Nonnull base, size_t n, size_t size,
               void *_Nullable context,
               int (*_Nonnull compare)(void *, const void *, const void *));
int (heapsort)(void *__sized_by(n * size) _Nonnull base, size_t n, size_t size,
               int (*_Nonnull compare)(const void *, const void *));
int (mergesort)(void *__sized_by(n * size) _Nonnull base, size_t n,
                size_t size,
                int (*_Nonnull compare)(const void *, const void *));
int (sradixsort)(
    const unsigned char *__unsafe_indexable *__counted_by(n) _Nonnull base,
    int n, const unsigned char *__counted_by_or_null(256) _Nullable table,
    unsigned end);
int (daemon)(int nochdir, int noclose);
char *__null_terminated _Nullable (devname)(dev_t d, mode_t mode);
char *__null_terminated _Nullable (devname_r)(
    dev_t d, mode_t mode, char *__counted_by(len) _Nonnull buf, int len);
char *__null_terminated (getbsize)(int *_Nonnull length, long *_Nonnull size);
const char *__null_terminated _Nullable (getprogname)(void);
void (setprogname)(const char *__null_terminated _Nonnull name);
void (srandomdev)(void);
#endif
#else
char *__null_terminated _Nullable (realpath)(
    const char *__null_terminated _Nonnull path, char *_Nullable resolved);
void *__sized_by_or_null(size) _Nullable (reallocf)(
    void *_Nullable __unsafe_indexable p, size_t size);
char *(gcvt)(double v, int digits, char *_Nonnull buf);
char *_Nullable (setstate)(char *_Nonnull state);
char *_Nullable (initstate)(unsigned seed,
                            char *__counted_by(size) _Nonnull state,
                            size_t size);
void (setkey)(const char *__null_terminated _Nonnull key);
#if defined(__PICOLIBC__) && !__GNU_VISIBLE
void (qsort_r)(void *__sized_by(n * size) _Nonnull base, size_t n, size_t size,
               void *_Nullable context,
               int (*_Nonnull compare)(void *, const void *, const void *));
#else
void (qsort_r)(void *__sized_by(n * size) _Nonnull base, size_t n, size_t size,
               int (*_Nonnull compare)(const void *, const void *, void *),
               void *_Nullable context);
#endif
char *__null_terminated _Nullable (mkdtemp)(
    char *__null_terminated _Nonnull t);
#endif
#pragma clang diagnostic pop
#endif
