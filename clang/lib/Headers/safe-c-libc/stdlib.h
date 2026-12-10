/* The C library's <stdlib.h> on every libc, with the annotations Apple's SDK
   writes in _stdlib.h, malloc/_malloc.h and _abort.h (_assert.h includes
   _abort.h only without __GNUC__, which clang defines). malloc, calloc,
   realloc, aligned_alloc, qsort, bsearch, mbstowcs and wcstombs keep the
   bounds an earlier declaration states (Apple's header, or safec.h and
   safec-libc.apinotes on another libc), which name their parameters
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
   into a pointer that may be null before the call. Where Apple's pointer is
   __unsafe_indexable (gcvt, initstate, setstate, sradixsort) or its
   signature differs (setstate's const, setkey's and initstate's older
   forms), and for qsort_r, whose comparator comes last outside Apple's and
   picolibc's BSD form, a function is restated per libc, Apple's keyed on its
   _stdlib.h. A function only Apple's <stdlib.h> declares (daemon, devname
   and the rest) is restated only there, and mkdtemp, which Apple declares in
   <unistd.h>, everywhere else. A function Safe C rejects by name (atoi,
   atol, atoll, rand, srand, random, srandom, drand48, lrand48, mrand48,
   srand48, mblen, mbtowc, wctomb, valloc, putenv, setenv, unsetenv, ptsname,
   mktemp) is left out, since its own error comes first, and so is a function
   no gate program calls (posix_memalign, lldiv, grantpt and the rest). On a
   libc without a <stdlib.h> this file declares nothing. */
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

void *(malloc)(size_t size);
void *(calloc)(size_t count, size_t size);
void *(realloc)(void *_Nullable __unsafe_indexable p, size_t size);
void *(aligned_alloc)(size_t alignment, size_t size);

void (abort)(void);
void (exit)(int status);
void (_Exit)(int status);
int (atexit)(void (*_Nonnull f)(void));
char *__null_terminated (getenv)(const char *__null_terminated name);
int (system)(const char *__null_terminated command);
int (mkstemp)(char *__null_terminated t);
int (getsubopt)(char *__null_terminated *option,
                char *__null_terminated const *__null_terminated tokens,
                char *__null_terminated _Nullable *value);
int (posix_openpt)(int flags);

int (abs)(int n);
long (labs)(long n);
long long (llabs)(long long n);
div_t (div)(int a, int b);
ldiv_t (ldiv)(long a, long b);

double (atof)(const char *__null_terminated s);
double (strtod)(const char *__null_terminated s,
                char *__null_terminated _Nullable *end);
float (strtof)(const char *__null_terminated s,
               char *__null_terminated _Nullable *end);
long double (strtold)(const char *__null_terminated s,
                      char *__null_terminated _Nullable *end);
long (strtol)(const char *__null_terminated s,
              char *__null_terminated _Nullable *end, int base);
unsigned long (strtoul)(const char *__null_terminated s,
                        char *__null_terminated _Nullable *end, int base);
long long (strtoll)(const char *__null_terminated s,
                    char *__null_terminated _Nullable *end, int base);
unsigned long long (strtoull)(const char *__null_terminated s,
                              char *__null_terminated _Nullable *end,
                              int base);
long long (strtoq)(const char *__null_terminated s,
                   char *__null_terminated _Nullable *end, int base);
long (a64l)(const char *__null_terminated s);
char *(l64a)(long n);
char *__null_terminated (ecvt)(double v, int digits, int *point, int *sign);
char *__null_terminated (fcvt)(double v, int digits, int *point, int *sign);

void (qsort)(void *base, size_t n, size_t size,
             int (*_Nonnull compare)(const void *, const void *));
void *(bsearch)(const void *key, const void *base, size_t n, size_t size,
                int (*_Nonnull compare)(const void *, const void *));
size_t (mbstowcs)(wchar_t *d, const char *__null_terminated s, size_t n);
size_t (wcstombs)(char *d, const wchar_t *__null_terminated s, size_t n);

void (arc4random_buf)(void *__sized_by(n) buf, size_t n);
int (getloadavg)(double *__counted_by(n) loads, int n);
int (rand_r)(unsigned *seed);
void (lcong48)(unsigned short p[7]);
unsigned short *__counted_by(3) (seed48)(unsigned short s[3]);
void (cfree)(void *_Nullable __unsafe_indexable p);

#if __has_include_next(<_stdlib.h>)
char *__null_terminated (realpath)(const char *__null_terminated path,
                                   char *_LIBC_COUNT__PATH_MAX resolved);
char *__null_terminated (gcvt)(double v, int digits,
                               char *__unsafe_indexable buf);
char *__unsafe_indexable (setstate)(const char *__unsafe_indexable state);
#if __DARWIN_UNIX03
char *__unsafe_indexable (initstate)(unsigned seed,
                                     char *__counted_by(size) state,
                                     size_t size);
void (setkey)(const char *__null_terminated key);
#else
char *__unsafe_indexable (initstate)(unsigned long seed,
                                     char *__counted_by(size) state,
                                     long size);
int (setkey)(const char *__null_terminated key);
#endif
#if !defined(_ANSI_SOURCE) &&                                                 \
    (!defined(_POSIX_C_SOURCE) || defined(_DARWIN_C_SOURCE))
void *(reallocf)(void *_Nullable __unsafe_indexable p, size_t size);
void (qsort_r)(void *__sized_by(n * size) base, size_t n, size_t size,
               void *context,
               int (*_Nonnull compare)(void *, const void *, const void *));
int (heapsort)(void *__sized_by(n * size) base, size_t n, size_t size,
               int (*_Nonnull compare)(const void *, const void *));
int (mergesort)(void *__sized_by(n * size) base, size_t n, size_t size,
                int (*_Nonnull compare)(const void *, const void *));
int (sradixsort)(const unsigned char *__unsafe_indexable *__counted_by(n) base,
                 int n, const unsigned char *__counted_by_or_null(256) table,
                 unsigned end);
int (daemon)(int nochdir, int noclose);
char *__null_terminated (devname)(dev_t d, mode_t mode);
char *__null_terminated (devname_r)(dev_t d, mode_t mode,
                                    char *__counted_by(len) buf, int len);
char *__null_terminated (getbsize)(int *length, long *size);
const char *__null_terminated (getprogname)(void);
void (setprogname)(const char *__null_terminated name);
void (srandomdev)(void);
#endif
#else
char *__null_terminated (realpath)(const char *__null_terminated path,
                                   char *resolved);
void *__sized_by_or_null(size) (reallocf)(void *_Nullable __unsafe_indexable p,
                                          size_t size);
char *(gcvt)(double v, int digits, char *buf);
char *(setstate)(char *state);
char *(initstate)(unsigned seed, char *__counted_by(size) state, size_t size);
void (setkey)(const char *__null_terminated key);
#if defined(__PICOLIBC__) && !__GNU_VISIBLE
void (qsort_r)(void *__sized_by(n * size) base, size_t n, size_t size,
               void *context,
               int (*_Nonnull compare)(void *, const void *, const void *));
#else
void (qsort_r)(void *__sized_by(n * size) base, size_t n, size_t size,
               int (*_Nonnull compare)(const void *, const void *, void *),
               void *context);
#endif
char *__null_terminated (mkdtemp)(char *__null_terminated t);
#endif
#pragma clang diagnostic pop
#endif
