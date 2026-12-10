/* The C library's <string.h> on every libc, with the annotations Apple's SDK
   writes in _string.h. Apple's strcpy, strcat, strncmp and memmem take or
   return '__unsafe_indexable' pointers where safec.h's declarations or the
   other libcs' headers give another kind, and the two kinds conflict, so those
   four are restated per libc, keyed as safec.h keys its own on the macro the
   driver defines for an Apple target (a non-Apple libc on an Apple target is
   not supported). memchr's result is left bare: Apple's says n
   bytes follow it, which holds only for a match at the start. memset_s is
   spelled with size_t and int, the types of Apple's rsize_t and errno_t,
   which a program sees only under __STDC_WANT_LIB_EXT1__. A function no
   gate program calls (stpcpy, memccpy, mempcpy, strerror_r) is left out.
   picolibc's <string.h> also declares free, so it includes safe-c-free.h
   where picolibc declares it. On a libc without a <string.h> this file
   declares nothing. */
#pragma once
#if __has_include_next(<string.h>)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wgnu-include-next"
#include_next <string.h>
#pragma clang diagnostic pop
#pragma clang safe_c types

#if defined(__PICOLIBC__) &&                                                  \
    (__MISC_VISIBLE || __POSIX_VISIBLE >= 200809 || __XSI_VISIBLE >= 4)
#include "safe-c-free.h"
#endif

void *__sized_by(n) memcpy(void *__sized_by(n) d, const void *__sized_by(n) s,
                           size_t n);
void *__sized_by(n) memmove(void *__sized_by(n) d, const void *__sized_by(n) s,
                            size_t n);
void *__sized_by(n) memset(void *__sized_by(n) b, int c, size_t n);
int memcmp(const void *__sized_by(n) a, const void *__sized_by(n) b, size_t n);
void *memchr(const void *__sized_by(n) s, int c, size_t n);
void memset_pattern4(void *__sized_by(n) b, const void *__sized_by(4) pattern,
                     size_t n);
void memset_pattern8(void *__sized_by(n) b, const void *__sized_by(8) pattern,
                     size_t n);
void memset_pattern16(void *__sized_by(n) b,
                      const void *__sized_by(16) pattern, size_t n);
int memset_s(void *__sized_by(smax) s, size_t smax, int c, size_t n);

size_t strlen(const char *__null_terminated s);
size_t strnlen(const char *__counted_by(n) s, size_t n);
int strcmp(const char *__null_terminated a, const char *__null_terminated b);
int strcoll(const char *__null_terminated a, const char *__null_terminated b);
char *__null_terminated strchr(const char *__null_terminated s, int c);
char *__null_terminated strrchr(const char *__null_terminated s, int c);
char *__null_terminated strchrnul(const char *__null_terminated s, int c);
char *__null_terminated strstr(const char *__null_terminated big,
                               const char *__null_terminated little);
char *__null_terminated strcasestr(const char *__null_terminated big,
                                   const char *__null_terminated little);
char *__null_terminated strnstr(const char *__counted_by(n) big,
                                const char *__null_terminated little, size_t n);
char *__null_terminated strpbrk(const char *__null_terminated s,
                                const char *__null_terminated set);
size_t strspn(const char *__null_terminated s,
              const char *__null_terminated set);
size_t strcspn(const char *__null_terminated s,
               const char *__null_terminated set);
char *__null_terminated strdup(const char *__null_terminated s);
char *__null_terminated strndup(const char *__counted_by(n) s, size_t n);
char *__counted_by(n) strncpy(char *__counted_by(n) d,
                              const char *__unsafe_indexable s, size_t n);
char *__null_terminated strncat(char *__unsafe_indexable d,
                                const char *__counted_by(n) s, size_t n);
size_t strlcpy(char *__counted_by(n) d, const char *__null_terminated s,
               size_t n);
size_t strlcat(char *__counted_by(n) d, const char *__null_terminated s,
               size_t n);
size_t strxfrm(char *__counted_by(n) d, const char *__null_terminated s,
               size_t n);
char *__null_terminated strerror(int e);
char *__null_terminated strsignal(int sig);
char *__null_terminated strtok(char *__null_terminated s,
                               const char *__null_terminated sep);
char *__null_terminated strtok_r(char *__null_terminated s,
                                 const char *__null_terminated sep,
                                 char *__null_terminated *last);
char *__null_terminated strsep(char *__null_terminated *s,
                               const char *__null_terminated delim);

#ifdef __LIBC_STAGED_BOUNDS_SAFETY_ATTRIBUTES
char *__null_terminated strcpy(char *__unsafe_indexable d,
                               const char *__null_terminated s);
char *__null_terminated strcat(char *__unsafe_indexable d,
                               const char *__null_terminated s);
int strncmp(const char *__unsafe_indexable a, const char *__unsafe_indexable b,
            size_t n);
void *__unsafe_indexable memmem(const void *__sized_by(n) big, size_t n,
                                const void *__sized_by(m) little, size_t m);
#else
char *strcpy(char *d, const char *__null_terminated s);
char *strcat(char *d, const char *__null_terminated s);
int strncmp(const char *__null_terminated a, const char *__null_terminated b,
            size_t n);
void *memmem(const void *__sized_by(n) big, size_t n,
             const void *__sized_by(m) little, size_t m);
#endif
#endif
