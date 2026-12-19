/* The C library's <string.h> on every libc, with the annotations Apple's
   SDK writes in _string.h. Apple's strcpy, strcat, strncmp and memmem take
   or return '__unsafe_indexable' pointers where safec.h's declarations or
   the other libcs' headers give another kind, and the two kinds conflict,
   so those four are restated per libc, keyed as safec.h keys its own on the
   macro the driver defines for an Apple target (a non-Apple libc on an
   Apple target is not supported). memchr's result is left bare: Apple's
   says n bytes follow it, which holds only for a match at the start.
   memset_s is spelled with size_t and int, the types of Apple's rsize_t and
   errno_t, which a program sees only under __STDC_WANT_LIB_EXT1__. A
   pointer parameter is _Nonnull, as C and POSIX require, except strtok's
   and strtok_r's string, which is null on each call after the first, and
   the destination of strlcpy, strlcat and strxfrm, which may be null when
   its size is 0 and so carries no nullability; a result that is null when
   nothing is found or on failure (memchr, strchr, strrchr, strstr,
   strcasestr, strnstr, strpbrk, strdup, strndup, strtok, strtok_r, strsep,
   memmem, and strsignal, which Apple documents as null on an error) is
   _Nullable. memcpy, memmove and memset write only what their first
   argument points to (_Writes), which the core prover reads as the call's
   row. A function no gate program calls (stpcpy, memccpy, mempcpy,
   strerror_r) is left out. picolibc's <string.h> also declares free, so it
   includes safe-c-free.h where picolibc declares it. On a libc without a
   <string.h> this file declares nothing. */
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
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wnullability-extension"

void *__sized_by(n) memcpy(void *__sized_by(n) _Nonnull d,
                           const void *__sized_by(n) _Nonnull s, size_t n)
    _Writes(d);
void *__sized_by(n) memmove(void *__sized_by(n) _Nonnull d,
                            const void *__sized_by(n) _Nonnull s, size_t n)
    _Writes(d);
void *__sized_by(n) memset(void *__sized_by(n) _Nonnull b, int c, size_t n)
    _Writes(b);
int memcmp(const void *__sized_by(n) _Nonnull a,
           const void *__sized_by(n) _Nonnull b, size_t n) _Writes();
void *_Nullable memchr(const void *__sized_by(n) _Nonnull s, int c, size_t n)
    _Writes();
void memset_pattern4(void *__sized_by(n) _Nonnull b,
                     const void *__sized_by(4) _Nonnull pattern, size_t n);
void memset_pattern8(void *__sized_by(n) _Nonnull b,
                     const void *__sized_by(8) _Nonnull pattern, size_t n);
void memset_pattern16(void *__sized_by(n) _Nonnull b,
                      const void *__sized_by(16) _Nonnull pattern, size_t n);
int memset_s(void *__sized_by(smax) _Nonnull s, size_t smax, int c, size_t n);

size_t strlen(const char *__null_terminated _Nonnull s) _Writes();
size_t strnlen(const char *__counted_by(n) _Nonnull s, size_t n) _Writes();
int strcmp(const char *__null_terminated _Nonnull a,
           const char *__null_terminated _Nonnull b) _Writes();
int strcoll(const char *__null_terminated _Nonnull a,
            const char *__null_terminated _Nonnull b);
char *__null_terminated _Nullable strchr(
    const char *__null_terminated _Nonnull s, int c) _Writes();
char *__null_terminated _Nullable strrchr(
    const char *__null_terminated _Nonnull s, int c) _Writes();
char *__null_terminated strchrnul(const char *__null_terminated _Nonnull s,
                                  int c);
char *__null_terminated _Nullable strstr(
    const char *__null_terminated _Nonnull big,
    const char *__null_terminated _Nonnull little) _Writes();
char *__null_terminated _Nullable strcasestr(
    const char *__null_terminated _Nonnull big,
    const char *__null_terminated _Nonnull little);
char *__null_terminated _Nullable strnstr(
    const char *__counted_by(n) _Nonnull big,
    const char *__null_terminated _Nonnull little, size_t n);
char *__null_terminated _Nullable strpbrk(
    const char *__null_terminated _Nonnull s,
    const char *__null_terminated _Nonnull set);
size_t strspn(const char *__null_terminated _Nonnull s,
              const char *__null_terminated _Nonnull set);
size_t strcspn(const char *__null_terminated _Nonnull s,
               const char *__null_terminated _Nonnull set);
char *__null_terminated _Nullable strdup(
    const char *__null_terminated _Nonnull s);
char *__null_terminated _Nullable strndup(
    const char *__counted_by(n) _Nonnull s, size_t n);
char *__counted_by(n) strncpy(char *__counted_by(n) _Nonnull d,
                              const char *__unsafe_indexable _Nonnull s,
                              size_t n);
char *__null_terminated strncat(char *__unsafe_indexable _Nonnull d,
                                const char *__counted_by(n) _Nonnull s,
                                size_t n);
size_t strlcpy(char *__counted_by(n) d,
               const char *__null_terminated _Nonnull s, size_t n);
size_t strlcat(char *__counted_by(n) d,
               const char *__null_terminated _Nonnull s, size_t n);
size_t strxfrm(char *__counted_by(n) d,
               const char *__null_terminated _Nonnull s, size_t n);
char *__null_terminated strerror(int e);
char *__null_terminated _Nullable strsignal(int sig);
char *__null_terminated _Nullable strtok(
    char *__null_terminated _Nullable s,
    const char *__null_terminated _Nonnull sep);
char *__null_terminated _Nullable strtok_r(
    char *__null_terminated _Nullable s,
    const char *__null_terminated _Nonnull sep,
    char *__null_terminated *_Nonnull last);
char *__null_terminated _Nullable strsep(
    char *__null_terminated *_Nonnull s,
    const char *__null_terminated _Nonnull delim);

#ifdef __LIBC_STAGED_BOUNDS_SAFETY_ATTRIBUTES
char *__null_terminated strcpy(char *__unsafe_indexable _Nonnull d,
                               const char *__null_terminated _Nonnull s);
char *__null_terminated strcat(char *__unsafe_indexable _Nonnull d,
                               const char *__null_terminated _Nonnull s);
int strncmp(const char *__unsafe_indexable _Nonnull a,
            const char *__unsafe_indexable _Nonnull b, size_t n) _Writes();
void *__unsafe_indexable _Nullable memmem(
    const void *__sized_by(n) _Nonnull big, size_t n,
    const void *__sized_by(m) _Nonnull little, size_t m);
#else
char *strcpy(char *_Nonnull d, const char *__null_terminated _Nonnull s);
char *strcat(char *_Nonnull d, const char *__null_terminated _Nonnull s);
int strncmp(const char *__null_terminated _Nonnull a,
            const char *__null_terminated _Nonnull b, size_t n) _Writes();
void *_Nullable memmem(const void *__sized_by(n) _Nonnull big, size_t n,
                       const void *__sized_by(m) _Nonnull little, size_t m);
#endif
#pragma clang diagnostic pop
#endif
