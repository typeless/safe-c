/* The C library's <strings.h> on every libc, with the annotations Apple's
   SDK writes in _strings.h. A libc with a <_strings.h> (Apple's) declares
   these there and its <string.h> includes it without <strings.h>, so
   _strings.h restates them instead. Every pointer parameter is _Nonnull, as
   POSIX requires, and index's and rindex's result is _Nullable, since it is
   null when the character is absent. A function no gate program calls
   (strcasecmp, strncasecmp, fls) is left out. On a libc without a
   <strings.h> this file declares nothing. */
#pragma once
#if __has_include_next(<strings.h>)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wgnu-include-next"
#include_next <strings.h>
#pragma clang diagnostic pop
#if !__has_include_next(<_strings.h>)
#pragma clang safe_c types
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wnullability-extension"

void bcopy(const void *__sized_by(n) _Nonnull s, void *__sized_by(n) _Nonnull d,
           size_t n);
void bzero(void *__sized_by(n) _Nonnull b, size_t n);
char *__null_terminated _Nullable index(
    const char *__null_terminated _Nonnull s, int c);
char *__null_terminated _Nullable rindex(
    const char *__null_terminated _Nonnull s, int c);
int ffs(int i);

#pragma clang diagnostic pop
#endif
#endif
