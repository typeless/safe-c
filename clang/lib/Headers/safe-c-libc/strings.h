/* The C library's <strings.h> on every libc, with the annotations Apple's SDK
   writes in _strings.h. A libc with a <_strings.h> (Apple's) declares these
   there and its <string.h> includes it without <strings.h>, so _strings.h
   restates them instead. A function no gate program calls (strcasecmp,
   strncasecmp, fls) is left out. On a libc without a <strings.h> this file
   declares nothing. */
#pragma once
#if __has_include_next(<strings.h>)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wgnu-include-next"
#include_next <strings.h>
#pragma clang diagnostic pop
#if !__has_include_next(<_strings.h>)
#pragma clang safe_c types

void bcopy(const void *__sized_by(n) s, void *__sized_by(n) d, size_t n);
void bzero(void *__sized_by(n) b, size_t n);
char *__null_terminated index(const char *__null_terminated s, int c);
char *__null_terminated rindex(const char *__null_terminated s, int c);
int ffs(int i);
#endif
#endif
