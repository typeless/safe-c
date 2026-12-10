/* Apple's SDK declares bcopy, bzero, index, rindex and ffs in <_strings.h>,
   which its <string.h> includes without <strings.h>, and which is all its
   <strings.h> declares; on a libc with a <_strings.h> they are restated here,
   and strings.h restates them for every other libc. On a libc without one
   this file declares nothing. Left out as in strings.h. */
#pragma once
#if __has_include_next(<_strings.h>)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wgnu-include-next"
#include_next <_strings.h>
#pragma clang diagnostic pop
#pragma clang safe_c types

void bcopy(const void *__sized_by(n) s, void *__sized_by(n) d, size_t n);
void bzero(void *__sized_by(n) b, size_t n);
char *__null_terminated index(const char *__null_terminated s, int c);
char *__null_terminated rindex(const char *__null_terminated s, int c);
int ffs(int i);
#endif
