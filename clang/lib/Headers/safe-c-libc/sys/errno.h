/* Apple's SDK declares __error, the function whose call 'errno' expands to,
   in <sys/errno.h>, which its <errno.h> includes and a program may include
   alone; it writes nothing, as errno.h says, and is restated here, keyed on
   __APPLE__, while errno.h restates glibc's and musl's __errno_location. On a
   libc without a <sys/errno.h> this file declares nothing. */
#pragma once
#if __has_include_next(<sys/errno.h>)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wgnu-include-next"
#include_next <sys/errno.h>
#pragma clang diagnostic pop
#pragma clang safe_c types

#if defined(__APPLE__)
int *(__error)(void) _Writes();
#endif

#endif
