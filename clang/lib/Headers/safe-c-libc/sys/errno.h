/* Apple's SDK and FreeBSD declare __error, the function whose call 'errno'
   expands to, in <sys/errno.h>, which a program may include alone, and
   picolibc declares errno there; they are restated here, as errno.h restates
   the other libcs'. On a libc without a <sys/errno.h> this file declares
   nothing. */
#pragma once
#if __has_include_next(<sys/errno.h>)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wgnu-include-next"
#include_next <sys/errno.h>
#pragma clang diagnostic pop
#pragma clang safe_c types

#if defined(__APPLE__) || defined(__FreeBSD__)
int *(__error)(void) _Writes() _Thread_variable;
#elif defined(__PICOLIBC__) && defined(__PICOLIBC_ERRNO_FUNCTION)
int *(__PICOLIBC_ERRNO_FUNCTION)(void) _Writes() _Thread_variable;
#elif defined(__PICOLIBC__) && defined(__THREAD_LOCAL_ERRNO)
extern __THREAD_LOCAL_ERRNO int errno _Thread_variable;
#elif defined(__PICOLIBC__) && defined(NEWLIB_THREAD_LOCAL_ERRNO)
extern NEWLIB_THREAD_LOCAL_ERRNO int errno _Thread_variable;
#endif

#endif
