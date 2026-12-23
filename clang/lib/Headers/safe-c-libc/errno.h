/* The C library's <errno.h>: the function whose call 'errno'
   expands to (glibc's and musl's __errno_location, Solaris's ___errno)
   returns the address of a variable each thread has its own copy of
   (_Thread_variable) and writes nothing (_Writes()), which no libc header
   says. Apple and picolibc declare theirs in <sys/errno.h> alone, so
   sys/errno.h restates it instead; FreeBSD in both. Another libc needs its
   own function here before Safe C code can use errno. Without an <errno.h>
   this file declares nothing. */
#pragma once
#if __has_include_next(<errno.h>)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wgnu-include-next"
#include_next <errno.h>
#pragma clang diagnostic pop
#pragma clang safe_c types

#if defined(__sun)
int *(___errno)(void) _Writes() _Thread_variable;
#elif defined(__FreeBSD__)
int *(__error)(void) _Writes() _Thread_variable;
#elif !defined(__APPLE__) && !defined(__PICOLIBC__)
int *(__errno_location)(void) _Writes() _Thread_variable;
#endif

#endif
