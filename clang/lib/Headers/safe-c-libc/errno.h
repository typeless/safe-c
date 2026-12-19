/* The C library's <errno.h> on every libc: the function whose call 'errno'
   expands to (glibc's and musl's __errno_location) writes nothing
   (_Writes()), so reading errno keeps what the prover knows, which no libc
   header says. Apple declares its __error in <sys/errno.h>, so sys/errno.h
   restates it instead, and picolibc names no such function. On a libc
   without an <errno.h> this file declares nothing. */
#pragma once
#if __has_include_next(<errno.h>)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wgnu-include-next"
#include_next <errno.h>
#pragma clang diagnostic pop
#pragma clang safe_c types

#if !defined(__APPLE__) && !defined(__PICOLIBC__)
int *(__errno_location)(void) _Writes();
#endif

#endif
