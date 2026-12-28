/* The C library's <ctype.h> on every libc: each classification and case
   function writes nothing (_Writes(), so a call keeps what the prover knows
   but errno), which no libc header says. A libc with a <_ctype.h> (Apple's)
   declares them there, so _ctype.h restates them instead. On a libc without
   a <ctype.h> this file declares nothing. */
#pragma once
#if __has_include_next(<ctype.h>)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wgnu-include-next"
#include_next <ctype.h>
#pragma clang diagnostic pop
#pragma clang safe_c types

#if !__has_include_next(<_ctype.h>)
int (isalnum)(int c) _Writes();
int (isalpha)(int c) _Writes();
int (isblank)(int c) _Writes();
int (iscntrl)(int c) _Writes();
int (isdigit)(int c) _Writes();
int (isgraph)(int c) _Writes();
int (islower)(int c) _Writes();
int (isprint)(int c) _Writes();
int (ispunct)(int c) _Writes();
int (isspace)(int c) _Writes() _Post(return == 0 || c != 0);
int (isupper)(int c) _Writes();
int (isxdigit)(int c) _Writes();
int (tolower)(int c) _Writes();
int (toupper)(int c) _Writes();
#endif

#endif
