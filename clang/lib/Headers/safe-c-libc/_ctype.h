/* Apple's SDK declares the classification and case functions in <_ctype.h>,
   which its <ctype.h> and <xlocale/_ctype.h> include; on a libc with a
   <_ctype.h> they are restated here, writing nothing as ctype.h says, and
   ctype.h restates them for every other libc. Where Apple's header defines
   them inline, under its own condition copied here, each restatement takes
   its __DARWIN_CTYPE_TOP_inline, so the definition stays an inline one under
   C99 and GNU inline alike and no translation unit defines the function. On a
   libc without a <_ctype.h> this file declares nothing. */
#pragma once
#if __has_include_next(<_ctype.h>)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wgnu-include-next"
#include_next <_ctype.h>
#pragma clang diagnostic pop
#pragma clang safe_c types

#if !defined(_DONT_USE_CTYPE_INLINE_) &&                                       \
    (defined(_USE_CTYPE_INLINE_) || defined(__GNUC__) ||                        \
     defined(__cplusplus)) &&                                                  \
    !defined(_EXTERNALIZE_CTYPE_INLINES_)
#define __safec_ctype_inline __DARWIN_CTYPE_TOP_inline
#else
#define __safec_ctype_inline
#endif

__safec_ctype_inline int (isalnum)(int c) _Writes();
__safec_ctype_inline int (isalpha)(int c) _Writes();
__safec_ctype_inline int (isblank)(int c) _Writes();
__safec_ctype_inline int (iscntrl)(int c) _Writes();
__safec_ctype_inline int (isdigit)(int c) _Writes();
__safec_ctype_inline int (isgraph)(int c) _Writes();
__safec_ctype_inline int (islower)(int c) _Writes();
__safec_ctype_inline int (isprint)(int c) _Writes();
__safec_ctype_inline int (ispunct)(int c) _Writes();
__safec_ctype_inline int (isspace)(int c) _Writes()
    _Post(return == 0 || c != 0);
__safec_ctype_inline int (isupper)(int c) _Writes();
__safec_ctype_inline int (isxdigit)(int c) _Writes();
__safec_ctype_inline int (tolower)(int c) _Writes();
__safec_ctype_inline int (toupper)(int c) _Writes();

#undef __safec_ctype_inline
#endif
