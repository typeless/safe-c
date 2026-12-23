/* Apple's SDK declares ctermid in <_ctermid.h>, which both its <stdio.h>
   and its <unistd.h> include. The buffer's bound is Apple's own macro: its
   <stdio.h> defines it as L_ctermid characters or null before the include,
   and without it the buffer is '__unsafe_indexable'. The buffer is
   _Nullable, since POSIX lets ctermid use its own. stdio.h restates ctermid
   for every other libc. On a libc without a <_ctermid.h> this file declares
   nothing. */
#pragma once
#if __has_include_next(<_ctermid.h>)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wgnu-include-next"
#include_next <_ctermid.h>
#pragma clang diagnostic pop
#pragma clang safe_c types
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wnullability-extension"

char *__null_terminated ctermid(char *_LIBC_COUNT__L_CTERMID _Nullable s);

#pragma clang diagnostic pop
#endif
