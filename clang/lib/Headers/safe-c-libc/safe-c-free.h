/* free, which a libc can declare in more than one header: every libc's
   <stdlib.h>, picolibc's <string.h>, and outside the headers described so far
   picolibc's <wchar.h> and musl's <sched.h>. The types file of each described
   header includes this file where its libc declares free, so free is restated
   once whichever header comes first. Its pointer is __unsafe_indexable on
   every libc, as Apple writes it, so a string or an array is freed without
   a conversion, and _Nullable, since free accepts a null pointer. */
#pragma once
#pragma clang safe_c types
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wnullability-extension"

void (free)(void *_Nullable __unsafe_indexable p) _Writes();

#pragma clang diagnostic pop
