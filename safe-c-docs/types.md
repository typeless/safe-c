# Library types

> This page is about Safe C, for C. Safe C++ needs no annotations: see the [Safe C++ guide](safe-cxx.md).

A C library's header says what its functions take and return, but not who frees what or how much memory a pointer
reaches. Safe C needs both, so out of the box it rejects most calls into a library it knows nothing about. A **types
file** supplies them without changing the library or your code, like a TypeScript `.d.ts` file.

```c
// safe-c-types/zlib.h
#pragma once                      // a second include restates nothing
#include_next <zlib.h>            // the library's own header, unchanged
#pragma clang safe_c types        // what follows is believed: one line to audit

const char *_Static zlibVersion(void);
int compress(Bytef *__counted_by(*destLen) dest, uLongf *destLen,
             const Bytef *__counted_by(sourceLen) source, uLong sourceLen);
```

Your program still writes `#include <zlib.h>`. `safecc` searches the types directories before the system headers, so it
finds the types file, which includes the real header and then declares each function again with the annotations it
lacks. That second declaration is what calls are checked against.

A library like FFmpeg, whose objects are made and freed by its own functions:

```c
// safe-c-types/libavutil/frame.h
#pragma once
#include_next <libavutil/frame.h>
#pragma clang safe_c types

void av_frame_free(AVFrame *_Owned _Nullable *_Empties frame);
AVFrame *_Owned _Nullable av_frame_alloc(void)
    __attribute__((malloc(av_frame_free, 1)));
```

A program then writes `AVFrame *__single _Owned _Nullable f = av_frame_alloc();` and `av_frame_free(&f);`. Leaving out
the free, using `f` after it, or freeing it with `free()` does not compile. (`__single` because the library stores a
plain pointer in `f`: a local pointer otherwise carries bounds.)

A struct the library defines is described by restating it, field for field, with its pointers annotated. zlib's
stream, in [zlib.h](../safe-c-types/zlib.h):

```c
struct _View z_stream_s {
    z_const Bytef *_Nullable __counted_by(avail_in) next_in;
    uInt     avail_in;
    ...
};
```

The compiler checks that every field has the library's name, type and size, and differs only in its annotations; then
the library's own struct takes them. This is accepted in any C version, C89 to C23, and only for a struct from a system
header, so the program itself stays plain C. Then `inflate` can be called from checked code: setting `avail_in`
without `next_in` does not compile, and reading past `avail_out` stops at run time.

## Where safecc looks

1. `~/.safe-c/types/`: your own, searched first, so it can add a library or replace a bundled file.
2. `share/safe-c-types/` in the installed package: the ones in this repo's [safe-c-types](../safe-c-types).

A project can pass its own with `-I path/to/types`.

## Writing one

Declare again every function your programs call. Each declaration says:

| Write | Meaning |
|---|---|
| the declaration as it is | frees nothing, keeps no pointer past the call, returns a borrow of its first pointer argument (or a number) |
| `T *_Owned` result | the caller owns the result and frees it with `free()` |
| `T *_Owned` result with `__attribute__((malloc(lib_free, 1)))` | the caller owns the result and frees it with `lib_free`, not `free()` |
| `T *_Owned _Nullable *_Empties p` parameter | the function frees `*p` and sets it to null, as FFmpeg's `av_frame_free(&f)` does |
| `T *_Owned` parameter | the function takes ownership (frees it, or keeps it until another call frees it) |
| `T *_Static` result | the result points at storage that lives as long as the program, such as a version string |
| `_Until_next_call` after the declaration | the result points into the library's own buffer, which its next call may change (`dlerror`, `inet_ntoa`; the compiler already knows `getenv` and `strerror`). A read-only call (`strcmp`, `strlen`) does not end it |
| `__counted_by(n)` on a pointer | the function reads or writes `n` elements there; Safe C checks the buffer is that big before the call |
| `_Nullable` | may be null (otherwise never null) |
| `__attribute__((unavailable("use f2")))` | calling it is an error that names the replacement (`deprecated` makes it a warning) |

A function the compiler already has a contract for (`malloc`, `fopen`, the rest of the C library it knows) cannot be
declared again with different annotations.

When a library header includes another of the library's headers that has a types file, include that types file first,
before `#include_next` (see [libavcodec/avcodec.h](../safe-c-types/libavcodec/avcodec.h)). A header the library's
header reaches itself with `#include "..."` is found in its own directory, skipping the types file, so its calls are
rejected, not let through. One it reaches with `#include <...>` finds the types file, which gives its contracts whatever
header includes it: a types file found outside the system directories is not a system header from
`#pragma clang safe_c types` on, as after `#pragma clang safe_c header`, though a system header includes it.

Only a header that says `#pragma clang safe_c types` is believed. The same declaration or restated struct anywhere
else is an error, and a plain redeclaration there gives no contract, so `grep "safe_c types"` lists every one, as
`grep __unsafe` lists every trusted function. A C library function the compiler knows without a header, such as
`abs`, counts as declared by a system header. (Until 2026-12-08 a contract on a declaration after the library's was
believed, because the compiler compared the two types after copying the contract onto both. Until 2026-11-30 a program's own file could restate `struct tm` with an
`_Owned` field and free what `gmtime_r` set; the fifth round of outside test programs found it.)

A types file is trusted, like an `__unsafe` function: if it says a function frees nothing and the function does free, a
use after free compiles. Write each declaration from the library's documentation, and add a test program.

Every library function a Safe C file calls or takes the address of, other than the C library's, needs a types file,
whether or not it takes a pointer: a call to one that no types file describes is an error
(`library-undescribed-function`), outside `__unsafe`. Without one, nothing says what the function needs from its
arguments, so nothing shows that the call cannot reach undefined behavior. The C library's functions are checked by the
compiler's own rules instead; the compiler counts as the C library any function a header under `/usr/include` declares,
so a library installed there (zlib, sqlite) needs no types file yet.

A types file adds contracts to declarations a system header or a `#pragma clang safe_c legacy` header makes, so the
library's own header is not changed: include it, then redeclare. A function that no such header declares before the
types file does is an error there (safec.h, which comes before glibc's headers, excepted), as is a function body. Such
a header declares functions that are not compiled as Safe C, so a Safe C file cannot define one, inside `__unsafe` too:
its callers that see only the header would not meet what the definition assumes (a contract, a bound), and a call that
names the header's declaration is checked against the library's facts, not against the definition. A Safe C function is declared in a
Safe C header, where every caller's link checks its type. A Safe C file that defines a function or variable is
checked when the program links: it does not link with a Safe C file that uses the name through such a header (the linker
names `__safec_defined_in_safe_c_and_used_as_library.<linker name>`; ELF, and Mach-O on arm64 and x86_64). A header found in a system
include directory (`-isystem`) is a library header; `#pragma clang safe_c header` makes the rest of the header Safe C code
wherever it is found, so a Safe C library's headers carry it as their first line, each nested header its own. Not checked: a definition in a shared
library the program loads, a definition compiled as plain C, and a call the compiler makes without a declaration (a
struct copy through `memcpy`). (Until 2026-12-09 such a definition linked, and its callers skipped its `_Pre` or used
the libc's facts about the name, such as `getchar`'s range.)

## Testing one

Each library has programs in [safe-c-types/tests](../safe-c-types/tests): `zlib.c` builds against the system's own
`zlib.h`, links with `-lz` and runs; a program whose first line is `// stops:` must stop at a Safe C check (here, a
length larger than the buffer). `bash safe-c-types/check.sh` runs them; it is the `types` gate in `check-all.sh`.

## Limits

- **A struct whose buffer lengths are not a field** (FFmpeg's `AVFrame.data[i]`, `linesize[i]` bytes per row for a
  number of rows) cannot be described; read it in an `__unsafe` function.
- **`_Empties` owner out parameters** are for declarations only: a function body with one is not yet checked, so it must
  be `__unsafe`.
