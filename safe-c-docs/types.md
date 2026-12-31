# Using C libraries

> This page is for C. For C++ see [Using C++ libraries](libraries-cxx.md).

A C library's header declares what its functions take and return, but not who frees what or how much memory a pointer
reaches. Safe C needs both, so by default it rejects most calls into a library with no types file. A **types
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
the library's own struct takes them, with what the types file says of the struct itself (`struct _View`, `_Invariant`). This
is accepted in any C version, C89 to C23, and only in a types file, so the program itself stays plain C. Then `inflate` can be called from checked code: setting `avail_in`
without `next_in` does not compile, and reading past `avail_out` stops at run time.

A struct with no tag, such as nginx's `typedef struct { size_t len; u_char *data; } ngx_str_t;`, is restated by its
typedef, with the same rules:

```c
typedef struct {
  size_t len;
  u_char *__counted_by(len) data;
} ngx_str_t;
```

## Your own headers

A types file can describe a header of the program, too, so that the header stays as other compilers and other projects
read it:

```c
// safe-c/buf.h
#pragma once
#include "../src/buf.h"
#pragma clang safe_c types

struct buf {
    int len;
    int cap;
    int *__counted_by(cap) _Owned _Nullable p;
} _Invariant(0 <= len && len <= cap);
```

Unlike a library, the program is checked against this: a write to `cap` without `p`, or one that breaks the invariant, does
not compile.

- Give it to every file of the program, for example with `-include safe-c/buf.h`: a file that includes only `src/buf.h` is
  checked without the annotations.
- It comes before the first use of the struct. An `inline` function in the same header that uses the struct is such a use.
- A field annotated in the header is restated with the same annotations.

### A source file's own declarations

A struct or a `static` function that a `.c` file defines itself is described in a types file of its own, passed with
`-include` for that file. The types file comes first, and the source stays plain C:

```c
// safe-c/buf.c.h, passed as: -include safe-c/buf.c.h buf.c
#include <stddef.h>
#pragma clang safe_c types

struct _View buf { int *__counted_by(len) p; size_t len; };
static int sum(const int *__counted_by(n) p, size_t n);
```

```c
// buf.c
struct buf { int *p; size_t len; };
static int sum(const int *p, size_t n) { int s = 0; for (size_t i = 0; i < n; i++) s ^= p[i]; return s; }
```

The compiler checks the definition against the types file: a struct must have the same fields, types and layout, and a
parameter annotated in the source must say the same as the types file. Both are then checked as if annotated in place.

## Libraries with a types file

Shipped in [safe-c-types](../safe-c-types) and used without any setup: `bzlib.h`, `curl/curl.h`, `curses.h`, `event2/buffer.h`, `event2/event.h`, `expat.h`, `freetype/freetype.h`, `jpeglib.h`, `libavcodec/avcodec.h`, `libavcodec/packet.h`, `libavformat/avformat.h`, `libavutil/frame.h`, `lz4.h`, `ncurses.h`, `openssl/bio.h`, `openssl/err.h`, `openssl/evp.h`, `openssl/rand.h`, `openssl/ssl.h`, `pcre2.h`, `png.h`, `SDL.h`, `SDL2/SDL.h`, `sqlite3.h`, `uv.h`, `webp/decode.h`, `webp/encode.h`, `webp/types.h`, `yaml.h`, `zlib.h`, `zstd.h`.

A call into a library not listed here is an error that names the types file to add (`~/.safe-c/types/<header>`).

## Where safecc looks

1. `~/.safe-c/types/`: your own, searched first, so it can add a library or replace a bundled file.
2. `share/safe-c-types/` in the installed package: the ones in this repo's [safe-c-types](../safe-c-types).

A project can pass its own with `-I path/to/types`.

## Writing one

Declare again every function your programs call, with the same [annotations](annotations.md) you use in your own code. A few things
matter only for a library:

| Write | Meaning |
|---|---|
| the declaration as it is | doesn't free anything or keep a pointer past the call, returns a borrow of its first pointer argument (or a number) |
| `__attribute__((malloc(lib_free, 1)))` on a `T *_Owned` result | the caller frees the result with `lib_free`, not `free()` |
| `_Thread_variable` after a function's or a variable's declaration | the result points at a number each thread has its own copy of, as `errno`'s function does, or the variable is one. Safe C uses it only by name (`errno = 0`), doesn't make a pointer to it, and lets any call change it |
| `__attribute__((unavailable("use f2")))` | calling it is an error that names the replacement (`deprecated` makes it a warning) |

A function the compiler already has a contract for (`malloc`, `fopen`, the rest of the C library) cannot be
declared again with different annotations.

When a library header includes another of the library's headers that has a types file, include that types file first,
before `#include_next` (see [libavcodec/avcodec.h](../safe-c-types/libavcodec/avcodec.h)). A header the library's
header reaches itself with `#include "..."` is found in its own directory, skipping the types file, so its calls are
rejected, not let through. One it reaches with `#include <...>` finds the types file, which gives its contracts whatever
header includes it: a types file found outside the system directories is not a system header from
`#pragma clang safe_c types` on, though a system header includes it.

Only a header that says `#pragma clang safe_c types` is believed. The same declaration or restated struct anywhere
else is an error, and a plain redeclaration there doesn't give a contract, so `grep "safe_c types"` lists every one, as
`grep __unsafe` lists every trusted function. A C library function the compiler knows without a header, such as
`abs`, counts as declared by a system header. (Until 2026-12-08 a contract on a declaration after the library's was
believed, because the compiler compared the two types after copying the contract onto both. Until 2026-11-30 a program's own file could restate `struct tm` with an
`_Owned` field and free what `gmtime_r` set; the fifth round of outside test programs found it.)

A types file may also give a function `_Pre`, `_Post`, `_Writes` and `_WritesZero` (annotations.md), for a library or for a
program's own legacy code.

A types file is trusted, like an `__unsafe` function: if it declares that a function doesn't free anything and the function does free, a
use after free compiles. Write each declaration from the library's documentation, and add a test program.

A function with proven bounds (`__bounds_proven` or `-fsafe-c-bounds=proven`) may call or take the address of a library
function only if a types file describes it, whether or not it takes a pointer: a call to one that no types file describes
is an error (`library-undescribed-function`), outside `__unsafe`. Without one, nothing says what the function needs from
its arguments, so nothing shows that the call cannot reach undefined behavior. The C library's functions are the
exception: the compiler's own rules check them. The compiler counts as the C library any function a header under
`/usr/include` declares, so a library installed there (zlib, sqlite) doesn't need a types file yet.

A types file adds contracts to declarations a system header or a `#pragma clang safe_c legacy` header makes, so the
library's own header is not changed: include it, then redeclare. A function that no such header declares before the
types file does is an error there (safec.h, which comes before glibc's headers, excepted), as is a function body. Such
a header declares functions that are not compiled as Safe C, so a Safe C file cannot define one, inside `__unsafe` too:
its callers that see only the header would not meet what the definition assumes (a contract, a bound), and a call that
names the header's declaration is checked against the library's facts, not against the definition. (A file may define
a function that only a header marked `legacy` declares; no Safe C file can call it through that header.) A Safe C
function is declared in a Safe C header, where every caller's link checks its type. A Safe C file that defines a function or variable is
checked when the program links: it does not link with a Safe C file that uses the name through such a header (the linker
names `__safec_defined_in_safe_c_and_used_as_library.<linker name>`; ELF, and Mach-O on arm64 and x86_64). A header found in a system
include directory (`-isystem`) is a library header, so include a Safe C library's headers with `-I`. Not checked: a definition in a shared
library the program loads, a definition compiled as plain C, and a call the compiler makes without a declaration (a
struct copy through `memcpy`). (Until 2026-12-09 such a definition linked, and its callers skipped its `_Pre` or used
the libc's facts about the name, such as `getchar`'s range.)

## Keep your own header clean

Safe C programs can use your library without annotations in its public header. Put them in a types file next to it.
People who don't use Safe C never see them.

```c
// include/box.h: plain C, what your users read
typedef struct box box;
box *box_new(const int *values, size_t count);
int box_sum(const box *b);
void box_free(box *b);
```

```c
// types/box.h: the same functions, for Safe C
#include_next <box.h>
#pragma clang safe_c types

void box_free(box *_Owned _Nullable b);
box *_Owned _Nullable box_new(const int *__counted_by(count) values, size_t count)
    __attribute__((malloc(box_free, 1)));
int box_sum(const box *b);
```

Programs that use the library build with the types folder first:

```sh
safecc -I types -isystem include app.c -lbox -o app
```

Now a double free of a `box` or a leak is a compile error, a count larger than the array is caught, and the header hasn't
changed.

- Include the header as `<box.h>`. With quotes, the compiler may find the plain header first and skip the types file.
- `box.c` itself is not compiled as Safe C this way: nothing checks that it does what the types file says. To compile it
  as Safe C, put the annotations in the header instead.

## Testing one

Each library has programs in [safe-c-types/tests](../safe-c-types/tests): `zlib.c` builds against the system's own
`zlib.h`, links with `-lz` and runs; a program whose first line is `// stops:` must stop at a Safe C check (here, a
length larger than the buffer). `bash safe-c-types/check.sh` runs them; it is the `types` gate in `check-all.sh`.

## Limits

- **A struct whose buffer lengths are not a field** (FFmpeg's `AVFrame.data[i]`, `linesize[i]` bytes per row for a
  number of rows) cannot be described; read it in an `__unsafe` function.
- **`_Empties` owner out parameters** are for declarations only: a function body with one is not yet checked, so it must
  be `__unsafe`.
