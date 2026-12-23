# safe-c-types

Annotations for popular C libraries, so Safe C programs can call them. Like TypeScript's DefinitelyTyped, but for C
headers: each file here sits at the same include path as a library's real header, includes the real one unchanged, and
redeclares its functions with what the header leaves unsaid (who frees what, how many bytes a pointer reaches, what may
be null, how long a returned pointer lives).

```c
// safe-c-types/zstd.h
#include_next <zstd.h>             // the library's own header, unchanged, on every include
#ifndef SAFEC_TYPES_ZSTD_H          // the restatements, once
#define SAFEC_TYPES_ZSTD_H
#pragma clang safe_c types         // everything below is believed: the one line to audit
ZSTD_CCtx *_Owned _Nullable ZSTD_createCCtx(void) __attribute__((malloc(ZSTD_freeCCtx, 1)));
#endif
```

Your program keeps writing `#include <zstd.h>`. Without a types file, Safe C rejects most calls into a library, since it
cannot tell who frees the result.

## Using it

`safecc` already searches this directory (installed as `share/safe-c-types/`), so pass the library's flags as usual.
Give the library's own include directory as `-isystem`, not `-I`, so only the types file's declarations count as the
contract:

```sh
safecc app.c $(pkg-config --cflags libcurl | sed 's/-I/-isystem /g') $(pkg-config --libs libcurl)
```

From a source checkout, the same with the built compiler:

```sh
build.noindex/bin/clang -fsafe-c -I safe-c-types -isystem /opt/homebrew/include app.c -lzstd
```

To add a library or override a bundled file, put your own under `~/.safe-c/types/` (searched first) or pass
`-I your/types` before the others.

## What is covered

Each file annotates the commonly used part of a library, not its whole API. A function a file leaves out is not let
through unchecked: calling it is a compile error ("has no ownership contract") until someone writes its declaration,
or you call it from an `__unsafe` function.

| Library | Include | Covers |
|---|---|---|
| zlib | `<zlib.h>` | `compress`/`uncompress`, `z_stream` inflate/deflate, checksums |
| FFmpeg | `<libavcodec/avcodec.h>`, `<libavformat/avformat.h>`, `<libavutil/frame.h>` | contexts, packets, frames, demuxing |
| OpenSSL | `<openssl/evp.h>`, `bio.h`, `err.h`, `rand.h`, `ssl.h` | EVP digests, AES CBC/CTR, `RAND_bytes`, errors, BIO, SSL basics |
| libcurl | `<curl/curl.h>` | easy init/perform/cleanup, `curl_slist` (options go through an `__unsafe` wrapper: `curl_easy_setopt` is variadic) |
| SQLite | `<sqlite3.h>` | open/close_v2, prepare/step/finalize, bind, column getters |
| PCRE2 | `<pcre2.h>` (8-bit) | compile, match data, match, ovector, error messages |
| libuv | `<uv.h>` | errors, default loop, `uv_buf_t`, cwd/env, system queries (no handles yet) |
| libevent | `<event2/event.h>`, `<event2/buffer.h>` | `event_base`, `evbuffer` |
| zstd | `<zstd.h>` | one-shot and context compress/decompress |
| LZ4 | `<lz4.h>` | block compress/decompress |
| bzip2 | `<bzlib.h>` | buffer-to-buffer compress/decompress |
| Expat | `<expat.h>` | parser create/free, `XML_Parse`, error position (no handlers yet) |
| libyaml | `<yaml.h>` | parser, events, documents from a static string |
| libwebp | `<webp/decode.h>`, `<webp/encode.h>` | RGBA decode/encode, `WebPFree` |
| libpng | `<png.h>` | signature check, simplified-read header and free |
| libjpeg | `<jpeglib.h>` | decompress setup from memory, header, start/finish |
| FreeType | `FT_FREETYPE_H` | library init/done (faces need ordering rules not expressible yet) |
| ncurses | `<curses.h>`, `<ncurses.h>` | windows, window forms of output, `printw` family |
| SDL2 | `<SDL2/SDL.h>`, `<SDL.h>` | init/quit, error string, events (windows need ordering rules) |

Each file's header comment lists what it leaves out and why.

## Contributing a library

1. Create the file at the library's include path (`safe-c-types/curl/curl.h` for `<curl/curl.h>`), starting with
   `#pragma once`, `#include_next` and `#pragma clang safe_c types`. The types gate (`check.sh`) fails on a file
   without a guard: a second include would restate every declaration again, and a second restatement of a C library
   builtin such as `memcmp` is an error. A library whose header adds a section on a later include (zstd's and lz4's
   static-only part, after `#define ZSTD_STATIC_LINKING_ONLY`) needs `#include_next` on every include, so its types
   file keeps `#include_next` first and puts the rest in an `#ifndef SAFEC_TYPES_<NAME>_H` guard, as `zstd.h` does.
2. Redeclare each function people call, with annotations taken from the library's documentation. Cite the header line
   or doc sentence for every non-obvious ownership or lifetime claim. If the docs do not settle it, leave the function
   out: a missing declaration is a compile error, a wrong one is a memory-safety hole.
3. Restate a struct field for field to annotate its pointers; the compiler rejects a restatement that differs from the
   library's struct in anything but annotations.
4. Add a program to `tests/` that uses it correctly, and one whose first line is `// stops:` that misuses it.
   `bash safe-c-types/check.sh` builds and runs them.

The annotation reference and the rules for types files are in [safe-c-docs/types.md](../safe-c-docs/types.md).
