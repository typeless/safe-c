// Safe C types for zlib: for each function, what it frees, keeps, and reads
// or writes. The header itself is zlib's own, unchanged.
#pragma once
#include_next <zlib.h>
#pragma clang safe_c types

/* zlib's stream, field for field, with what each buffer holds: inflate and
   deflate read avail_in bytes at next_in and write avail_out at next_out, and
   move both on together. Setting one without the other does not compile. The
   buffers are borrowed, so a stream is a '_View': it ends before they do. */
struct _View z_stream_s {
    z_const Bytef *_Nullable __counted_by(avail_in) next_in;
    uInt     avail_in;
    uLong    total_in;

    Bytef    *_Nullable __counted_by(avail_out) next_out;
    uInt     avail_out;
    uLong    total_out;

    z_const char *_Static _Nullable msg;
    struct internal_state FAR *_Unchecked _Nullable state;

    alloc_func _Nullable zalloc;
    free_func  _Nullable zfree;
    voidpf     _Unchecked _Nullable opaque;

    int     data_type;
    uLong   adler;
    uLong   reserved;
};

int inflateInit_(z_streamp strm, const char *_Static version, int stream_size);
int inflate(z_streamp strm, int flush);
int inflateEnd(z_streamp strm);
int deflateInit_(z_streamp strm, int level, const char *_Static version,
                 int stream_size);
int deflate(z_streamp strm, int flush);
int deflateEnd(z_streamp strm);

const char *_Static zlibVersion(void);
/* zError is left out: it indexes its message table with no range check
   (zlib 1.2.12), so zError(1000) reads past it (memory round 13). */
uLong compressBound(uLong sourceLen);
int compress(Bytef *__counted_by(*destLen) dest, uLongf *destLen,
             const Bytef *__counted_by(sourceLen) source, uLong sourceLen);
int compress2(Bytef *__counted_by(*destLen) dest, uLongf *destLen,
              const Bytef *__counted_by(sourceLen) source, uLong sourceLen,
              int level);
int uncompress(Bytef *__counted_by(*destLen) dest, uLongf *destLen,
               const Bytef *__counted_by(sourceLen) source, uLong sourceLen);
uLong adler32(uLong adler, const Bytef *_Nullable __counted_by(len) buf, uInt len);
uLong crc32(uLong crc, const Bytef *_Nullable __counted_by(len) buf, uInt len);
