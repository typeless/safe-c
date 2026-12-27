/* zunported.h: the zlib functions the Safe C inflate and deflate call that are not
   ported (adler32.c, crc32.c and zutil.c are compiled as plain C).

   Safe C checks at link time that a function a Safe C file calls was itself
   compiled as Safe C, with the same type. These were not, so they are
   declared here first, in a header marked legacy: Safe C trusts them as
   declared. Callers are still held to the declarations: a buffer passed to
   adler32() or crc32() must hold len bytes. zutil.h gives zcalloc and zcfree
   their contracts; under Safe C, zlib.h leaves out its own declarations of
   the others. */
#ifndef ZUNPORTED_H
#define ZUNPORTED_H
#pragma clang safe_c legacy

ZEXTERN uLong ZEXPORT adler32(uLong adler, const Bytef *_Nullable __counted_by(len) buf,
                                uInt len) _Writes();
ZEXTERN uLong ZEXPORT crc32(uLong crc, const Bytef *_Nullable __counted_by(len) buf,
                                uInt len) _Writes();
/* (deflate's gzip header CRC) */
ZEXTERN uLong ZEXPORT crc32_z(uLong crc, const Bytef *_Nullable __counted_by(len) buf,
                              z_size_t len) _Writes();

/* zutil.h's default allocator, for when the application gives none */
#if defined(ZLIB_INTERNAL) && !defined(Z_SOLO)
voidpf _Nullable ZLIB_INTERNAL zcalloc(voidpf _Nullable opaque, unsigned items, unsigned size);
void ZLIB_INTERNAL zcfree(voidpf _Nullable opaque, voidpf ptr);
#endif

/* zutil.c's error strings (deflate's ERR_MSG) */
#if defined(ZLIB_INTERNAL)
extern z_const char * const z_errmsg[10];
#endif

#endif
