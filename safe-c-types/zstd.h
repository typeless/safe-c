/* zstd's one-shot and context API. Line numbers are zstd 1.5's zstd.h. The
   contexts are opaque and zstd's own: made by ZSTD_createCCtx/DCtx, freed by
   the matching free, which takes the owner itself (zstd passes the pointer,
   not its address, so there is no _Empties form: the variable is moved-from). */
#include_next <zstd.h>
#ifndef SAFEC_TYPES_ZSTD_H
#define SAFEC_TYPES_ZSTD_H
#pragma clang safe_c types

/* :119-128 a version number and a string literal-backed version string. */
unsigned ZSTD_versionNumber(void);
const char *_Static ZSTD_versionString(void);

/* :160 "into already allocated dst" (dstCapacity bytes), reads srcSize bytes
   at src; returns a size or an error code (test with ZSTD_isError). A null
   buffer is only meaningful with size 0, which a counted pointer allows only
   when _Nullable, so neither is declared nullable here. */
size_t ZSTD_compress(void *__sized_by(dstCapacity) dst, size_t dstCapacity,
                     const void *__sized_by(srcSize) src, size_t srcSize,
                     int compressionLevel);

/* :173 "dstCapacity is an upper bound of originalSize to regenerate", reads
   compressedSize bytes at src. */
size_t ZSTD_decompress(void *__sized_by(dstCapacity) dst, size_t dstCapacity,
                       const void *__sized_by(compressedSize) src,
                       size_t compressedSize);

/* :205 reads at most srcSize bytes at src (a frame header). Returns the size
   or ZSTD_CONTENTSIZE_UNKNOWN / ZSTD_CONTENTSIZE_ERROR (:203). */
unsigned long long ZSTD_getFrameContentSize(const void *__sized_by(srcSize) src,
                                            size_t srcSize);
size_t ZSTD_findFrameCompressedSize(const void *__sized_by(srcSize) src,
                                    size_t srcSize);

/* :250 :259 :261 :262 :263 plain numbers, and an error name that is a
   string literal in zstd's own table (never freed, never changes). */
size_t ZSTD_compressBound(size_t srcSize);
unsigned ZSTD_isError(size_t result);
const char *_Static ZSTD_getErrorName(size_t result);
int ZSTD_minCLevel(void);
int ZSTD_maxCLevel(void);

/* :282 "compatible with NULL pointer". The result is the caller's to free
   with ZSTD_freeCCtx. */
size_t ZSTD_freeCCtx(ZSTD_CCtx *_Owned _Nullable cctx);
ZSTD_CCtx *_Owned _Nullable ZSTD_createCCtx(void)
    __attribute__((malloc(ZSTD_freeCCtx, 1)));

/* :305 "accept NULL pointer". */
size_t ZSTD_freeDCtx(ZSTD_DCtx *_Owned _Nullable dctx);
ZSTD_DCtx *_Owned _Nullable ZSTD_createDCtx(void)
    __attribute__((malloc(ZSTD_freeDCtx, 1)));

/* :292 and :312 as ZSTD_compress and ZSTD_decompress, with a context that
   the caller keeps (zstd keeps nothing of dst or src past the call). */
size_t ZSTD_compressCCtx(ZSTD_CCtx *cctx,
                         void *__sized_by(dstCapacity) dst, size_t dstCapacity,
                         const void *__sized_by(srcSize) src, size_t srcSize,
                         int compressionLevel);
size_t ZSTD_decompressDCtx(ZSTD_DCtx *dctx,
                           void *__sized_by(dstCapacity) dst, size_t dstCapacity,
                           const void *__sized_by(srcSize) src, size_t srcSize);

/* No pointers, and any thread may call them. Constants and tables: these compute from their arguments alone. */
ZSTD_ErrorCode ZSTD_getErrorCode(size_t);
int ZSTD_defaultCLevel(void);
ZSTD_bounds ZSTD_cParam_getBounds(ZSTD_cParameter);
ZSTD_bounds ZSTD_dParam_getBounds(ZSTD_dParameter);
size_t ZSTD_CStreamInSize(void);
size_t ZSTD_CStreamOutSize(void);
size_t ZSTD_DStreamInSize(void);
size_t ZSTD_DStreamOutSize(void);
#endif
