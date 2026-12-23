/* LZ4's block API. Line numbers are lz4 1.10's lz4.h. Sizes are ints, so a
   negative size is the caller's bug, which the bound check on the buffer
   rejects. Streaming contexts (LZ4_createStream) are left out. */
#include_next <lz4.h>
#ifndef SAFEC_TYPES_LZ4_H
#define SAFEC_TYPES_LZ4_H
#pragma clang safe_c types

/* :143 a string literal in the library. */
const char *_Static LZ4_versionString(void);
int LZ4_versionNumber(void);

/* :191 "Compresses 'srcSize' bytes from buffer 'src' into already allocated
   'dst' buffer of size 'dstCapacity'." and "never writes outside 'dst'
   buffer, nor read outside 'source' buffer". Keeps neither pointer. */
int LZ4_compress_default(const char *__sized_by(srcSize) src,
                         char *__sized_by(dstCapacity) dst,
                         int srcSize, int dstCapacity);

/* :232 "Same as LZ4_compress_default(), but allows selection of
   'acceleration' factor." */
int LZ4_compress_fast(const char *__sized_by(srcSize) src,
                      char *__sized_by(dstCapacity) dst,
                      int srcSize, int dstCapacity, int acceleration);

/* :208 compressedSize is "the exact complete size of the compressed block",
   dstCapacity "the size of destination buffer"; "it will never writes outside
   'dst' buffer, nor read outside 'source' buffer". */
int LZ4_decompress_safe(const char *__sized_by(compressedSize) src,
                        char *__sized_by(dstCapacity) dst,
                        int compressedSize, int dstCapacity);

/* :226 a number: the worst-case output size, or 0 for a bad input size. */
int LZ4_compressBound(int inputSize);

/* No pointers, and any thread may call them. Sizes: these compute from their arguments alone. */
int LZ4_sizeofState(void);
int LZ4_decoderRingBufferSize(int);
#endif
