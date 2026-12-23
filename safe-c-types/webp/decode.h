/* libwebp's decoder, the simple API. Line numbers are libwebp 1.5's
   decode.h. The pixel buffers a decode returns are not annotated with a size
   (it is width * height * channels, from two out parameters), so code that
   reads them goes in an '__unsafe' function. Left out: the WebPDecode*Into
   variants (they return their output_buffer argument, not a borrow of the
   first pointer), WebPDecodeYUV (u and v are borrows of the Y buffer that
   WebPFree must not be given), and the advanced WebPDecoderConfig API. */
#pragma once
#include <webp/types.h>
#include_next <webp/decode.h>
#pragma clang safe_c types

/* :41 a packed version number. */
int WebPGetDecoderVersion(void);

/* :53 "'*width' and '*height' are only valid on successful return. Pointers
   'width' and 'height' can be passed NULL if deemed irrelevant." Reads
   data_size bytes at data, keeps nothing. */
int WebPGetInfo(const uint8_t *__counted_by(data_size) data, size_t data_size,
                int *_Nullable width, int *_Nullable height);

/* :59 "The returned pointer should be deleted calling WebPFree(). Returns NULL
   in case of error." The dimensions are written to *width and *height. The
   variants :64-:77 are "Same as WebPDecodeRGBA" in ownership. */
uint8_t *_Owned _Nullable WebPDecodeRGBA(const uint8_t *__counted_by(data_size) data,
                                         size_t data_size, int *width, int *height)
    __attribute__((malloc(WebPFree, 1)));
uint8_t *_Owned _Nullable WebPDecodeARGB(const uint8_t *__counted_by(data_size) data,
                                         size_t data_size, int *width, int *height)
    __attribute__((malloc(WebPFree, 1)));
uint8_t *_Owned _Nullable WebPDecodeBGRA(const uint8_t *__counted_by(data_size) data,
                                         size_t data_size, int *width, int *height)
    __attribute__((malloc(WebPFree, 1)));
uint8_t *_Owned _Nullable WebPDecodeRGB(const uint8_t *__counted_by(data_size) data,
                                        size_t data_size, int *width, int *height)
    __attribute__((malloc(WebPFree, 1)));
uint8_t *_Owned _Nullable WebPDecodeBGR(const uint8_t *__counted_by(data_size) data,
                                        size_t data_size, int *width, int *height)
    __attribute__((malloc(WebPFree, 1)));
