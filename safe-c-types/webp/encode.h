/* libwebp's one-stop-shop encoder. Line numbers are libwebp 1.5's encode.h.
   The image is stride * height bytes at most (a row is at most stride bytes),
   and the result goes to a buffer WebPFree releases. Left out: WebPEncode and
   the WebPConfig/WebPPicture API, whose structs hold buffers and writer
   callbacks. */
#pragma once
#include <webp/types.h>
#include_next <webp/encode.h>
#pragma clang safe_c types

/* :40 a packed version number. */
int WebPGetEncoderVersion(void);

/* :44-47 "Returns the size of the compressed data (pointed to by *output), or
   0 if an error occurred. The compressed data must be released by the caller
   using the call 'WebPFree(*output)'." So *output is an owner the call fills.
   The input is read as height rows of at most stride bytes, so stride *
   height bytes covers it; it is not kept. */
size_t WebPEncodeRGB(const uint8_t *__sized_by(stride * height) rgb,
                     int width, int height, int stride,
                     float quality_factor, uint8_t *_Owned _Nullable *output);
size_t WebPEncodeBGR(const uint8_t *__sized_by(stride * height) bgr,
                     int width, int height, int stride,
                     float quality_factor, uint8_t *_Owned _Nullable *output);
size_t WebPEncodeRGBA(const uint8_t *__sized_by(stride * height) rgba,
                      int width, int height, int stride,
                      float quality_factor, uint8_t *_Owned _Nullable *output);
size_t WebPEncodeBGRA(const uint8_t *__sized_by(stride * height) bgra,
                      int width, int height, int stride,
                      float quality_factor, uint8_t *_Owned _Nullable *output);

/* :70-75 the same, lossless. */
size_t WebPEncodeLosslessRGB(const uint8_t *__sized_by(stride * height) rgb,
                             int width, int height, int stride,
                             uint8_t *_Owned _Nullable *output);
size_t WebPEncodeLosslessBGR(const uint8_t *__sized_by(stride * height) bgr,
                             int width, int height, int stride,
                             uint8_t *_Owned _Nullable *output);
size_t WebPEncodeLosslessRGBA(const uint8_t *__sized_by(stride * height) rgba,
                              int width, int height, int stride,
                              uint8_t *_Owned _Nullable *output);
size_t WebPEncodeLosslessBGRA(const uint8_t *__sized_by(stride * height) bgra,
                              int width, int height, int stride,
                              uint8_t *_Owned _Nullable *output);
