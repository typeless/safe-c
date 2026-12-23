/* libwebp's allocator. WebPFree releases what WebPMalloc and the WebPDecode*
   and WebPEncode* functions return (decode.h and encode.h are in this
   directory too, and include this file first, see libavcodec/avcodec.h for
   why).
   The decoders and encoders hand back a 'uint8_t *_Owned', and a typed owner
   cannot be passed to WebPFree's 'void *' (only the C library's own free()
   converts), so a program frees them through a small wrapper:
       __unsafe void drop(uint8_t *_Owned _Nullable p) { if (p) WebPFree(p); }
   Calling drop(p) is then what ends the owner; free() on it is rejected. */
#pragma once
#include_next <webp/types.h>
#pragma clang safe_c types

/* types.h:87 "Releases memory returned by the WebPDecode*() functions".
   Takes the pointer itself, so the caller's variable is moved-from. Not
   nullable: the header does not say it accepts NULL. */
void WebPFree(void *_Owned ptr);

/* types.h:81 "Allocates 'size' bytes of memory. Returns NULL upon error.
   Memory must be deallocated by calling WebPFree()". */
void *_Owned _Nullable WebPMalloc(size_t size)
    __attribute__((malloc(WebPFree, 1)));
