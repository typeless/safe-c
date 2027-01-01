/* stb_image - v2.34 - public domain image loader - http://nothings.org/stb
                                  no warranty implied; use at your own risk

   == SECURITY NOTE ==

   If security is a priority, consider using Wuffs instead:
     https://github.com/google/wuffs-mirror-release-c
   v0.3 is the current stable version, but v0.4 includes an stb_image-compatible
   API using #define WUFFS_CONFIG__ENABLE_DROP_IN_REPLACEMENT__STB

   Limitations:
     - Wuffs is not public domain, but is available under MIT and Apache licenses.
     - Wuffs supports a different set of file formats.
     - Wuffs source file 1.8 MB (v0.3) or 3.5 MB (v0.4 as of 2026-11-01),
       whereas stb_image is about 0.3 MB.

   == stb_image ==

   Do this:
      #define STB_IMAGE_IMPLEMENTATION
   before you include this file in *one* C or C++ file to create the implementation.

   // i.e. it should look like this:
   #include ...
   #include ...
   #include ...
   #define STB_IMAGE_IMPLEMENTATION
   #include "stb_image.h"

   You can #define STBI_ASSERT(x) before the #include to avoid using assert.h.
   And #define STBI_MALLOC, STBI_REALLOC, and STBI_FREE to avoid using malloc,realloc,free

   STBI_REALLOC_SIZED is an alternative to STBI_REALLOC that is also passed the previously
   alocated size, which can be helpful in certain constrained environments.

   QUICK NOTES:
      Primarily of interest to game developers and other people who can
          avoid problematic images and only need the trivial interface

      JPEG baseline & progressive (12 bpc/arithmetic not supported, same as stock IJG lib)
      PNG 1/2/4/8/16-bit-per-channel

      TGA (not sure what subset, if a subset)
      BMP non-1bpp, non-RLE
      PSD (composited view only, no extra channels, 8/16 bit-per-channel)

      GIF (*comp always reports as 4-channel)
      HDR (radiance rgbE format)
      PNM (PPM and PGM binary only)

      Animated GIF still needs a proper API, but here's one way to do it:
          http://gist.github.com/urraka/685d9a6340b26b830d49

      - decode from memory or through FILE (define STBI_NO_STDIO to remove code)
      - decode from arbitrary I/O callbacks
      - SIMD acceleration on x86/x64 (SSE2) and ARM (NEON)

   Full documentation under "DOCUMENTATION" below.


LICENSE

  See end of file for license information.

RECENT REVISION HISTORY:

      2.34  (2026-11-19) bugfix newly introduced bug
      2.33  (2026-11-19) bugfixes
      2.32  (2026-11-12) fix req_comp regression; other fixes
      2.31  (2026-11-08) many bugfixes and etc.
      2.30  (2024-05-31) avoid erroneous gcc warning
      2.29  (2023-05-xx) optimizations
      2.28  (2023-01-29) many error fixes, security errors, just tons of stuff
      2.27  (2021-07-11) document stbi_info better, 16-bit PNM support, bug fixes
      2.26  (2020-07-13) many minor fixes
      2.25  (2020-02-02) fix warnings
      2.24  (2020-02-02) fix warnings; thread-local failure_reason and flip_vertically

   See end of file for full revision history.


 ============================    Contributors    =========================

 Image formats                          Extensions, features
    Sean Barrett (jpeg, png, bmp)          Jetro Lauha (stbi_info)
    Nicolas Schulz (hdr, psd)              Martin "SpartanJ" Golini (stbi_info)
    Jonathan Dummer (tga)                  James "moose2000" Brown (iPhone PNG)
    Jean-Marc Lienher (gif)                Ben "Disch" Wenger (io callbacks)
    Tom Seddon (pic)                       Omar Cornut (1/2/4-bit PNG)
    Thatcher Ulrich (psd)                  Nicolas Guillemot (vertical flip)
    Ken Miller (pgm, ppm)                  Richard Mitton (16-bit PSD)
    github:urraka (animated gif)           Junggon Kim (PNM comments)
    Christopher Forseth (animated gif)     Daniel Gibson (16-bit TGA)
                                           socks-the-fox (16-bit PNG)
                                           Jeremy Sawicki (handle all ImageNet JPGs)
 Optimizations & bugfixes                  Mikhail Morozov (1-bit BMP)
    Fabian "ryg" Giesen                    Anael Seghezzi (is-16-bit query)
    Arseny Kapoulkine                      Simon Breuss (16-bit PNM)
    John-Mark Allen                        hikari_no_yume (stbi_info2, is_iphone_png)
    Carmelo J Fdez-Aguera

 Bug & warning fixes
    Marc LeBlanc            David Woo          Guillaume George     Martins Mozeiko
    Christpher Lloyd        Jerry Jansson      Joseph Thomson       Blazej Dariusz Roszkowski
    Phil Jordan                                Dave Moore           Roy Eltham
    Hayaki Saito            Nathan Reed        Won Chun
    Luke Graham             Johan Duparc       Nick Verigakis       the Horde3D community
    Thomas Ruf              Ronny Chevalier                         github:rlyeh
    Janez Zemva             John Bartholomew   Michal Cichon        github:romigrou
    Jonathan Blow           Ken Hamada         Tero Hanninen        github:svdijk
    Eugene Golushkov        Laurent Gomila     Cort Stratton        github:snagar
    Aruelien Pocheville     Sergio Gonzalez    Thibault Reuille     github:Zelex
    Cass Everitt            Ryamond Barbiero                        github:grim210
    Paul Du Bois            Engin Manap        Aldo Culquicondor    github:sammyhw
    Philipp Wiesemann       Dale Weiler        Oriol Ferrer Mesia   github:phprus
    Josh Tobin              Neil Bickford      Matthew Gregan       github:poppolopoppo
    Julian Raschke          Gregory Mullen     Christian Floisand   github:darealshinji
    Baldur Karlsson         Kevin Schmidt      JR Smith             github:Michaelangel007
                            Brad Weinberger    Matvey Cherevko      github:mosra
    Luca Sas                Alexander Veselov  Zack Middleton       [reserved]
    Ryan C. Gordon          [reserved]                              [reserved]
                     DO NOT ADD YOUR NAME HERE

                     Jacko Dirks

  To add your name to the credits, pick a random blank space in the middle and fill it.
  80% of merge conflicts on stb PRs are due to people adding their name at the end
  of the credits.
*/

#ifndef STBI_INCLUDE_STB_IMAGE_H
#define STBI_INCLUDE_STB_IMAGE_H

// DOCUMENTATION
//
// Limitations:
//    - no 12-bit-per-channel JPEG
//    - no JPEGs with arithmetic coding
//    - GIF always returns *comp=4
//
// Basic usage (see HDR discussion below for HDR usage):
//    int x,y,n;
//    unsigned char *data = stbi_load(filename, &x, &y, &n, 0);
//    // ... process data if not NULL ...
//    // ... x = width, y = height, n = # 8-bit components per pixel ...
//    // ... replace '0' with '1'..'4' to force that many components per pixel
//    // ... but 'n' will always be the number that it would have been if you said 0
//    stbi_image_free(data);
//
// Standard parameters:
//    int *x                 -- outputs image width in pixels
//    int *y                 -- outputs image height in pixels
//    int *channels_in_file  -- outputs # of image components in image file
//    int desired_channels   -- if non-zero, # of image components requested in result
//
// The return value from an image loader is an 'unsigned char *' which points
// to the pixel data, or NULL on an allocation failure or if the image is
// corrupt or invalid. The pixel data consists of *y scanlines of *x pixels,
// with each pixel consisting of N interleaved 8-bit components; the first
// pixel pointed to is top-left-most in the image. There is no padding between
// image scanlines or between pixels, regardless of format. The number of
// components N is 'desired_channels' if desired_channels is non-zero, or
// *channels_in_file otherwise. If desired_channels is non-zero,
// *channels_in_file has the number of components that _would_ have been
// output otherwise. E.g. if you set desired_channels to 4, you will always
// get RGBA output, but you can check *channels_in_file to see if it's trivially
// opaque because e.g. there were only 3 channels in the source image.
//
// An output image with N components has the following components interleaved
// in this order in each pixel:
//
//     N=#comp     components
//       1           grey
//       2           grey, alpha
//       3           red, green, blue
//       4           red, green, blue, alpha
//
// If image loading fails for any reason, the return value will be NULL,
// and *x, *y, *channels_in_file will be unchanged. The function
// stbi_failure_reason() can be queried for an extremely brief, end-user
// unfriendly explanation of why the load failed. Define STBI_NO_FAILURE_STRINGS
// to avoid compiling these strings at all, and STBI_FAILURE_USERMSG to get slightly
// more user-friendly ones.
//
// Paletted PNG, BMP, GIF, and PIC images are automatically depalettized.
//
// To query the width, height and component count of an image without having to
// decode the full file, you can use the stbi_info family of functions:
//
//   int x,y,n,ok;
//   ok = stbi_info(filename, &x, &y, &n);
//   // returns ok=1 and sets x, y, n if image is a supported format,
//   // 0 otherwise.
//
// The stbi_info2 family provides the same information in struct format, plus
// some additional flags.
//
// Note that stb_image pervasively uses ints in its public API for sizes,
// including sizes of memory buffers. This is now part of the API and thus
// hard to change without causing breakage. As a result, the various image
// loaders all have certain limits on image size; these differ somewhat
// by format but generally boil down to either just under 2GB or just under
// 1GB. When the decoded image would be larger than this, stb_image decoding
// will fail.
//
// Additionally, stb_image will reject image files that have any of their
// dimensions set to a larger value than the configurable STBI_MAX_DIMENSIONS,
// which defaults to 2**24 = 16777216 pixels. Due to the above memory limit,
// the only way to have an image with such dimensions load correctly
// is for it to have a rather extreme aspect ratio. Either way, the
// assumption here is that such larger images are likely to be malformed
// or malicious. If you do need to load an image with individual dimensions
// larger than that, and it still fits in the overall size limit, you can
// #define STBI_MAX_DIMENSIONS on your own to be something larger.
//
// ===========================================================================
//
// UNICODE:
//
//   If compiling for Windows and you wish to use Unicode filenames, compile
//   with
//       #define STBI_WINDOWS_UTF8
//   and pass utf8-encoded filenames. Call stbi_convert_wchar_to_utf8 to convert
//   Windows wchar_t filenames to utf8.
//
// ===========================================================================
//
// Philosophy
//
// stb libraries are designed with the following priorities:
//
//    1. easy to use
//    2. easy to maintain
//    3. good performance
//
// Sometimes I let "good performance" creep up in priority over "easy to maintain",
// and for best performance I may provide less-easy-to-use APIs that give higher
// performance, in addition to the easy-to-use ones. Nevertheless, it's important
// to keep in mind that from the standpoint of you, a client of this library,
// all you care about is #1 and #3, and stb libraries DO NOT emphasize #3 above all.
//
// Some secondary priorities arise directly from the first two, some of which
// provide more explicit reasons why performance can't be emphasized.
//
//    - Portable ("ease of use")
//    - Small source code footprint ("easy to maintain")
//    - No dependencies ("ease of use")
//
// ===========================================================================
//
// I/O callbacks
//
// I/O callbacks allow you to read from arbitrary sources, like packaged
// files or some other source. Data read from callbacks are processed
// through a small internal buffer (currently 128 bytes) to try to reduce
// overhead.
//
// The three functions you must define are "read" (reads some bytes of data),
// "skip" (skips some bytes of data), "eof" (reports if the stream is at the end).
//
// ===========================================================================
//
// SIMD support
//
// The JPEG decoder will try to automatically use SIMD kernels on x86 when
// supported by the compiler. For ARM Neon support, you must explicitly
// request it.
//
// (The old do-it-yourself SIMD API is no longer supported in the current
// code.)
//
// On x86, SSE2 will automatically be used when available based on a run-time
// test; if not, the generic C versions are used as a fall-back. On ARM targets,
// the typical path is to have separate builds for NEON and non-NEON devices
// (at least this is true for iOS and Android). Therefore, the NEON support is
// toggled by a build flag: define STBI_NEON to get NEON loops.
//
// If for some reason you do not want to use any of SIMD code, or if
// you have issues compiling it, you can disable it entirely by
// defining STBI_NO_SIMD.
//
// On 32-bit MinGW, SSE2 support is disabled by default. You can allow it
// by defining STBI_MINGW_ENABLE_SSE2, but this comes with caveats due to
// compiler ABI issues. Search for STBI_MINGW_ENABLE_SSE2 further down in this
// file for details.
//
// ===========================================================================
//
// HDR image support   (disable by defining STBI_NO_HDR)
//
// stb_image supports loading HDR images in general, and currently the Radiance
// .HDR file format specifically. You can still load any file through the existing
// interface; if you attempt to load an HDR file, it will be automatically remapped
// to LDR, assuming gamma 2.2 and an arbitrary scale factor defaulting to 1;
// both of these constants can be reconfigured through this interface:
//
//     stbi_hdr_to_ldr_gamma(2.2f);
//     stbi_hdr_to_ldr_scale(1.0f);
//
// (note, do not use _inverse_ constants; stbi_image will invert them
// appropriately).
//
// Additionally, there is a new, parallel interface for loading files as
// (linear) floats to preserve the full dynamic range:
//
//    float *data = stbi_loadf(filename, &x, &y, &n, 0);
//
// If you load LDR images through this interface, those images will
// be promoted to floating point values, run through the inverse of
// constants corresponding to the above:
//
//     stbi_ldr_to_hdr_scale(1.0f);
//     stbi_ldr_to_hdr_gamma(2.2f);
//
// Finally, given a filename (or an open file or memory block--see header
// file for details) containing image data, you can query for the "most
// appropriate" interface to use (that is, whether the image is HDR or
// not), using:
//
//     stbi_is_hdr(char *filename);
//
// If you also want to query other image details at the same time:
//
//     stbi_info_res r = stbi_info2(filename);
//     if (r.type != STBI_type_unknown && r.is_hdr) {
//        // ...
//     }
//
// ===========================================================================
//
// iPhone PNG support:
//
// iPhone-formatted PNGs, also known as CgBI PNGs, are supported. Unlike
// standard PNGs, these store colors in BGR/BGRA order with premultiplied alpha.
//
// By default, stb_image will load the colors in the same format they were
// stored in. If you need to know which kind of PNG was loaded, and thus the
// color format, call one of the stbi_info2 functions and check is_iphone_png.
//
// Alternatively, if you want stb_image to convert the color order to RGB/RGBA,
// call stbi_convert_iphone_png_to_rgb(1).
//
// Call stbi_set_unpremultiply_on_load(1) as well to force a divide per pixel
// pixel to remove any premultiplied alpha. Note that this currently only works
// when color order conversion is also in use.
//
// ===========================================================================
//
// ADDITIONAL CONFIGURATION
//
//  - You can #define STB_IMAGE_STATIC to cause all STB image functions to
//    get declared with static linkage. This is useful when you want to
//    write an image loader wrapper without the STB functions leaking into
//    the global namespace, or when a project contains (for whatever reason)
//    multiple versions of stb_image.
//
//  - You can suppress implementation of any of the decoders to reduce
//    your code footprint by #defining one or more of the following
//    symbols before creating the implementation.
//
//        STBI_NO_JPEG
//        STBI_NO_PNG
//        STBI_NO_BMP
//        STBI_NO_PSD
//        STBI_NO_TGA
//        STBI_NO_GIF
//        STBI_NO_HDR
//        STBI_NO_PNM   (.ppm and .pgm)
//
//  - You can request *only* certain decoders and suppress all other ones
//    (this will be more forward-compatible, as addition of new decoders
//    doesn't require you to disable them explicitly):
//
//        STBI_ONLY_JPEG
//        STBI_ONLY_PNG
//        STBI_ONLY_BMP
//        STBI_ONLY_PSD
//        STBI_ONLY_TGA
//        STBI_ONLY_GIF
//        STBI_ONLY_HDR
//        STBI_ONLY_PNM   (.ppm and .pgm)
//
//  - Setting STBI_NO_LINEAR will remove the stbi_loadf family of functions
//    that returns pixel data as floats.
//
//  - If you use STBI_NO_PNG (or _ONLY_ without PNG), and you still
//    want the zlib decoder to be available, #define STBI_SUPPORT_ZLIB
//
//  - If you define STBI_MAX_DIMENSIONS, stb_image will reject images greater
//    than that size (in either width or height) without further processing.
//    This is to let programs in the wild set an upper bound to prevent
//    denial-of-service attacks on untrusted data, as one could generate a
//    valid image of gigantic dimensions and force stb_image to allocate a
//    huge block of memory and spend disproportionate time decoding it. By
//    default this is set to (1 << 24), which is 16777216, but that's still
//    very big.

#ifndef STBI_NO_STDIO
#include <stdio.h>
#endif // STBI_NO_STDIO

#define STBI_VERSION 1

enum
{
   STBI_default = 0, // only used for desired_channels

   STBI_grey       = 1,
   STBI_grey_alpha = 2,
   STBI_rgb        = 3,
   STBI_rgb_alpha  = 4
};

enum
{
   STBI_type_unsupported = 0, // image type

   STBI_type_jpeg,
   STBI_type_png,
   STBI_type_gif,
   STBI_type_bmp,
   STBI_type_psd,
   STBI_type_pnm,
   STBI_type_hdr,
   STBI_type_tga,
};

#include <stdlib.h>
#include "safec.h" // the Safe C marks; nothing to other compilers
typedef unsigned char stbi_uc;
typedef unsigned short stbi_us;

#ifdef __cplusplus
extern "C" {
#endif

#ifndef STBIDEF
#ifdef STB_IMAGE_STATIC
#define STBIDEF static
#else
#define STBIDEF extern
#endif
#endif

//////////////////////////////////////////////////////////////////////////////
//
// PRIMARY API - works on images of any type
//

//
// load image from a memory buffer
//
// Safe C port: only the memory API is ported (no FILE * and no callbacks).
// A returned image is the caller's to free with stbi_image_free(); its size
// is x * y * channels (times layers for stbi_load_gif_from_memory), which the
// pointer itself does not carry, hence '__unsafe_indexable' for a Safe C caller.

////////////////////////////////////
//
// 8-bits-per-channel interface
//

STBIDEF stbi_uc *_Owned _Nullable __unsafe_indexable stbi_load_from_memory   (stbi_uc           const *__counted_by(len) buffer, int len   , int *x, int *y, int *_Nullable channels_in_file, int desired_channels);

#ifndef STBI_NO_GIF
// *delays, when delays is not NULL, receives an array of z delays the caller frees with stbi_image_free()
STBIDEF stbi_uc *_Owned _Nullable __unsafe_indexable stbi_load_gif_from_memory(stbi_uc const *__counted_by(len) buffer, int len, int *_Unchecked _Nullable __unsafe_indexable *_Nullable delays, int *x, int *y, int *z, int *comp, int req_comp);
#endif

////////////////////////////////////
//
// 16-bits-per-channel interface
//

STBIDEF stbi_us *_Owned _Nullable __unsafe_indexable stbi_load_16_from_memory   (stbi_uc const *__counted_by(len) buffer, int len, int *x, int *y, int *_Nullable channels_in_file, int desired_channels);

// stbi_is_hdr is always defined, but always returns false if STBI_NO_HDR
STBIDEF int    stbi_is_hdr_from_memory(stbi_uc const *__counted_by(len) buffer, int len);


// get a VERY brief reason for failure
// on most compilers (and ALL modern mainstream compilers) this is threadsafe
STBIDEF const char *_Static _Nullable stbi_failure_reason  (void);

// free the loaded image -- this is just free()
STBIDEF void     stbi_image_free      (void *_Owned _Nullable retval_from_stbi_load);

// get image dimensions, components, etc without fully decoding (new api)
typedef struct
{
   int type; // STBI_type_*; if this is STBI_type_unsupported (0), the other fields are meaningless

   int x;
   int y;
   int comp;

   int is_16_bit;
   int is_hdr;
   int is_iphone_png;
} stbi_info_res;

STBIDEF stbi_info_res stbi_info2_from_memory(stbi_uc const *__counted_by(len) buffer, int len);

// get image dimensions & components without fully decoding (old api)
STBIDEF int      stbi_info_from_memory(stbi_uc const *__counted_by(len) buffer, int len, int *_Nullable x, int *_Nullable y, int *_Nullable comp);
STBIDEF int      stbi_is_16_bit_from_memory(stbi_uc const *__counted_by(len) buffer, int len);



// for image formats that explicitly notate that they have premultiplied alpha,
// we just return the colors as stored in the file. set this flag to force
// unpremultiplication. results are undefined if the unpremultiply overflow.
STBIDEF void stbi_set_unpremultiply_on_load(int flag_true_if_should_unpremultiply);

// indicate whether we should process iphone images back to canonical format,
// or just pass them through "as-is"
STBIDEF void stbi_convert_iphone_png_to_rgb(int flag_true_if_should_convert);

// flip the image vertically, so the first pixel in the output array is the bottom left
STBIDEF void stbi_set_flip_vertically_on_load(int flag_true_if_should_flip);

// as above, but only applies to images loaded on the thread that calls the function
// this function is only available if your compiler supports thread-local variables;
// calling it will fail to link if your compiler doesn't
STBIDEF void stbi_set_unpremultiply_on_load_thread(int flag_true_if_should_unpremultiply);
STBIDEF void stbi_convert_iphone_png_to_rgb_thread(int flag_true_if_should_convert);
STBIDEF void stbi_set_flip_vertically_on_load_thread(int flag_true_if_should_flip);

// ZLIB client - used by PNG, available for other purposes
// Safe C port: the _buffer variants, which decode into the caller's buffer, are not ported.

STBIDEF char *_Owned _Nullable __unsafe_indexable stbi_zlib_decode_malloc_guesssize(const char *__counted_by(len) buffer, int len, int initial_size, int *_Nullable outlen);
STBIDEF char *_Owned _Nullable __unsafe_indexable stbi_zlib_decode_malloc_guesssize_headerflag(const char *__counted_by(len) buffer, int len, int initial_size, int *_Nullable outlen, int parse_header);
STBIDEF char *_Owned _Nullable __unsafe_indexable stbi_zlib_decode_malloc(const char *__counted_by(len) buffer, int len, int *_Nullable outlen);

STBIDEF char *_Owned _Nullable __unsafe_indexable stbi_zlib_decode_noheader_malloc(const char *__counted_by(len) buffer, int len, int *_Nullable outlen);


#ifdef __cplusplus
}
#endif

//
//
////   end header file   /////////////////////////////////////////////////////
#endif // STBI_INCLUDE_STB_IMAGE_H

#ifdef STB_IMAGE_IMPLEMENTATION

#if defined(STBI_ONLY_JPEG) || defined(STBI_ONLY_PNG) || defined(STBI_ONLY_BMP) \
  || defined(STBI_ONLY_TGA) || defined(STBI_ONLY_GIF) || defined(STBI_ONLY_PSD) \
  || defined(STBI_ONLY_HDR) || defined(STBI_ONLY_PNM) || defined(STBI_ONLY_ZLIB)
   #ifndef STBI_ONLY_JPEG
   #define STBI_NO_JPEG
   #endif
   #ifndef STBI_ONLY_PNG
   #define STBI_NO_PNG
   #endif
   #ifndef STBI_ONLY_BMP
   #define STBI_NO_BMP
   #endif
   #ifndef STBI_ONLY_PSD
   #define STBI_NO_PSD
   #endif
   #ifndef STBI_ONLY_TGA
   #define STBI_NO_TGA
   #endif
   #ifndef STBI_ONLY_GIF
   #define STBI_NO_GIF
   #endif
   #ifndef STBI_ONLY_HDR
   #define STBI_NO_HDR
   #endif
   #ifndef STBI_ONLY_PNM
   #define STBI_NO_PNM
   #endif
#endif

#if defined(STBI_NO_PNG) && !defined(STBI_SUPPORT_ZLIB) && !defined(STBI_NO_ZLIB)
#define STBI_NO_ZLIB
#endif

// The Safe C port covers decoding from memory, PNG, JPEG, BMP and GIF, without SIMD (PORT.md).
#if !defined(STBI_NO_STDIO) || !defined(STBI_NO_SIMD) || !defined(STBI_NO_LINEAR) || !defined(STBI_NO_HDR) || \
    !defined(STBI_NO_PSD) || !defined(STBI_NO_TGA) || !defined(STBI_NO_PNM)
#error "the Safe C port of stb_image is built with STBI_NO_STDIO, STBI_NO_SIMD, STBI_NO_LINEAR and only PNG, JPEG, BMP and GIF (see stb_image.c)"
#endif


#include <stdarg.h>
#include <stddef.h> // ptrdiff_t on osx
#include <stdlib.h>
#include <string.h>
#include <limits.h>

#if !defined(STBI_NO_LINEAR) || !defined(STBI_NO_HDR)
#include <math.h>  // ldexp, pow
#endif

#ifndef STBI_NO_STDIO
#include <stdio.h>
#endif

#ifndef STBI_ASSERT
#include <assert.h>
#define STBI_ASSERT(x) assert(x)
#endif

#ifdef __cplusplus
#define STBI_EXTERN extern "C"
#else
#define STBI_EXTERN extern
#endif


#ifndef _MSC_VER
   #ifdef __cplusplus
   #define stbi_inline inline
   #else
   #define stbi_inline
   #endif
#else
   #define stbi_inline __forceinline
#endif

#ifndef STBI_NO_THREAD_LOCALS
   #if defined(__cplusplus) &&  __cplusplus >= 201103L
      #define STBI_THREAD_LOCAL       thread_local
   #elif defined(__GNUC__) && __GNUC__ < 5
      #define STBI_THREAD_LOCAL       __thread
   #elif defined(_MSC_VER)
      #define STBI_THREAD_LOCAL       __declspec(thread)
   #elif defined (__STDC_VERSION__) && __STDC_VERSION__ >= 201112L && !defined(__STDC_NO_THREADS__)
      #define STBI_THREAD_LOCAL       _Thread_local
   #endif

   #ifndef STBI_THREAD_LOCAL
      #if defined(__GNUC__)
        #define STBI_THREAD_LOCAL       __thread
      #endif
   #endif
#endif

#if defined(_MSC_VER) || defined(__SYMBIAN32__)
typedef unsigned short stbi__uint16;
typedef   signed short stbi__int16;
typedef unsigned int   stbi__uint32;
typedef   signed int   stbi__int32;
#else
#include <stdint.h>
typedef uint16_t stbi__uint16;
typedef int16_t  stbi__int16;
typedef uint32_t stbi__uint32;
typedef int32_t  stbi__int32;
#endif

// should produce compiler error if size is wrong
typedef unsigned char validate_uint32[sizeof(stbi__uint32)==4 ? 1 : -1];

#ifdef _MSC_VER
#define STBI_NOTUSED(v)  (void)(v)
#else
#define STBI_NOTUSED(v)  (void)sizeof(v)
#endif

#ifdef _MSC_VER
   #define stbi_lrot(x,y)  _lrotl(x,y)
#else
   #define stbi_lrot(x,y)  (((x) << (y)) | ((x) >> (-(y) & 31)))
#endif

#if defined(STBI_MALLOC) && defined(STBI_FREE) && (defined(STBI_REALLOC) || defined(STBI_REALLOC_SIZED))
// ok
#elif !defined(STBI_MALLOC) && !defined(STBI_FREE) && !defined(STBI_REALLOC) && !defined(STBI_REALLOC_SIZED)
// ok
#else
#error "Must define all or none of STBI_MALLOC, STBI_FREE, and STBI_REALLOC (or STBI_REALLOC_SIZED)."
#endif

#ifndef STBI_MALLOC
#define STBI_MALLOC(sz)           malloc(sz)
#define STBI_REALLOC(p,newsz)     realloc(p,newsz)
#define STBI_FREE(p)              free(p)
#endif

#ifndef STBI_REALLOC_SIZED
#define STBI_REALLOC_SIZED(p,oldsz,newsz) STBI_REALLOC(p,newsz)
#endif

// x86/x64 detection
#if (defined(__x86_64__) || defined(_M_X64)) && !defined(_M_ARM64EC)
#define STBI__X64_TARGET
#elif defined(__i386) || defined(_M_IX86)
#define STBI__X86_TARGET
#endif

#if defined(__GNUC__) && defined(STBI__X86_TARGET) && !defined(__SSE2__) && !defined(STBI_NO_SIMD)
// gcc doesn't support sse2 intrinsics unless you compile with -msse2,
// which in turn means it gets to use SSE2 everywhere. This is unfortunate,
// but previous attempts to provide the SSE2 functions with runtime
// detection caused numerous issues. The way architecture extensions are
// exposed in GCC/Clang is, sadly, not really suited for one-file libs.
// New behavior: if compiled with -msse2, we use SSE2 without any
// detection; if not, we don't use it at all.
#define STBI_NO_SIMD
#endif

#if defined(__MINGW32__) && defined(STBI__X86_TARGET) && !defined(STBI_MINGW_ENABLE_SSE2) && !defined(STBI_NO_SIMD)
// Note that __MINGW32__ doesn't actually mean 32-bit, so we have to avoid STBI__X64_TARGET
//
// 32-bit MinGW wants ESP to be 16-byte aligned, but this is not in the
// Windows ABI and VC++ as well as Windows DLLs don't maintain that invariant.
// As a result, enabling SSE2 on 32-bit MinGW is dangerous when not
// simultaneously enabling "-mstackrealign".
//
// See https://github.com/nothings/stb/issues/81 for more information.
//
// So default to no SSE2 on 32-bit MinGW. If you've read this far and added
// -mstackrealign to your build settings, feel free to #define STBI_MINGW_ENABLE_SSE2.
#define STBI_NO_SIMD
#endif

#if !defined(STBI_NO_SIMD) && (defined(STBI__X86_TARGET) || defined(STBI__X64_TARGET))
#define STBI__SSE2
#include <emmintrin.h>

#ifdef _MSC_VER

#if _MSC_VER >= 1400  // not VC6
#include <intrin.h> // __cpuid
static int stbi__cpuid3(void)
{
   int info[4];
   __cpuid(info,1);
   return info[3];
}
#else
static int stbi__cpuid3(void)
{
   int res;
   __asm {
      mov  eax,1
      cpuid
      mov  res,edx
   }
   return res;
}
#endif

#define STBI__SIMD_ALIGN(type, name) __declspec(align(16)) type name

#if !defined(STBI_NO_JPEG) && defined(STBI__SSE2)
static int stbi__sse2_available(void)
{
   int info3 = stbi__cpuid3();
   return ((info3 >> 26) & 1) != 0;
}
#endif

#else // assume GCC-style if not VC++
#define STBI__SIMD_ALIGN(type, name) type name __attribute__((aligned(16)))

#if !defined(STBI_NO_JPEG) && defined(STBI__SSE2)
static int stbi__sse2_available(void)
{
   // If we're even attempting to compile this on GCC/Clang, that means
   // -msse2 is on, which means the compiler is allowed to use SSE2
   // instructions at will, and so are we.
   return 1;
}
#endif

#endif
#endif

// 64-bit ARM targets always support AdvSIMD
#if (defined(__aarch64__) || defined(_M_ARM64) || defined(_M_ARM64EC)) && !defined(STBI_NEON)
#define STBI_NEON
#endif

// ARM NEON
#if defined(STBI_NO_SIMD) && defined(STBI_NEON)
#undef STBI_NEON
#endif

#ifdef STBI_NEON
#include <arm_neon.h>
#ifdef _MSC_VER
#define STBI__SIMD_ALIGN(type, name) __declspec(align(16)) type name
#else
#define STBI__SIMD_ALIGN(type, name) type name __attribute__((aligned(16)))
#endif
#endif

#ifndef STBI__SIMD_ALIGN
#define STBI__SIMD_ALIGN(type, name) type name
#endif

#ifndef STBI_MAX_DIMENSIONS
#define STBI_MAX_DIMENSIONS (1 << 24)
#endif

///////////////////////////////////////////////
//
//  stbi__context struct and start_xxx functions

// stbi__context structure is our basic context used by all images, so it
// contains all the IO context, plus some basic image information
//
// Safe C port: the context reads only from memory. It borrows the caller's
// buffer (a '_View'), and the position is an index into it, so every read is
// checked against the buffer's length; a decoder never keeps it in its own state.
typedef struct _View
{
   stbi__uint32 img_x, img_y;
   int img_n, img_out_n;

   const stbi_uc *__counted_by(buflen) buffer;
   int buflen;
   int pos;
} _Invariant(img_x <= STBI_MAX_DIMENSIONS && img_y <= STBI_MAX_DIMENSIONS && 0 <= img_n && img_n <= 4 && 0 <= pos && pos <= buflen) stbi__context;


// initialize a memory-decode context
static stbi__context stbi__start_mem(stbi_uc const *__counted_by(len) buffer, int len)
{
   // (a negative len, which read nothing before, now stops the program here)
   stbi__context s = { 0, 0, 0, 0, buffer, len, 0 };
   return s;
}

#ifndef STBI_NO_STDIO

static int stbi__stdio_read(void *user, char *data, int size)
{
   return (int) fread(data,1,size,(FILE*) user);
}

static void stbi__stdio_skip(void *user, int n)
{
   int ch;
   fseek((FILE*) user, n, SEEK_CUR);
   ch = fgetc((FILE*) user);  /* have to read a byte to reset feof()'s flag */
   if (ch != EOF) {
      ungetc(ch, (FILE *) user);  /* push byte back onto stream if valid. */
   }
}

static int stbi__stdio_eof(void *user)
{
   return feof((FILE*) user) || ferror((FILE *) user);
}

static stbi_io_callbacks stbi__stdio_callbacks =
{
   stbi__stdio_read,
   stbi__stdio_skip,
   stbi__stdio_eof,
};

static void stbi__start_file(stbi__context *s, FILE *f)
{
   stbi__start_callbacks(s, &stbi__stdio_callbacks, (void *) f);
}

#endif // !STBI_NO_STDIO

static void stbi__rewind(stbi__context *s)
{
   // conceptually rewind SHOULD rewind to the beginning of the stream,
   // but we just rewind to the beginning of the initial buffer, because
   // we only use it after doing 'test', which only ever looks at at most 92 bytes
   s->pos = 0;
}

enum
{
   STBI_ORDER_RGB,
   STBI_ORDER_BGR
};

typedef struct
{
   int bits_per_channel;
   int num_channels;
   int channel_order;
} stbi__result_info;

#ifndef STBI_NO_JPEG
static int      stbi__jpeg_test(stbi__context *s);
static stbi_uc *_Owned _Nullable __indexable stbi__jpeg_load(stbi__context *s, int *x, int *y, int *_Nullable comp, int req_comp, stbi__result_info *ri);
static int      stbi__jpeg_info(stbi__context *s, stbi_info_res *res);
#endif

#ifndef STBI_NO_PNG
static int      stbi__png_test(stbi__context *s);
static stbi_uc *_Owned _Nullable __indexable stbi__png_load(stbi__context *s, int *x, int *y, int *_Nullable comp, int req_comp, stbi__result_info *ri);
static int      stbi__png_info(stbi__context *s, stbi_info_res *res);
#endif

#ifndef STBI_NO_BMP
static int      stbi__bmp_test(stbi__context *s);
static stbi_uc *_Owned _Nullable __indexable stbi__bmp_load(stbi__context *s, int *x, int *y, int *_Nullable comp, int req_comp, stbi__result_info *ri)
   _Pre(0 <= req_comp && req_comp <= 4);
static int      stbi__bmp_info(stbi__context *s, stbi_info_res *res);
#endif

#ifndef STBI_NO_TGA
static int      stbi__tga_test(stbi__context *s);
static void    *stbi__tga_load(stbi__context *s, int *x, int *y, int *comp, int req_comp, stbi__result_info *ri);
static int      stbi__tga_info(stbi__context *s, stbi_info_res *res);
#endif

#ifndef STBI_NO_PSD
static int      stbi__psd_test(stbi__context *s);
static void    *stbi__psd_load(stbi__context *s, int *x, int *y, int *comp, int req_comp, stbi__result_info *ri, int bpc);
static int      stbi__psd_info(stbi__context *s, stbi_info_res *res);
#endif

#ifndef STBI_NO_HDR
static int      stbi__hdr_test(stbi__context *s);
static float   *stbi__hdr_load(stbi__context *s, int *x, int *y, int *comp, int req_comp, stbi__result_info *ri);
static int      stbi__hdr_info(stbi__context *s, stbi_info_res *res);
#endif

// PIC support removed Oct 2026. If you really need to load a PIC file, use either an old version of stb_image
// or convert with a tool like ImageMagick.

#ifndef STBI_NO_GIF
static int      stbi__gif_test(stbi__context *s);
static stbi_uc *_Owned _Nullable __indexable stbi__gif_load(stbi__context *s, int *x, int *y, int *_Nullable comp, int req_comp, stbi__result_info *ri);
static stbi_uc *_Owned _Nullable __indexable stbi__load_gif_main(stbi__context *s, int *_Owned _Nullable __indexable *delays, int want_delays, int *x, int *y, int *z, int *comp, int req_comp);
static int      stbi__gif_info(stbi__context *s, stbi_info_res *res);
#endif

#ifndef STBI_NO_PNM
static int      stbi__pnm_test(stbi__context *s);
static void    *stbi__pnm_load(stbi__context *s, int *x, int *y, int *comp, int req_comp, stbi__result_info *ri);
static int      stbi__pnm_info(stbi__context *s, stbi_info_res *res);
#endif

// Safe C port: one reason per thread (_Thread_local is C11, which Safe C
// requires), kept in a struct because a global may hold a pointer only as a
// field; the reasons are string literals (_Static).
typedef struct { const char *_Static _Nullable reason; } stbi__failure;
static _Thread_local stbi__failure stbi__g_failure;

STBIDEF const char *_Static _Nullable stbi_failure_reason(void)
{
   return stbi__g_failure.reason;
}

#ifndef STBI_NO_FAILURE_STRINGS
static int stbi__err(const char *_Static str) _Post(return == 0) _Writes(&stbi__g_failure)
{
   stbi__g_failure.reason = str;
   return 0;
}
#endif

// Safe C: alloc_size gives callers the bounds of the result, and the body is
// checked to return only fresh memory of that size.
__attribute__((alloc_size(1))) static void *_Owned _Nullable stbi__malloc(size_t size) _Writes()
{
    return STBI_MALLOC(size);
}

// stb_image uses ints pervasively, including for offset calculations.
// therefore the largest decoded image size we can support with the
// current code, even on 64-bit targets, is INT_MAX. this is not a
// significant limitation for the intended use case.
//
// we do, however, need to make sure our size calculations don't
// overflow. hence a few helper functions for size calculations that
// multiply integers together, making sure that they're non-negative
// and no overflow occurs.

// return 1 if the sum is valid, 0 on overflow.
// negative terms are considered invalid.
static int stbi__addsizes_valid(int a, int b) _Writes()
{
   if (b < 0) return 0;
   // now 0 <= b <= INT_MAX, hence also
   // 0 <= INT_MAX - b <= INTMAX.
   // And "a + b <= INT_MAX" (which might overflow) is the
   // same as a <= INT_MAX - b (no overflow)
   return a <= INT_MAX - b;
}

// returns 1 if the product is valid, 0 on overflow.
// negative factors are considered invalid.
static int stbi__mul2sizes_valid(int a, int b) _Writes()
{
   if (a < 0 || b < 0) return 0;
   if (b == 0) return 1; // mul-by-0 is always safe
   // portable way to check for no overflows in a*b
   return a <= INT_MAX/b;
}

#if !defined(STBI_NO_JPEG) || !defined(STBI_NO_PNG) || !defined(STBI_NO_TGA) || !defined(STBI_NO_HDR) || !defined(STBI_NO_GIF)
// returns 1 if "a*b + add" has no negative terms/factors and doesn't overflow
static int stbi__mad2sizes_valid(int a, int b, int add) _Writes()
{
   return stbi__mul2sizes_valid(a, b) && stbi__addsizes_valid(a*b, add);
}
#endif

// returns 1 if "a*b*c + add" has no negative terms/factors and doesn't overflow
static int stbi__mad3sizes_valid(int a, int b, int c, int add) _Writes()
{
   return stbi__mul2sizes_valid(a, b) && stbi__mul2sizes_valid(a*b, c) &&
      stbi__addsizes_valid(a*b*c, add);
}

// returns 1 if "a*b*c*d + add" has no negative terms/factors and doesn't overflow
static int stbi__mad4sizes_valid(int a, int b, int c, int d, int add) _Writes()
{
   return stbi__mul2sizes_valid(a, b) && stbi__mul2sizes_valid(a*b, c) &&
      stbi__mul2sizes_valid(a*b*c, d) && stbi__addsizes_valid(a*b*c*d, add);
}

#if !defined(STBI_NO_JPEG) || !defined(STBI_NO_PNG) || !defined(STBI_NO_TGA) || !defined(STBI_NO_HDR) || !defined(STBI_NO_GIF)
// mallocs with size overflow checking
// (Safe C port: they return bytes; a void * would not say what the memory holds)
static stbi_uc *_Owned _Nullable __sized_by_or_null(a*b + add) stbi__malloc_mad2(int a, int b, int add)
{
   stbi_uc *_Owned _Nullable __indexable p;
   if (a < 0 || b < 0 || add < 0) return NULL;
   if (b != 0 && a > INT_MAX / b) return NULL;
   if (a*b > INT_MAX - add) return NULL;
   p = stbi__malloc(a*b + add);
   return p;
}
#endif

static stbi_uc *_Owned _Nullable __sized_by_or_null(a*b*c + add) stbi__malloc_mad3(int a, int b, int c, int add)
{
   stbi_uc *_Owned _Nullable __indexable p;
   if (a < 0 || b < 0 || c < 0 || add < 0) return NULL;
   if (b != 0 && a > INT_MAX / b) return NULL;
   if (c != 0 && a*b > INT_MAX / c) return NULL;
   if (a*b*c > INT_MAX - add) return NULL;
   p = stbi__malloc(a*b*c + add);
   return p;
}

#if !defined(STBI_NO_LINEAR) || !defined(STBI_NO_HDR) || !defined(STBI_NO_PNM) || !defined(STBI_NO_PNG) || !defined(STBI_NO_PSD)
static stbi_uc *_Owned _Nullable __sized_by_or_null(a*b*c*d + add) stbi__malloc_mad4(int a, int b, int c, int d, int add)
{
   stbi_uc *_Owned _Nullable __indexable p;
   if (a < 0 || b < 0 || c < 0 || d < 0 || add < 0) return NULL;
   if (b != 0 && a > INT_MAX / b) return NULL;
   if (c != 0 && a*b > INT_MAX / c) return NULL;
   if (d != 0 && a*b*c > INT_MAX / d) return NULL;
   if (a*b*c*d > INT_MAX - add) return NULL;
   p = stbi__malloc(a*b*c*d + add);
   return p;
}
#endif

#if !defined(STBI_NO_JPEG) || !defined(STBI_NO_GIF)
// returns 1 if the sum of two signed ints is valid (between -2^31 and 2^31-1 inclusive), 0 on overflow.
static int stbi__addints_valid(int a, int b)
{
   if ((a >= 0) != (b >= 0)) return 1; // a and b have different signs, so no overflow
   if (a < 0 && b < 0) return a >= INT_MIN - b; // same as a + b >= INT_MIN; INT_MIN - b cannot overflow since b < 0.
   return a <= INT_MAX - b;
}
#endif

#if !defined(STBI_NO_JPEG)
// returns 1 if the product of two ints fits in a signed short, 0 on overflow.
static int stbi__mul2shorts_valid(int a, int b)
{
   if (b == 0 || b == -1) return 1; // multiplication by 0 is always 0; check for -1 so SHRT_MIN/b doesn't overflow
   if ((a >= 0) == (b >= 0)) return a <= SHRT_MAX/b; // product is positive, so similar to mul2sizes_valid
   if (b < 0) return a <= SHRT_MIN / b; // same as a * b >= SHRT_MIN
   return a >= SHRT_MIN / b;
}
#endif

// stbi__err - error
// stbi__errpf - error returning pointer to float
// stbi__errpuc - error returning pointer to unsigned char

#ifdef STBI_NO_FAILURE_STRINGS
   #define stbi__err(x,y)  0
#elif defined(STBI_FAILURE_USERMSG)
   #define stbi__err(x,y)  stbi__err(y)
#else
   #define stbi__err(x,y)  stbi__err(x)
#endif

// Safe C port: a function, so the null it returns has the loaders' type
static stbi_uc *_Owned _Nullable __indexable stbi__errpuc_null(int err)
{
   STBI_NOTUSED(err);
   return NULL;
}
#define stbi__errpuc(x,y)  stbi__errpuc_null(stbi__err(x,y))

STBIDEF void stbi_image_free(void *_Owned _Nullable retval_from_stbi_load)
{
   STBI_FREE(retval_from_stbi_load);
}

#ifndef STBI_NO_LINEAR
static float   *stbi__ldr_to_hdr(stbi_uc *data, int x, int y, int comp);
#endif

#ifndef STBI_NO_HDR
static stbi_uc *stbi__hdr_to_ldr(float   *data, int x, int y, int comp);
#endif

// Safe C port: _Atomic, since any thread may set it (stb_image documents the
// global setters as not thread-safe; this makes the race benign)
static _Atomic int stbi__vertically_flip_on_load_global = 0;

STBIDEF void stbi_set_flip_vertically_on_load(int flag_true_if_should_flip)
{
   stbi__vertically_flip_on_load_global = flag_true_if_should_flip;
}

#ifndef STBI_THREAD_LOCAL
#define stbi__vertically_flip_on_load  stbi__vertically_flip_on_load_global
#else
static STBI_THREAD_LOCAL int stbi__vertically_flip_on_load_local, stbi__vertically_flip_on_load_set;

STBIDEF void stbi_set_flip_vertically_on_load_thread(int flag_true_if_should_flip)
{
   stbi__vertically_flip_on_load_local = flag_true_if_should_flip;
   stbi__vertically_flip_on_load_set = 1;
}

#define stbi__vertically_flip_on_load  (stbi__vertically_flip_on_load_set       \
                                         ? stbi__vertically_flip_on_load_local  \
                                         : stbi__vertically_flip_on_load_global)
#endif // STBI_THREAD_LOCAL

// Safe C port: every loader returns bytes. A 16-bit image is two bytes per
// sample in the machine's order, as an array of stbi__uint16 would hold it;
// these read and write one such sample (memcpy, since the bytes are not
// known to be aligned for a stbi__uint16 pointer).
stbi_inline static stbi__uint16 stbi__get16n(const stbi_uc *__indexable p, int i)
{
   stbi__uint16 v;
   memcpy(&v, p + 2*i, 2);
   return v;
}

stbi_inline static void stbi__put16n(stbi_uc *__indexable p, int i, stbi__uint16 v)
{
   memcpy(p + 2*i, &v, 2);
}

static stbi_uc *_Owned _Nullable __indexable stbi__load_main(stbi__context *s, int *x, int *y, int *_Nullable comp, int req_comp, stbi__result_info *ri, int bpc)
{
   memset(ri, 0, sizeof(*ri)); // make sure it's initialized if we add new fields
   ri->bits_per_channel = 8; // default is 8 so most paths don't have to be changed
   ri->channel_order = STBI_ORDER_RGB; // all current input & output are this, but this is here so we can add BGR order
   ri->num_channels = 0;

   if (req_comp < 0 || req_comp > 4) return stbi__errpuc("bad req_comp", "Invalid value for required components");

   // test the formats with a very explicit header first (at least a FOURCC
   // or distinctive magic number first)
   #ifndef STBI_NO_PNG
   if (stbi__png_test(s))  return stbi__png_load(s,x,y,comp,req_comp, ri);
   #endif
   #ifndef STBI_NO_BMP
   if (stbi__bmp_test(s))  return stbi__bmp_load(s,x,y,comp,req_comp, ri);
   #endif
   #ifndef STBI_NO_GIF
   if (stbi__gif_test(s))  return stbi__gif_load(s,x,y,comp,req_comp, ri);
   #endif
   #ifndef STBI_NO_PSD
   if (stbi__psd_test(s))  return stbi__psd_load(s,x,y,comp,req_comp, ri, bpc);
   #else
   STBI_NOTUSED(bpc);
   #endif

   // then the formats that can end up attempting to load with just 1 or 2
   // bytes matching expectations; these are prone to false positives, so
   // try them later
   #ifndef STBI_NO_JPEG
   if (stbi__jpeg_test(s)) return stbi__jpeg_load(s,x,y,comp,req_comp, ri);
   #endif
   #ifndef STBI_NO_PNM
   if (stbi__pnm_test(s))  return stbi__pnm_load(s,x,y,comp,req_comp, ri);
   #endif

   #ifndef STBI_NO_HDR
   if (stbi__hdr_test(s)) {
      float *hdr = stbi__hdr_load(s, x,y,comp,req_comp, ri);
      return stbi__hdr_to_ldr(hdr, *x, *y, req_comp ? req_comp : *comp);
   }
   #endif

   #ifndef STBI_NO_TGA
   // test tga last because it's a crappy test!
   if (stbi__tga_test(s))
      return stbi__tga_load(s,x,y,comp,req_comp, ri);
   #endif

   return stbi__errpuc("unknown image type", "Image not of any known type, or corrupt");
}

static stbi_uc *_Owned _Nullable __sized_by_or_null((size_t)w * h * channels) stbi__convert_16_to_8(stbi_uc *_Owned __sized_by((size_t)w * h * channels * 2) orig, int w, int h, int channels)
   _Pre(0 <= w && w <= STBI_MAX_DIMENSIONS && 0 <= h && h <= STBI_MAX_DIMENSIONS && 0 <= channels && channels <= 4)
{
   int i, img_len;
   stbi_uc *_Owned _Nullable __indexable reduced;

   if (!stbi__mad3sizes_valid(w, h, channels, 0)) { STBI_FREE(orig); stbi__err("too large", "Image too large to convert"); return NULL; }

   img_len = w * h * channels;
   reduced = stbi__malloc(img_len);
   if (reduced == NULL) {
       STBI_FREE(orig);
       stbi__err("outofmem", "Out of memory");
       return NULL;
   }

   for (i = 0; i < img_len; ++i)
      reduced[i] = (stbi_uc)((stbi__get16n(orig, i) >> 8) & 0xFF); // top half of each byte is sufficient approx of 16->8 bit scaling

   STBI_FREE(orig);
   return reduced;
}

static stbi__uint16 *_Owned _Nullable __indexable stbi__convert_8_to_16(stbi_uc *_Owned __sized_by((size_t)w * h * channels) orig, int w, int h, int channels)
   _Pre(0 <= w && w <= STBI_MAX_DIMENSIONS && 0 <= h && h <= STBI_MAX_DIMENSIONS && 0 <= channels && channels <= 4)
{
   int i, img_len;
   stbi__uint16 *_Owned _Nullable __indexable enlarged;

   if (!stbi__mad4sizes_valid(w, h, channels, 2, 0)) { STBI_FREE(orig); stbi__err("too large", "Image too large to convert"); return NULL; }

   img_len = w * h * channels;
   enlarged = stbi__malloc(img_len*2);
   if (enlarged == NULL) {
       STBI_FREE(orig);
       stbi__err("outofmem", "Out of memory");
       return NULL;
   }

   for (i = 0; i < img_len; ++i)
      enlarged[i] = (stbi__uint16)((orig[i] << 8) + orig[i]); // replicate to high and low byte, maps 0->0, 255->0xffff

   STBI_FREE(orig);
   return enlarged;
}

// Safe C port: a 16-bit image comes out of the loaders as bytes; the 16-bit
// API returns it as an array of stbi__uint16, so it is copied into one.
static stbi__uint16 *_Owned _Nullable __indexable stbi__bytes_to_16(stbi_uc *_Owned __sized_by((size_t)w * h * channels * 2) orig, int w, int h, int channels)
   _Pre(0 <= w && w <= STBI_MAX_DIMENSIONS && 0 <= h && h <= STBI_MAX_DIMENSIONS && 0 <= channels && channels <= 4)
{
   int img_len;
   stbi__uint16 *_Owned _Nullable __indexable out;

   if (!stbi__mad4sizes_valid(w, h, channels, 2, 0)) { STBI_FREE(orig); stbi__err("too large", "Image too large to convert"); return NULL; }

   img_len = w * h * channels;
   out = stbi__malloc(img_len*2);
   if (out == NULL) {
       STBI_FREE(orig);
       stbi__err("outofmem", "Out of memory");
       return NULL;
   }
   memcpy(out, orig, (size_t) img_len*2);
   STBI_FREE(orig);
   return out;
}

static void stbi__vertical_flip(stbi_uc *__counted_by((size_t)w * h * bytes_per_pixel) bytes, int w, int h, int bytes_per_pixel)
   _Pre(0 <= w && w <= STBI_MAX_DIMENSIONS && 0 <= h && h <= STBI_MAX_DIMENSIONS && 0 <= bytes_per_pixel && bytes_per_pixel <= 16)
{
   int row;
   size_t bytes_per_row = (size_t)w * bytes_per_pixel;
   stbi_uc temp[2048];

   for (row = 0; row < (h>>1); row++) {
      stbi_uc *__indexable row0 = bytes + row*bytes_per_row;
      stbi_uc *__indexable row1 = bytes + (h - row - 1)*bytes_per_row;
      // swap row0 with row1
      size_t bytes_left = bytes_per_row;
      while (bytes_left) {
         size_t bytes_copy = (bytes_left < sizeof(temp)) ? bytes_left : sizeof(temp);
         memcpy(temp, row0, bytes_copy);
         memcpy(row0, row1, bytes_copy);
         memcpy(row1, temp, bytes_copy);
         row0 += bytes_copy;
         row1 += bytes_copy;
         bytes_left -= bytes_copy;
      }
   }
}

// Safe C port: a condition cannot say that a loader's result holds
// *x * *y * channels samples, so it is tested once for an image. It never
// fails, every loader makes an image of that size.
#ifdef __SAFE_C__
#define STBI__HOLDS(p, size) (__ptr_upper_bound(p) >= p && (size_t)(__ptr_upper_bound(p) - p) >= size)
#else
#define STBI__HOLDS(p, size) 1
#endif
#define STBI__CHECK_IMAGE(p, w, h, channels, bytes) \
   if (w < 0 || w > STBI_MAX_DIMENSIONS || h < 0 || h > STBI_MAX_DIMENSIONS || channels < 0 || channels > 4 || \
       !STBI__HOLDS(p, (size_t)w * h * channels * bytes)) { \
      STBI_FREE(p); \
      stbi__err("bad size", "Internal error"); \
      return NULL; \
   }

// (Safe C port: comp is never null here; the public functions pass their own)
static stbi_uc *_Owned _Nullable __indexable stbi__load_and_postprocess_8bit(stbi__context *s, int *x, int *y, int *comp, int req_comp)
{
   stbi__result_info ri;
   int w, h, channels, bytes;
   stbi_uc *_Owned _Nullable __indexable result = stbi__load_main(s, x, y, comp, req_comp, &ri, 8);

   if (result == NULL)
      return NULL;

   // it is the responsibility of the loaders to make sure we get either 8 or 16 bit.
   STBI_ASSERT(ri.bits_per_channel == 8 || ri.bits_per_channel == 16);

   w = *x; h = *y;
   channels = req_comp ? req_comp : *comp;
   bytes = ri.bits_per_channel == 8 ? 1 : 2;
   STBI__CHECK_IMAGE(result, w, h, channels, bytes);

   // Safe C port: flipped before the conversion (the rows are the same)
   if (stbi__vertically_flip_on_load)
      stbi__vertical_flip(result, w, h, channels * bytes);

   if (bytes != 1)
      return stbi__convert_16_to_8(result, w, h, channels);

   // @TODO: move stbi__convert_format to here

   return result;
}

static stbi__uint16 *_Owned _Nullable __indexable stbi__load_and_postprocess_16bit(stbi__context *s, int *x, int *y, int *comp, int req_comp)
{
   stbi__result_info ri;
   int w, h, channels, bytes;
   stbi_uc *_Owned _Nullable __indexable result = stbi__load_main(s, x, y, comp, req_comp, &ri, 16);

   if (result == NULL)
      return NULL;

   // it is the responsibility of the loaders to make sure we get either 8 or 16 bit.
   STBI_ASSERT(ri.bits_per_channel == 8 || ri.bits_per_channel == 16);

   w = *x; h = *y;
   channels = req_comp ? req_comp : *comp;
   bytes = ri.bits_per_channel == 16 ? 2 : 1;
   STBI__CHECK_IMAGE(result, w, h, channels, bytes);

   // Safe C port: flipped before the conversion (the rows are the same)
   if (stbi__vertically_flip_on_load)
      stbi__vertical_flip(result, w, h, channels * bytes);

   if (bytes != 2)
      return stbi__convert_8_to_16(result, w, h, channels);

   // @TODO: special case RGB-to-Y (and RGBA-to-YA) for 8-bit-to-16-bit case to keep more precision
   return stbi__bytes_to_16(result, w, h, channels);
}

#if !defined(STBI_NO_HDR) && !defined(STBI_NO_LINEAR)
static void stbi__float_postprocess(float *result, int *x, int *y, int *comp, int req_comp)
{
   if (stbi__vertically_flip_on_load && result != NULL) {
      int channels = req_comp ? req_comp : *comp;
      stbi__vertical_flip(result, *x, *y, channels * sizeof(float));
   }
}
#endif

#ifndef STBI_NO_STDIO

#if defined(_WIN32) && defined(STBI_WINDOWS_UTF8)
STBI_EXTERN __declspec(dllimport) int __stdcall MultiByteToWideChar(unsigned int cp, unsigned long flags, const char *str, int cbmb, wchar_t *widestr, int cchwide);
STBI_EXTERN __declspec(dllimport) int __stdcall WideCharToMultiByte(unsigned int cp, unsigned long flags, const wchar_t *widestr, int cchwide, char *str, int cbmb, const char *defchar, int *used_default);
#endif

#if defined(_WIN32) && defined(STBI_WINDOWS_UTF8)
STBIDEF int stbi_convert_wchar_to_utf8(char *buffer, size_t bufferlen, const wchar_t* input)
{
	return WideCharToMultiByte(65001 /* UTF8 */, 0, input, -1, buffer, (int) bufferlen, NULL, NULL);
}
#endif

static FILE *stbi__fopen(char const *filename, char const *mode)
{
   FILE *f;
#if defined(_WIN32) && defined(STBI_WINDOWS_UTF8)
   wchar_t wMode[64];
   wchar_t wFilename[1024];
	if (0 == MultiByteToWideChar(65001 /* UTF8 */, 0, filename, -1, wFilename, sizeof(wFilename)/sizeof(*wFilename)))
      return 0;

	if (0 == MultiByteToWideChar(65001 /* UTF8 */, 0, mode, -1, wMode, sizeof(wMode)/sizeof(*wMode)))
      return 0;

#if defined(_MSC_VER) && _MSC_VER >= 1400
	if (0 != _wfopen_s(&f, wFilename, wMode))
		f = 0;
#else
   f = _wfopen(wFilename, wMode);
#endif

#elif defined(_MSC_VER) && _MSC_VER >= 1400
   if (0 != fopen_s(&f, filename, mode))
      f=0;
#else
   f = fopen(filename, mode);
#endif
   return f;
}


STBIDEF stbi_uc *stbi_load(char const *filename, int *x, int *y, int *comp, int req_comp)
{
   FILE *f = stbi__fopen(filename, "rb");
   unsigned char *result;
   if (!f) return stbi__errpuc("can't fopen", "Unable to open file");
   result = stbi_load_from_file(f,x,y,comp,req_comp);
   fclose(f);
   return result;
}

STBIDEF stbi_uc *stbi_load_from_file(FILE *f, int *x, int *y, int *comp, int req_comp)
{
   unsigned char *result;
   stbi__context s;
   stbi__start_file(&s,f);
   result = stbi__load_and_postprocess_8bit(&s,x,y,comp,req_comp);
   stbi__stop(&s);
   return result;
}

STBIDEF stbi__uint16 *stbi_load_from_file_16(FILE *f, int *x, int *y, int *comp, int req_comp)
{
   stbi__uint16 *result;
   stbi__context s;
   stbi__start_file(&s,f);
   result = stbi__load_and_postprocess_16bit(&s,x,y,comp,req_comp);
   stbi__stop(&s);
   return result;
}

STBIDEF stbi_us *stbi_load_16(char const *filename, int *x, int *y, int *comp, int req_comp)
{
   FILE *f = stbi__fopen(filename, "rb");
   stbi__uint16 *result;
   if (!f) return (stbi_us *) stbi__errpuc("can't fopen", "Unable to open file");
   result = stbi_load_from_file_16(f,x,y,comp,req_comp);
   fclose(f);
   return result;
}


#endif //!STBI_NO_STDIO

STBIDEF stbi_us *_Owned _Nullable __unsafe_indexable stbi_load_16_from_memory(stbi_uc const *__counted_by(len) buffer, int len, int *x, int *y, int *_Nullable channels_in_file, int desired_channels)
{
   stbi__context s = stbi__start_mem(buffer,len);
   // Safe C port: the loaders always get a place for the channel count (stb_image reads it back even when the caller passes none)
   int comp = channels_in_file ? *channels_in_file : 0;
   stbi__uint16 *_Owned _Nullable __indexable result = stbi__load_and_postprocess_16bit(&s,x,y,&comp,desired_channels);
   if (channels_in_file) *channels_in_file = comp;
   return result;
}

STBIDEF stbi_uc *_Owned _Nullable __unsafe_indexable stbi_load_from_memory(stbi_uc const *__counted_by(len) buffer, int len, int *x, int *y, int *_Nullable comp, int req_comp)
{
   stbi__context s = stbi__start_mem(buffer,len);
   int c = comp ? *comp : 0; // (as in stbi_load_16_from_memory)
   stbi_uc *_Owned _Nullable __indexable result = stbi__load_and_postprocess_8bit(&s,x,y,&c,req_comp);
   if (comp) *comp = c;
   return result;
}

#ifndef STBI_NO_GIF
// Safe C port: __unsafe, to hand the delays array to the caller through its
// int **: Safe C has no way to give an owner away through an _Unchecked slot.
// stbi__load_gif_main, which makes it, is checked.
__unsafe STBIDEF stbi_uc *_Owned _Nullable __unsafe_indexable stbi_load_gif_from_memory(stbi_uc const *__counted_by(len) buffer, int len, int *_Unchecked _Nullable __unsafe_indexable *_Nullable delays, int *x, int *y, int *z, int *comp, int req_comp)
{
   stbi__context s = stbi__start_mem(buffer,len);
   int *_Owned _Nullable __indexable d = NULL;
   stbi_uc *_Owned _Nullable __indexable result;

   if (req_comp < 0 || req_comp > 4)
      return stbi__errpuc("bad req_comp", "Invalid number of required components");

   result = stbi__load_gif_main(&s, &d, delays != NULL, x, y, z, comp, req_comp);
   if (delays) *delays = d;
   return result;
}
#endif

#ifndef STBI_NO_LINEAR
static float *stbi__loadf_main(stbi__context *s, int *x, int *y, int *comp, int req_comp)
{
   unsigned char *data;
   #ifndef STBI_NO_HDR
   if (stbi__hdr_test(s)) {
      stbi__result_info ri;
      float *hdr_data = stbi__hdr_load(s,x,y,comp,req_comp, &ri);
      if (hdr_data)
         stbi__float_postprocess(hdr_data,x,y,comp,req_comp);
      return hdr_data;
   }
   #endif
   data = stbi__load_and_postprocess_8bit(s, x, y, comp, req_comp);
   if (data)
      return stbi__ldr_to_hdr(data, *x, *y, req_comp ? req_comp : *comp);
   return stbi__errpf("unknown image type", "Image not of any known type, or corrupt");
}

STBIDEF float *stbi_loadf_from_memory(stbi_uc const *buffer, int len, int *x, int *y, int *comp, int req_comp)
{
   stbi__context s;
   stbi__start_mem(&s,buffer,len);
   return stbi__loadf_main(&s,x,y,comp,req_comp);
}

STBIDEF float *stbi_loadf_from_callbacks(stbi_io_callbacks const *clbk, void *user, int *x, int *y, int *comp, int req_comp)
{
   float *result;
   stbi__context s;
   stbi__start_callbacks(&s, (stbi_io_callbacks *) clbk, user);
   result = stbi__loadf_main(&s,x,y,comp,req_comp);
   stbi__stop(&s);
   return result;
}

#ifndef STBI_NO_STDIO
STBIDEF float *stbi_loadf(char const *filename, int *x, int *y, int *comp, int req_comp)
{
   float *result;
   FILE *f = stbi__fopen(filename, "rb");
   if (!f) return stbi__errpf("can't fopen", "Unable to open file");
   result = stbi_loadf_from_file(f,x,y,comp,req_comp);
   fclose(f);
   return result;
}

STBIDEF float *stbi_loadf_from_file(FILE *f, int *x, int *y, int *comp, int req_comp)
{
   float *result;
   stbi__context s;
   stbi__start_file(&s,f);
   result = stbi__loadf_main(&s,x,y,comp,req_comp);
   stbi__stop(&s);
   return result;
}
#endif // !STBI_NO_STDIO

#endif // !STBI_NO_LINEAR

// these is-hdr-or-not is defined independent of whether STBI_NO_LINEAR is
// defined, for API simplicity; if STBI_NO_LINEAR is defined, it always
// reports false!

STBIDEF int stbi_is_hdr_from_memory(stbi_uc const *__counted_by(len) buffer, int len)
{
   #ifndef STBI_NO_HDR
   stbi__context s;
   stbi__start_mem(&s,buffer,len);
   return stbi__hdr_test(&s);
   #else
   STBI_NOTUSED(buffer);
   STBI_NOTUSED(len);
   return 0;
   #endif
}

#ifndef STBI_NO_STDIO
STBIDEF int      stbi_is_hdr          (char const *filename)
{
   FILE *f = stbi__fopen(filename, "rb");
   int result=0;
   if (f) {
      result = stbi_is_hdr_from_file(f);
      fclose(f);
   }
   return result;
}

STBIDEF int stbi_is_hdr_from_file(FILE *f)
{
   #ifndef STBI_NO_HDR
   int res;
   stbi__context s;
   stbi__start_file(&s,f);
   res = stbi__hdr_test(&s);
   stbi__stop(&s);
   return res;
   #else
   STBI_NOTUSED(f);
   return 0;
   #endif
}
#endif // !STBI_NO_STDIO

#ifndef STBI_NO_LINEAR
static float stbi__l2h_gamma=2.2f, stbi__l2h_scale=1.0f;

STBIDEF void   stbi_ldr_to_hdr_gamma(float gamma) { stbi__l2h_gamma = gamma; }
STBIDEF void   stbi_ldr_to_hdr_scale(float scale) { stbi__l2h_scale = scale; }
#endif

#ifndef STBI_NO_HDR // (Safe C port: HDR is left out, and these set only what it reads)
static float stbi__h2l_gamma_i=1.0f/2.2f, stbi__h2l_scale_i=1.0f;

STBIDEF void   stbi_hdr_to_ldr_gamma(float gamma) { stbi__h2l_gamma_i = 1/gamma; }
STBIDEF void   stbi_hdr_to_ldr_scale(float scale) { stbi__h2l_scale_i = 1/scale; }
#endif


//////////////////////////////////////////////////////////////////////////////
//
// Common code used by all image loaders
//

enum
{
   STBI__SCAN_load=0,
   STBI__SCAN_type,
   STBI__SCAN_header
};

stbi_inline static stbi_uc stbi__get8(stbi__context *s) _Writes(s)
{
   if (s->pos < s->buflen)
      return s->buffer[s->pos++];
   return 0;
}

#if defined(STBI_NO_JPEG) && defined(STBI_NO_HDR) && defined(STBI_NO_PNM)
// nothing
#else
stbi_inline static int stbi__at_eof(stbi__context *s)
{
   return s->pos >= s->buflen;
}
#endif

#if defined(STBI_NO_JPEG) && defined(STBI_NO_PNG) && defined(STBI_NO_BMP) && defined(STBI_NO_PSD) && defined(STBI_NO_TGA) && defined(STBI_NO_GIF)
// nothing
#else
static void stbi__skip(stbi__context *s, int n) _Writes(s)
{
   if (n == 0) return;  // already there!
   if (n < 0) {
      s->pos = s->buflen;
      return;
   }
   // Safe C port: stop at the end (a position past it reads as the end did)
   if (n > s->buflen - s->pos)
      s->pos = s->buflen;
   else
      s->pos += n;
}
#endif

#if defined(STBI_NO_PNG) && defined(STBI_NO_TGA) && defined(STBI_NO_PNM)
// nothing
#else
static int stbi__getn(stbi__context *s, stbi_uc *__indexable buffer, int n) _Writes(s, buffer)
{
   if (n <= 0) return 1;
   if (n <= s->buflen - s->pos) {
      memcpy(buffer, s->buffer + s->pos, n);
      s->pos += n;
      return 1;
   } else
      return 0;
}
#endif

#if defined(STBI_NO_JPEG) && defined(STBI_NO_PNG) && defined(STBI_NO_PSD)
// nothing
#else
static int stbi__get16be(stbi__context *s) _Writes(s)
{
   int z = stbi__get8(s);
   return (z << 8) + stbi__get8(s);
}
#endif

#if defined(STBI_NO_PNG) && defined(STBI_NO_PSD)
// nothing
#else
static stbi__uint32 stbi__get32be(stbi__context *s) _Writes(s)
{
   stbi__uint32 z = stbi__get16be(s);
   return (z << 16) + stbi__get16be(s);
}
#endif

#if defined(STBI_NO_BMP) && defined(STBI_NO_TGA) && defined(STBI_NO_GIF)
// nothing
#else
static int stbi__get16le(stbi__context *s)
{
   int z = stbi__get8(s);
   return z + (stbi__get8(s) << 8);
}
#endif

#ifndef STBI_NO_BMP
static stbi__uint32 stbi__get32le(stbi__context *s)
{
   stbi__uint32 z = stbi__get16le(s);
   z += (stbi__uint32)stbi__get16le(s) << 16;
   return z;
}
#endif

#define STBI__BYTECAST(x)  ((stbi_uc) ((x) & 255))  // truncate int to byte without warnings

#if defined(STBI_NO_JPEG) && defined(STBI_NO_PNG) && defined(STBI_NO_BMP) && defined(STBI_NO_PSD) && defined(STBI_NO_TGA) && defined(STBI_NO_GIF) && defined(STBI_NO_PNM)
// nothing
#else
//////////////////////////////////////////////////////////////////////////////
//
//  generic converter from built-in img_n to req_comp
//    individual types do this automatically as much as possible (e.g. jpeg
//    does all cases internally since it needs to colorspace convert anyway,
//    and it never has alpha, so very few cases ). png can automatically
//    interleave an alpha=255 channel, but falls back to this for other cases
//
//  assume data buffer is malloced, so malloc a new one and free that one
//  only failure mode is malloc failing

static stbi_uc stbi__compute_y(int r, int g, int b)
{
   return (stbi_uc) (((r*77) + (g*150) +  (29*b)) >> 8);
}
#endif

#if defined(STBI_NO_PNG) && defined(STBI_NO_BMP) && defined(STBI_NO_PSD) && defined(STBI_NO_TGA) && defined(STBI_NO_GIF) && defined(STBI_NO_PNM)
// nothing
#else
static stbi_uc *_Owned _Nullable __indexable stbi__convert_format(stbi_uc *_Owned _Nullable __sized_by_or_null((int)x * (int)y * img_n) data, int img_n, int req_comp, unsigned int x, unsigned int y)
{
   int i,j;
   stbi_uc *_Owned _Nullable __indexable good;

   if (req_comp == img_n || !data) return data;
   STBI_ASSERT(req_comp >= 1 && req_comp <= 4);
   // Safe C port: the switch below tells the counts apart only in this range
   if (img_n < 1 || img_n > 4 || req_comp < 1 || req_comp > 4 || x > INT_MAX || y > INT_MAX) {
      STBI_FREE(data);
      return stbi__errpuc("unsupported", "Unsupported format conversion");
   }

   good = stbi__malloc_mad3(req_comp, x, y, 0);
   if (good == NULL) {
      STBI_FREE(data);
      return stbi__errpuc("outofmem", "Out of memory");
   }
   if (x == 0 || y == 0) {
      STBI_FREE(data);
      return good;
   }

   for (j=0; j < (int) y; ++j) {
      stbi_uc *__indexable src  = data + j * x * img_n   ;
      stbi_uc *__indexable dest = good + j * x * req_comp;

      #define STBI__COMBO(a,b)  ((a)*8+(b))
      #define STBI__CASE(a,b)   case STBI__COMBO(a,b): for(i=x-1; i >= 0; --i, src += a, dest += b)
      // convert source image with img_n components to one with req_comp components;
      // avoid switch per pixel, so use switch per scanline and massive macros
      switch (STBI__COMBO(img_n, req_comp)) {
         STBI__CASE(1,2) { dest[0]=src[0]; dest[1]=255;                                     } break;
         STBI__CASE(1,3) { dest[0]=dest[1]=dest[2]=src[0];                                  } break;
         STBI__CASE(1,4) { dest[0]=dest[1]=dest[2]=src[0]; dest[3]=255;                     } break;
         STBI__CASE(2,1) { dest[0]=src[0];                                                  } break;
         STBI__CASE(2,3) { dest[0]=dest[1]=dest[2]=src[0];                                  } break;
         STBI__CASE(2,4) { dest[0]=dest[1]=dest[2]=src[0]; dest[3]=src[1];                  } break;
         STBI__CASE(3,4) { dest[0]=src[0];dest[1]=src[1];dest[2]=src[2];dest[3]=255;        } break;
         STBI__CASE(3,1) { dest[0]=stbi__compute_y(src[0],src[1],src[2]);                   } break;
         STBI__CASE(3,2) { dest[0]=stbi__compute_y(src[0],src[1],src[2]); dest[1] = 255;    } break;
         STBI__CASE(4,1) { dest[0]=stbi__compute_y(src[0],src[1],src[2]);                   } break;
         STBI__CASE(4,2) { dest[0]=stbi__compute_y(src[0],src[1],src[2]); dest[1] = src[3]; } break;
         STBI__CASE(4,3) { dest[0]=src[0];dest[1]=src[1];dest[2]=src[2];                    } break;
         default: STBI_ASSERT(0); STBI_FREE(data); STBI_FREE(good); return stbi__errpuc("unsupported", "Unsupported format conversion");
      }
      #undef STBI__CASE
   }

   STBI_FREE(data);
   return good;
}
#endif

#if defined(STBI_NO_PNG) && defined(STBI_NO_PSD) && defined(STBI_NO_PNM)
// nothing
#else
static stbi__uint16 stbi__compute_y_16(int r, int g, int b)
{
   return (stbi__uint16) (((r*77) + (g*150) +  (29*b)) >> 8);
}
#endif

#if defined(STBI_NO_PNG) && defined(STBI_NO_PSD) && defined(STBI_NO_PNM)
// nothing
#else
// (Safe C port: on bytes holding 16-bit samples; see stbi__get16n)
static stbi_uc *_Owned _Nullable __indexable stbi__convert_format16(stbi_uc *_Owned _Nullable __indexable data, int img_n, int req_comp, unsigned int x, unsigned int y)
{
   int i,j;
   stbi_uc *_Owned _Nullable __indexable good;

   if (req_comp == img_n || !data) return data;
   STBI_ASSERT(req_comp >= 1 && req_comp <= 4);

   good = stbi__malloc_mad4(req_comp, x, y, 2, 0);
   if (good == NULL) {
      STBI_FREE(data);
      return stbi__errpuc("outofmem", "Out of memory");
   }

   for (j=0; j < (int) y; ++j) {
      int src  = j * x * img_n   ; // sample indexes
      int dest = j * x * req_comp;
      #define S(k)    stbi__get16n(data, src+(k))
      #define D(k,v)  stbi__put16n(good, dest+(k), (stbi__uint16) (v))

      #define STBI__COMBO(a,b)  ((a)*8+(b))
      #define STBI__CASE(a,b)   case STBI__COMBO(a,b): for(i=x-1; i >= 0; --i, src += a, dest += b)
      // convert source image with img_n components to one with req_comp components;
      // avoid switch per pixel, so use switch per scanline and massive macros
      switch (STBI__COMBO(img_n, req_comp)) {
         STBI__CASE(1,2) { D(0,S(0)); D(1,0xffff);                                     } break;
         STBI__CASE(1,3) { D(0,S(0)); D(1,S(0)); D(2,S(0));                            } break;
         STBI__CASE(1,4) { D(0,S(0)); D(1,S(0)); D(2,S(0)); D(3,0xffff);               } break;
         STBI__CASE(2,1) { D(0,S(0));                                                  } break;
         STBI__CASE(2,3) { D(0,S(0)); D(1,S(0)); D(2,S(0));                            } break;
         STBI__CASE(2,4) { D(0,S(0)); D(1,S(0)); D(2,S(0)); D(3,S(1));                 } break;
         STBI__CASE(3,4) { D(0,S(0)); D(1,S(1)); D(2,S(2)); D(3,0xffff);               } break;
         STBI__CASE(3,1) { D(0,stbi__compute_y_16(S(0),S(1),S(2)));                    } break;
         STBI__CASE(3,2) { D(0,stbi__compute_y_16(S(0),S(1),S(2))); D(1,0xffff);       } break;
         STBI__CASE(4,1) { D(0,stbi__compute_y_16(S(0),S(1),S(2)));                    } break;
         STBI__CASE(4,2) { D(0,stbi__compute_y_16(S(0),S(1),S(2))); D(1,S(3));         } break;
         STBI__CASE(4,3) { D(0,S(0)); D(1,S(1)); D(2,S(2));                            } break;
         default: STBI_ASSERT(0); STBI_FREE(data); STBI_FREE(good); return stbi__errpuc("unsupported", "Unsupported format conversion");
      }
      #undef STBI__CASE
      #undef S
      #undef D
   }

   STBI_FREE(data);
   return good;
}
#endif

#ifndef STBI_NO_LINEAR
static float   *stbi__ldr_to_hdr(stbi_uc *data, int x, int y, int comp)
{
   int i,k,n;
   float *output;
   float gamma_lut[256];
   if (!data) return NULL;
   output = (float *) stbi__malloc_mad4(x, y, comp, sizeof(float), 0);
   if (output == NULL) { STBI_FREE(data); return stbi__errpf("outofmem", "Out of memory"); }
   // use a LUT for gamma since there's only 256 possible inputs
   for (i=0; i < 256; ++i) {
      gamma_lut[i] = (float) (pow(i/255.0f, stbi__l2h_gamma) * stbi__l2h_scale);
   }
   // compute number of non-alpha components
   if (comp & 1) n = comp; else n = comp-1;
   for (i=0; i < x*y; ++i) {
      for (k=0; k < n; ++k) {
         output[i*comp + k] = gamma_lut[data[i*comp+k]];
      }
   }
   if (n < comp) {
      for (i=0; i < x*y; ++i) {
         output[i*comp + n] = data[i*comp + n]/255.0f;
      }
   }
   STBI_FREE(data);
   return output;
}
#endif

#ifndef STBI_NO_HDR
#define stbi__float2int(x)   ((int) (x))
static stbi_uc *stbi__hdr_to_ldr(float   *data, int x, int y, int comp)
{
   int i,k,n;
   stbi_uc *output;
   if (!data) return NULL;
   output = (stbi_uc *) stbi__malloc_mad3(x, y, comp, 0);
   if (output == NULL) { STBI_FREE(data); return stbi__errpuc("outofmem", "Out of memory"); }
   // compute number of non-alpha components
   if (comp & 1) n = comp; else n = comp-1;
   for (i=0; i < x*y; ++i) {
      for (k=0; k < n; ++k) {
         float z = (float) pow(data[i*comp+k]*stbi__h2l_scale_i, stbi__h2l_gamma_i) * 255 + 0.5f;
         if (z < 0) z = 0;
         if (z > 255) z = 255;
         output[i*comp + k] = (stbi_uc) stbi__float2int(z);
      }
      if (k < comp) {
         float z = data[i*comp+k] * 255 + 0.5f;
         if (z < 0) z = 0;
         if (z > 255) z = 255;
         output[i*comp + k] = (stbi_uc) stbi__float2int(z);
      }
   }
   STBI_FREE(data);
   return output;
}
#endif

//////////////////////////////////////////////////////////////////////////////
//
//  "baseline" JPEG/JFIF decoder
//
//    simple implementation
//      - doesn't support delayed output of y-dimension
//      - simple interface (only one output format: 8-bit interleaved RGB)
//      - doesn't try to recover corrupt jpegs
//      - doesn't allow partial loading, loading multiple at once
//      - still fast on x86 (copying globals into locals doesn't help x86)
//      - allocates lots of intermediate memory (full size of all components)
//        - non-interleaved case requires this anyway
//        - allows good upsampling (see next)
//    high-quality
//      - upsampled channels are bilinearly interpolated, even across blocks
//      - quality integer IDCT derived from IJG's 'slow'
//    performance
//      - fast huffman; reasonable integer IDCT
//      - some SIMD kernels for common paths on targets with SSE2/NEON
//      - uses a lot of intermediate memory, could cache poorly

#ifndef STBI_NO_JPEG

// huffman decoding acceleration
#define FAST_BITS   9  // larger handles more cases; smaller stomps less cache

typedef struct
{
   stbi_uc  fast[1 << FAST_BITS];
   // weirdly, repacking this into AoS is a 10% speed loss, instead of a win
   stbi__uint16 code[256];
   stbi_uc  values[256];
   stbi_uc  size[257];
   unsigned int maxcode[18];
   int    delta[17];   // old 'firstsymbol' - old 'firstcode'
} _Invariant(size[] <= 16) stbi__huffman;

// Safe C port: what the entropy decoder changes, apart from the tables it
// reads, so that the decoder can be handed this part to change and the
// tables (in the same stbi__jpeg) to read in one call
typedef struct
{
   stbi__uint32   code_buffer; // jpeg entropy-coded buffer
   int            code_bits;   // number of valid bits
   unsigned char  marker;      // marker seen while filling entropy buffer
   int            nomore;      // flag if we saw a marker so must stop

   int            spec_start;
   int            spec_end;
   int            succ_high;
   int            succ_low;
   int            eob_run;

   int            dc_pred[4];  // (was img_comp[].dc_pred)
} _Invariant(0 <= spec_start && spec_start <= 63 && spec_end <= 63) stbi__jpeg_scan;

typedef void (*stbi__idct_kernel)(stbi_uc *__counted_by(7*out_stride + 8) out, int out_stride, short data[64])
   _Pre(0 <= out_stride && out_stride - 32 <= STBI_MAX_DIMENSIONS);
// (Safe C port: the rows have their sizes; a pixel is written as 4 bytes, so
// with step 3 the last one takes a byte more)
typedef void (*stbi__ycbcr_kernel)(stbi_uc *__counted_by(count*step + 1) out, const stbi_uc *__counted_by(count) y, const stbi_uc *__counted_by(count) pcb, const stbi_uc *__counted_by(count) pcr, int count, int step)
   _Pre(0 <= count && count <= STBI_MAX_DIMENSIONS && 3 <= step && step <= 4);
typedef void (*stbi__resample_kernel)(stbi_uc *__counted_by(w*hs) out, const stbi_uc *__counted_by(w) in_near, const stbi_uc *__counted_by(w) in_far, int w, int hs)
   _Pre(1 <= w && w <= STBI_MAX_DIMENSIONS && 1 <= hs && hs <= 4);

typedef struct
{
   stbi__huffman huff_dc[4];
   stbi__huffman huff_ac[4];
   stbi__uint16 dequant[4][64];
   stbi__int16 fast_ac[4][1 << FAST_BITS];

// sizes for components, interleaved MCUs
   int img_h_max, img_v_max;
   int img_mcu_x, img_mcu_y;
   int img_mcu_w, img_mcu_h;

// definition of jpeg image component
   struct stbi__jpeg_comp
   {
      int id;
      int h,v;
      int tq;
      int hd,ha;

      int x,y,w2,h2;
      // Safe C port: the planes own their memory, and each pointer carries its
      // bounds (no 16-byte alignment: that was for the SIMD kernels)
      stbi_uc *_Owned _Nullable __counted_by_or_null(size) data;
      int size; // (Safe C port: w2*h2)
      stbi_uc *_Owned _Nullable __counted_by_or_null(line_n) linebuf;
      int line_n;
      short   *_Owned _Nullable __indexable coeff;   // progressive only
      int      coeff_w, coeff_h; // number of 8x8 coefficient blocks
   } _Invariant(0 <= w2 && w2 - 32 <= STBI_MAX_DIMENSIONS && 0 <= tq && tq <= 3 && 0 <= hd && hd <= 3 && 0 <= ha && ha <= 3) img_comp[4];

   stbi__jpeg_scan sc;

   int            progressive;
   int            jfif;
   int            app14_color_transform; // Adobe APP14 tag
   int            rgb;

   int scan_n;
   int order[4];
   int restart_interval, todo;

// kernels
   stbi__idct_kernel idct_block_kernel;
   stbi__ycbcr_kernel YCbCr_to_RGB_kernel;
   stbi__resample_kernel resample_row_hv_2_kernel;
} _Invariant(scan_n <= 4 && 0 <= order[] && order[] <= 3) stbi__jpeg;

static int stbi__build_huffman(stbi__huffman *h, const int *__counted_by(16) count)
{
   int i,j,k=0;
   unsigned int code;
   // build size list for each symbol (from JPEG spec)
   for (i=0; i < 16; ++i) {
      for (j=0; j < count[i]; ++j) {
         h->size[k++] = (stbi_uc) (i+1);
         if(k >= 257) return stbi__err("bad size list","Corrupt JPEG");
      }
   }
   h->size[k] = 0;

   // compute actual symbols (from jpeg spec)
   code = 0;
   k = 0;
   for(j=1; j <= 16; ++j) {
      // compute delta to add to code to compute symbol id
      h->delta[j] = k - code;
      if (h->size[k] == j) {
         while (h->size[k] == j)
            h->code[k++] = (stbi__uint16) (code++);
         if (code-1 >= (1u << j)) return stbi__err("bad code lengths","Corrupt JPEG");
      }
      // compute largest code + 1 for this size, preshifted as needed later
      h->maxcode[j] = code << (16-j);
      code <<= 1;
   }
   h->maxcode[j] = 0xffffffff;

   // build non-spec acceleration table; 255 is flag for not-accelerated
   memset(h->fast, 255, 1 << FAST_BITS);
   for (i=0; i < k; ++i) {
      int s = h->size[i];
      if (s <= FAST_BITS) {
         int c = h->code[i] << (FAST_BITS-s);
         int m = 1 << (FAST_BITS-s);
         for (j=0; j < m; ++j) {
            h->fast[c+j] = (stbi_uc) i;
         }
      }
   }
   return 1;
}

// build a table that decodes both magnitude and value of small ACs in
// one go.
static void stbi__build_fast_ac(stbi__int16 *__counted_by(1 << FAST_BITS) fast_ac, const stbi__huffman *h)
{
   int i;
   for (i=0; i < (1 << FAST_BITS); ++i) {
      stbi_uc fast = h->fast[i];
      fast_ac[i] = 0;
      if (fast < 255) {
         int rs = h->values[fast];
         int run = (rs >> 4) & 15;
         int magbits = rs & 15;
         int len = h->size[fast];

         if (magbits && len + magbits <= FAST_BITS) {
            // magnitude code followed by receive_extend code
            int k = ((i << len) & ((1 << FAST_BITS) - 1)) >> (FAST_BITS - magbits);
            int m = 1 << (magbits - 1);
            if (k < m) k += (~0U << magbits) + 1;
            // if the result is small enough, we can fit it in fast_ac table
            if (k >= -128 && k <= 127)
               fast_ac[i] = (stbi__int16) ((k * 256) + (run * 16) + (len + magbits));
         }
      }
   }
}

static void stbi__grow_buffer_unsafe(stbi__context *s, stbi__jpeg_scan *j)
{
   do {
      unsigned int b = j->nomore ? 0 : stbi__get8(s);
      if (b == 0xff) {
         int c = stbi__get8(s);
         while (c == 0xff) c = stbi__get8(s); // consume fill bytes
         if (c != 0) {
            j->marker = (unsigned char) c;
            j->nomore = 1;
            return;
         }
      }
      j->code_buffer |= b << (24 - j->code_bits);
      j->code_bits += 8;
   } while (j->code_bits <= 24);
}

// (1 << n) - 1
static const stbi__uint32 stbi__bmask[17]={0,1,3,7,15,31,63,127,255,511,1023,2047,4095,8191,16383,32767,65535};

// decode a jpeg huffman value from the bitstream
stbi_inline static int stbi__jpeg_huff_decode(stbi__context *ctx, stbi__jpeg_scan *j, const stbi__huffman *h)
   _Post(-1 <= return && return <= 255)
{
   unsigned int temp;
   int c,k;

   if (j->code_bits < 16) stbi__grow_buffer_unsafe(ctx, j);

   // look at the top FAST_BITS and determine what symbol ID it is,
   // if the code is <= FAST_BITS
   c = (j->code_buffer >> (32 - FAST_BITS)) & ((1 << FAST_BITS)-1);
   k = h->fast[c];
   if (k < 255) {
      int s = h->size[k];
      if (s > j->code_bits)
         return -1;
      j->code_buffer <<= s;
      j->code_bits -= s;
      return h->values[k];
   }

   // naive test is to shift the code_buffer down so k bits are
   // valid, then test against maxcode. To speed this up, we've
   // preshifted maxcode left so that it has (16-k) 0s at the
   // end; in other words, regardless of the number of bits, it
   // wants to be compared against something shifted to have 16;
   // that way we don't need to shift inside the loop.
   temp = j->code_buffer >> 16;
   for (k=FAST_BITS+1 ; ; ++k)
      if (temp < h->maxcode[k])
         break;
   if (k == 17) {
      // error! code not found
      j->code_bits -= 16;
      return -1;
   }

   if (k > j->code_bits)
      return -1;

   // convert the huffman code to the symbol id
   c = ((j->code_buffer >> (32 - k)) & stbi__bmask[k]) + h->delta[k];
   if(c < 0 || c >= 256) // symbol id out of bounds!
       return -1;
   STBI_ASSERT((((j->code_buffer) >> (32 - h->size[c])) & stbi__bmask[h->size[c]]) == h->code[c]);

   // convert the id to a symbol
   j->code_bits -= k;
   j->code_buffer <<= k;
   return h->values[c];
}

// bias[n] = (-1<<n) + 1
static const int stbi__jbias[16] = {0,-1,-3,-7,-15,-31,-63,-127,-255,-511,-1023,-2047,-4095,-8191,-16383,-32767};

// combined JPEG 'receive' and JPEG 'extend', since baseline
// always extends everything it receives.
stbi_inline static int stbi__extend_receive(stbi__context *ctx, stbi__jpeg_scan *j, int n)
   _Pre(0 <= n && n <= 15)
{
   unsigned int k;
   int sgn;
   if (j->code_bits < n) stbi__grow_buffer_unsafe(ctx, j);
   if (j->code_bits < n) return 0; // ran out of bits from stream, return 0s intead of continuing

   sgn = j->code_buffer >> 31; // sign bit always in MSB; 0 if MSB clear (positive), 1 if MSB set (negative)
   k = stbi_lrot(j->code_buffer, n);
   j->code_buffer = k & ~stbi__bmask[n];
   k &= stbi__bmask[n];
   j->code_bits -= n;
   return k + (stbi__jbias[n] & (sgn - 1));
}

// get some unsigned bits
stbi_inline static int stbi__jpeg_get_bits(stbi__context *ctx, stbi__jpeg_scan *j, int n)
   _Pre(0 <= n && n <= 16)
{
   unsigned int k;
   if (j->code_bits < n) stbi__grow_buffer_unsafe(ctx, j);
   if (j->code_bits < n) return 0; // ran out of bits from stream, return 0s intead of continuing
   k = stbi_lrot(j->code_buffer, n);
   j->code_buffer = k & ~stbi__bmask[n];
   k &= stbi__bmask[n];
   j->code_bits -= n;
   return k;
}

stbi_inline static int stbi__jpeg_get_bit(stbi__context *ctx, stbi__jpeg_scan *j)
{
   unsigned int k;
   if (j->code_bits < 1) stbi__grow_buffer_unsafe(ctx, j);
   if (j->code_bits < 1) return 0; // ran out of bits from stream, return 0s intead of continuing
   k = j->code_buffer;
   j->code_buffer <<= 1;
   --j->code_bits;
   return k & 0x80000000;
}

// given a value that's at position X in the zigzag stream,
// where does it appear in the 8x8 matrix coded as row-major?
static const stbi_uc stbi__jpeg_dezigzag[64+15] =
{
    0,  1,  8, 16,  9,  2,  3, 10,
   17, 24, 32, 25, 18, 11,  4,  5,
   12, 19, 26, 33, 40, 48, 41, 34,
   27, 20, 13,  6,  7, 14, 21, 28,
   35, 42, 49, 56, 57, 50, 43, 36,
   29, 22, 15, 23, 30, 37, 44, 51,
   58, 59, 52, 45, 38, 31, 39, 46,
   53, 60, 61, 54, 47, 55, 62, 63,
   // let corrupt input sample past end
   63, 63, 63, 63, 63, 63, 63, 63,
   63, 63, 63, 63, 63, 63, 63
};

// decode one 64-entry block--
static int stbi__jpeg_decode_block(stbi__context *ctx, stbi__jpeg_scan *j, short *__counted_by(64) data, const stbi__huffman *hdc, const stbi__huffman *hac, const stbi__int16 *__counted_by(1 << FAST_BITS) fac, int b, const stbi__uint16 *__counted_by(64) dequant)
   _Pre(0 <= b && b <= 3)
{
   int diff,dc,k;
   int t;

   if (j->code_bits < 16) stbi__grow_buffer_unsafe(ctx, j);
   t = stbi__jpeg_huff_decode(ctx, j, hdc);
   if (t < 0 || t > 15) return stbi__err("bad huffman code","Corrupt JPEG");

   // 0 all the ac values now so we can do it 32-bits at a time
   memset(data,0,64*sizeof(data[0]));

   diff = t ? stbi__extend_receive(ctx, j, t) : 0;
   if (!stbi__addints_valid(j->dc_pred[b], diff)) return stbi__err("bad delta","Corrupt JPEG");
   dc = j->dc_pred[b] + diff;
   j->dc_pred[b] = dc;
   if (!stbi__mul2shorts_valid(dc, dequant[0])) return stbi__err("can't merge dc and ac", "Corrupt JPEG");
   data[0] = (short) (dc * dequant[0]);

   // decode AC components, see JPEG spec
   k = 1;
   do {
      unsigned int zig;
      int c,r,s;
      if (j->code_bits < 16) stbi__grow_buffer_unsafe(ctx, j);
      c = (j->code_buffer >> (32 - FAST_BITS)) & ((1 << FAST_BITS)-1);
      r = fac[c];
      if (r) { // fast-AC path
         k += (r >> 4) & 15; // run
         s = r & 15; // combined length
         if (s > j->code_bits) return stbi__err("bad huffman code", "Combined length longer than code bits available");
         j->code_buffer <<= s;
         j->code_bits -= s;
         // decode into unzigzag'd location
         zig = stbi__jpeg_dezigzag[k++];
         data[zig] = (short) ((r >> 8) * dequant[zig]);
      } else {
         int rs = stbi__jpeg_huff_decode(ctx, j, hac);
         if (rs < 0) return stbi__err("bad huffman code","Corrupt JPEG");
         s = rs & 15;
         r = rs >> 4;
         if (s == 0) {
            if (rs != 0xf0) break; // end block
            k += 16;
         } else {
            k += r;
            // decode into unzigzag'd location
            zig = stbi__jpeg_dezigzag[k++];
            data[zig] = (short) (stbi__extend_receive(ctx, j, s) * dequant[zig]);
         }
      }
   } while (k < 64);
   return 1;
}

static int stbi__jpeg_decode_block_prog_dc(stbi__context *ctx, stbi__jpeg_scan *j, short *__counted_by(64) data, const stbi__huffman *hdc, int b)
   _Pre(0 <= b && b <= 3)
{
   int diff,dc;
   int t;
   if (j->spec_end != 0) return stbi__err("can't merge dc and ac", "Corrupt JPEG");

   if (j->code_bits < 16) stbi__grow_buffer_unsafe(ctx, j);

   if (j->succ_high == 0) {
      // first scan for DC coefficient, must be first
      t = stbi__jpeg_huff_decode(ctx, j, hdc);
      if (t < 0 || t > 15) return stbi__err("can't merge dc and ac", "Corrupt JPEG");
      diff = t ? stbi__extend_receive(ctx, j, t) : 0;

      if (!stbi__addints_valid(j->dc_pred[b], diff)) return stbi__err("bad delta", "Corrupt JPEG");
      dc = j->dc_pred[b] + diff;
      j->dc_pred[b] = dc;
      if (!stbi__mul2shorts_valid(dc, 1 << j->succ_low)) return stbi__err("can't merge dc and ac", "Corrupt JPEG");
      data[0] = (short) (dc * (1 << j->succ_low));
   } else {
      // refinement scan for DC coefficient
      if (stbi__jpeg_get_bit(ctx, j))
         data[0] += (short) (1 << j->succ_low);
   }
   return 1;
}

// @OPTIMIZE: store non-zigzagged during the decode passes,
// and only de-zigzag when dequantizing
static int stbi__jpeg_decode_block_prog_ac(stbi__context *ctx, stbi__jpeg_scan *j, short *__counted_by(64) data, const stbi__huffman *hac, const stbi__int16 *__counted_by(1 << FAST_BITS) fac)
{
   int k;
   if (j->spec_start == 0) return stbi__err("can't merge dc and ac", "Corrupt JPEG");

   if (j->succ_high == 0) {
      int shift = j->succ_low;

      if (j->eob_run) {
         --j->eob_run;
         return 1;
      }

      k = j->spec_start;
      do {
         unsigned int zig;
         int c,r,s;
         if (j->code_bits < 16) stbi__grow_buffer_unsafe(ctx, j);
         c = (j->code_buffer >> (32 - FAST_BITS)) & ((1 << FAST_BITS)-1);
         r = fac[c];
         if (r) { // fast-AC path
            k += (r >> 4) & 15; // run
            s = r & 15; // combined length
            if (s > j->code_bits) return stbi__err("bad huffman code", "Combined length longer than code bits available");
            j->code_buffer <<= s;
            j->code_bits -= s;
            zig = stbi__jpeg_dezigzag[k++];
            data[zig] = (short) ((r >> 8) * (1 << shift));
         } else {
            int rs = stbi__jpeg_huff_decode(ctx, j, hac);
            if (rs < 0) return stbi__err("bad huffman code","Corrupt JPEG");
            s = rs & 15;
            r = rs >> 4;
            if (s == 0) {
               if (r < 15) {
                  j->eob_run = (1 << r);
                  if (r)
                     j->eob_run += stbi__jpeg_get_bits(ctx, j, r);
                  --j->eob_run;
                  break;
               }
               k += 16;
            } else {
               k += r;
               zig = stbi__jpeg_dezigzag[k++];
               data[zig] = (short) (stbi__extend_receive(ctx, j, s) * (1 << shift));
            }
         }
      } while (k <= j->spec_end);
   } else {
      // refinement scan for these AC coefficients

      short bit = (short) (1 << j->succ_low);

      if (j->eob_run) {
         --j->eob_run;
         for (k = j->spec_start; k <= j->spec_end; ++k) {
            short *p = &data[stbi__jpeg_dezigzag[k]];
            if (*p != 0)
               if (stbi__jpeg_get_bit(ctx, j))
                  if ((*p & bit)==0) {
                     if (*p > 0)
                        *p += bit;
                     else
                        *p -= bit;
                  }
         }
      } else {
         k = j->spec_start;
         do {
            int r,s;
            int rs = stbi__jpeg_huff_decode(ctx, j, hac); // @OPTIMIZE see if we can use the fast path here, advance-by-r is so slow, eh
            if (rs < 0) return stbi__err("bad huffman code","Corrupt JPEG");
            s = rs & 15;
            r = rs >> 4;
            if (s == 0) {
               if (r < 15) {
                  j->eob_run = (1 << r) - 1;
                  if (r)
                     j->eob_run += stbi__jpeg_get_bits(ctx, j, r);
                  r = 64; // force end of block
               } else {
                  // r=15 s=0 should write 16 0s, so we just do
                  // a run of 15 0s and then write s (which is 0),
                  // so we don't have to do anything special here
               }
            } else {
               if (s != 1) return stbi__err("bad huffman code", "Corrupt JPEG");
               // sign bit
               if (stbi__jpeg_get_bit(ctx, j))
                  s = bit;
               else
                  s = -bit;
            }

            // advance by r
            while (k <= j->spec_end) {
               short *p = &data[stbi__jpeg_dezigzag[k++]];
               if (*p != 0) {
                  if (stbi__jpeg_get_bit(ctx, j))
                     if ((*p & bit)==0) {
                        if (*p > 0)
                           *p += bit;
                        else
                           *p -= bit;
                     }
               } else {
                  if (r == 0) {
                     *p = (short) s;
                     break;
                  }
                  --r;
               }
            }
         } while (k <= j->spec_end);
      }
   }
   return 1;
}

// take a -128..127 value and stbi__clamp it and convert to 0..255
stbi_inline static stbi_uc stbi__clamp(int x)
{
   // trick to use a single test to catch both cases
   if ((unsigned int) x > 255) {
      if (x < 0) return 0;
      if (x > 255) return 255;
   }
   return (stbi_uc) x;
}

#define stbi__f2f(x)  ((int) (((x) * 4096 + 0.5f)))
#define stbi__fsh(x)  ((x) * 4096)

// derived from jidctint -- DCT_ISLOW
#define STBI__IDCT_1D(s0,s1,s2,s3,s4,s5,s6,s7) \
   int t0,t1,t2,t3,p1,p2,p3,p4,p5,x0,x1,x2,x3; \
   p2 = s2;                                    \
   p3 = s6;                                    \
   p1 = (p2+p3) * stbi__f2f(0.5411961f);       \
   t2 = p1 + p3*stbi__f2f(-1.847759065f);      \
   t3 = p1 + p2*stbi__f2f( 0.765366865f);      \
   p2 = s0;                                    \
   p3 = s4;                                    \
   t0 = stbi__fsh(p2+p3);                      \
   t1 = stbi__fsh(p2-p3);                      \
   x0 = t0+t3;                                 \
   x3 = t0-t3;                                 \
   x1 = t1+t2;                                 \
   x2 = t1-t2;                                 \
   t0 = s7;                                    \
   t1 = s5;                                    \
   t2 = s3;                                    \
   t3 = s1;                                    \
   p3 = t0+t2;                                 \
   p4 = t1+t3;                                 \
   p1 = t0+t3;                                 \
   p2 = t1+t2;                                 \
   p5 = (p3+p4)*stbi__f2f( 1.175875602f);      \
   t0 = t0*stbi__f2f( 0.298631336f);           \
   t1 = t1*stbi__f2f( 2.053119869f);           \
   t2 = t2*stbi__f2f( 3.072711026f);           \
   t3 = t3*stbi__f2f( 1.501321110f);           \
   p1 = p5 + p1*stbi__f2f(-0.899976223f);      \
   p2 = p5 + p2*stbi__f2f(-2.562915447f);      \
   p3 = p3*stbi__f2f(-1.961570560f);           \
   p4 = p4*stbi__f2f(-0.390180644f);           \
   t3 += p1+p4;                                \
   t2 += p2+p3;                                \
   t1 += p2+p4;                                \
   t0 += p1+p3;

static void stbi__idct_block(stbi_uc *__counted_by(7*out_stride + 8) out, int out_stride, short data[64])
   _Pre(0 <= out_stride && out_stride - 32 <= STBI_MAX_DIMENSIONS)
{
   int i,val[64],*v=val;
   stbi_uc *o;
   short *d = data;

   // columns
   for (i=0; i < 8; ++i,++d, ++v) {
      // if all zeroes, shortcut -- this avoids dequantizing 0s and IDCTing
      if (d[ 8]==0 && d[16]==0 && d[24]==0 && d[32]==0
           && d[40]==0 && d[48]==0 && d[56]==0) {
         //    no shortcut                 0     seconds
         //    (1|2|3|4|5|6|7)==0          0     seconds
         //    all separate               -0.047 seconds
         //    1 && 2|3 && 4|5 && 6|7:    -0.047 seconds
         int dcterm = d[0]*4;
         v[0] = v[8] = v[16] = v[24] = v[32] = v[40] = v[48] = v[56] = dcterm;
      } else {
         STBI__IDCT_1D(d[ 0],d[ 8],d[16],d[24],d[32],d[40],d[48],d[56])
         // constants scaled things up by 1<<12; let's bring them back
         // down, but keep 2 extra bits of precision
         x0 += 512; x1 += 512; x2 += 512; x3 += 512;
         v[ 0] = (x0+t3) >> 10;
         v[56] = (x0-t3) >> 10;
         v[ 8] = (x1+t2) >> 10;
         v[48] = (x1-t2) >> 10;
         v[16] = (x2+t1) >> 10;
         v[40] = (x2-t1) >> 10;
         v[24] = (x3+t0) >> 10;
         v[32] = (x3-t0) >> 10;
      }
   }

   for (i=0, v=val, o=out; i < 8; ++i,v+=8,o+=out_stride) {
      // no fast case since the first 1D IDCT spread components out
      STBI__IDCT_1D(v[0],v[1],v[2],v[3],v[4],v[5],v[6],v[7])
      // constants scaled things up by 1<<12, plus we had 1<<2 from first
      // loop, plus horizontal and vertical each scale by sqrt(8) so together
      // we've got an extra 1<<3, so 1<<17 total we need to remove.
      // so we want to round that, which means adding 0.5 * 1<<17,
      // aka 65536. Also, we'll end up with -128 to 127 that we want
      // to encode as 0..255 by adding 128, so we'll add that before the shift
      x0 += 65536 + (128<<17);
      x1 += 65536 + (128<<17);
      x2 += 65536 + (128<<17);
      x3 += 65536 + (128<<17);
      // tried computing the shifts into temps, or'ing the temps to see
      // if any were out of range, but that was slower
      o[0] = stbi__clamp((x0+t3) >> 17);
      o[7] = stbi__clamp((x0-t3) >> 17);
      o[1] = stbi__clamp((x1+t2) >> 17);
      o[6] = stbi__clamp((x1-t2) >> 17);
      o[2] = stbi__clamp((x2+t1) >> 17);
      o[5] = stbi__clamp((x2-t1) >> 17);
      o[3] = stbi__clamp((x3+t0) >> 17);
      o[4] = stbi__clamp((x3-t0) >> 17);
   }
}

#ifdef STBI__SSE2
// sse2 integer IDCT. not the fastest possible implementation but it
// produces bit-identical results to the generic C version so it's
// fully "transparent".
static void stbi__idct_simd(stbi_uc *out, int out_stride, short data[64])
{
   // This is constructed to match our regular (generic) integer IDCT exactly.
   __m128i row0, row1, row2, row3, row4, row5, row6, row7;
   __m128i tmp;

   // dot product constant: even elems=x, odd elems=y
   #define dct_const(x,y)  _mm_setr_epi16((x),(y),(x),(y),(x),(y),(x),(y))

   // out(0) = c0[even]*x + c0[odd]*y   (c0, x, y 16-bit, out 32-bit)
   // out(1) = c1[even]*x + c1[odd]*y
   #define dct_rot(out0,out1, x,y,c0,c1) \
      __m128i c0##lo = _mm_unpacklo_epi16((x),(y)); \
      __m128i c0##hi = _mm_unpackhi_epi16((x),(y)); \
      __m128i out0##_l = _mm_madd_epi16(c0##lo, c0); \
      __m128i out0##_h = _mm_madd_epi16(c0##hi, c0); \
      __m128i out1##_l = _mm_madd_epi16(c0##lo, c1); \
      __m128i out1##_h = _mm_madd_epi16(c0##hi, c1)

   // out = in << 12  (in 16-bit, out 32-bit)
   #define dct_widen(out, in) \
      __m128i out##_l = _mm_srai_epi32(_mm_unpacklo_epi16(_mm_setzero_si128(), (in)), 4); \
      __m128i out##_h = _mm_srai_epi32(_mm_unpackhi_epi16(_mm_setzero_si128(), (in)), 4)

   // wide add
   #define dct_wadd(out, a, b) \
      __m128i out##_l = _mm_add_epi32(a##_l, b##_l); \
      __m128i out##_h = _mm_add_epi32(a##_h, b##_h)

   // wide sub
   #define dct_wsub(out, a, b) \
      __m128i out##_l = _mm_sub_epi32(a##_l, b##_l); \
      __m128i out##_h = _mm_sub_epi32(a##_h, b##_h)

   // butterfly a/b, add bias, then shift by "s" and pack
   #define dct_bfly32o(out0, out1, a,b,bias,s) \
      { \
         __m128i abiased_l = _mm_add_epi32(a##_l, bias); \
         __m128i abiased_h = _mm_add_epi32(a##_h, bias); \
         dct_wadd(sum, abiased, b); \
         dct_wsub(dif, abiased, b); \
         out0 = _mm_packs_epi32(_mm_srai_epi32(sum_l, s), _mm_srai_epi32(sum_h, s)); \
         out1 = _mm_packs_epi32(_mm_srai_epi32(dif_l, s), _mm_srai_epi32(dif_h, s)); \
      }

   // 8-bit interleave step (for transposes)
   #define dct_interleave8(a, b) \
      tmp = a; \
      a = _mm_unpacklo_epi8(a, b); \
      b = _mm_unpackhi_epi8(tmp, b)

   // 16-bit interleave step (for transposes)
   #define dct_interleave16(a, b) \
      tmp = a; \
      a = _mm_unpacklo_epi16(a, b); \
      b = _mm_unpackhi_epi16(tmp, b)

   #define dct_pass(bias,shift) \
      { \
         /* even part */ \
         dct_rot(t2e,t3e, row2,row6, rot0_0,rot0_1); \
         __m128i sum04 = _mm_add_epi16(row0, row4); \
         __m128i dif04 = _mm_sub_epi16(row0, row4); \
         dct_widen(t0e, sum04); \
         dct_widen(t1e, dif04); \
         dct_wadd(x0, t0e, t3e); \
         dct_wsub(x3, t0e, t3e); \
         dct_wadd(x1, t1e, t2e); \
         dct_wsub(x2, t1e, t2e); \
         /* odd part */ \
         dct_rot(y0o,y2o, row7,row3, rot2_0,rot2_1); \
         dct_rot(y1o,y3o, row5,row1, rot3_0,rot3_1); \
         __m128i sum17 = _mm_add_epi16(row1, row7); \
         __m128i sum35 = _mm_add_epi16(row3, row5); \
         dct_rot(y4o,y5o, sum17,sum35, rot1_0,rot1_1); \
         dct_wadd(x4, y0o, y4o); \
         dct_wadd(x5, y1o, y5o); \
         dct_wadd(x6, y2o, y5o); \
         dct_wadd(x7, y3o, y4o); \
         dct_bfly32o(row0,row7, x0,x7,bias,shift); \
         dct_bfly32o(row1,row6, x1,x6,bias,shift); \
         dct_bfly32o(row2,row5, x2,x5,bias,shift); \
         dct_bfly32o(row3,row4, x3,x4,bias,shift); \
      }

   __m128i rot0_0 = dct_const(stbi__f2f(0.5411961f), stbi__f2f(0.5411961f) + stbi__f2f(-1.847759065f));
   __m128i rot0_1 = dct_const(stbi__f2f(0.5411961f) + stbi__f2f( 0.765366865f), stbi__f2f(0.5411961f));
   __m128i rot1_0 = dct_const(stbi__f2f(1.175875602f) + stbi__f2f(-0.899976223f), stbi__f2f(1.175875602f));
   __m128i rot1_1 = dct_const(stbi__f2f(1.175875602f), stbi__f2f(1.175875602f) + stbi__f2f(-2.562915447f));
   __m128i rot2_0 = dct_const(stbi__f2f(-1.961570560f) + stbi__f2f( 0.298631336f), stbi__f2f(-1.961570560f));
   __m128i rot2_1 = dct_const(stbi__f2f(-1.961570560f), stbi__f2f(-1.961570560f) + stbi__f2f( 3.072711026f));
   __m128i rot3_0 = dct_const(stbi__f2f(-0.390180644f) + stbi__f2f( 2.053119869f), stbi__f2f(-0.390180644f));
   __m128i rot3_1 = dct_const(stbi__f2f(-0.390180644f), stbi__f2f(-0.390180644f) + stbi__f2f( 1.501321110f));

   // rounding biases in column/row passes, see stbi__idct_block for explanation.
   __m128i bias_0 = _mm_set1_epi32(512);
   __m128i bias_1 = _mm_set1_epi32(65536 + (128<<17));

   // load
   row0 = _mm_load_si128((const __m128i *) (data + 0*8));
   row1 = _mm_load_si128((const __m128i *) (data + 1*8));
   row2 = _mm_load_si128((const __m128i *) (data + 2*8));
   row3 = _mm_load_si128((const __m128i *) (data + 3*8));
   row4 = _mm_load_si128((const __m128i *) (data + 4*8));
   row5 = _mm_load_si128((const __m128i *) (data + 5*8));
   row6 = _mm_load_si128((const __m128i *) (data + 6*8));
   row7 = _mm_load_si128((const __m128i *) (data + 7*8));

   // column pass
   dct_pass(bias_0, 10);

   {
      // 16bit 8x8 transpose pass 1
      dct_interleave16(row0, row4);
      dct_interleave16(row1, row5);
      dct_interleave16(row2, row6);
      dct_interleave16(row3, row7);

      // transpose pass 2
      dct_interleave16(row0, row2);
      dct_interleave16(row1, row3);
      dct_interleave16(row4, row6);
      dct_interleave16(row5, row7);

      // transpose pass 3
      dct_interleave16(row0, row1);
      dct_interleave16(row2, row3);
      dct_interleave16(row4, row5);
      dct_interleave16(row6, row7);
   }

   // row pass
   dct_pass(bias_1, 17);

   {
      // pack
      __m128i p0 = _mm_packus_epi16(row0, row1); // a0a1a2a3...a7b0b1b2b3...b7
      __m128i p1 = _mm_packus_epi16(row2, row3);
      __m128i p2 = _mm_packus_epi16(row4, row5);
      __m128i p3 = _mm_packus_epi16(row6, row7);

      // 8bit 8x8 transpose pass 1
      dct_interleave8(p0, p2); // a0e0a1e1...
      dct_interleave8(p1, p3); // c0g0c1g1...

      // transpose pass 2
      dct_interleave8(p0, p1); // a0c0e0g0...
      dct_interleave8(p2, p3); // b0d0f0h0...

      // transpose pass 3
      dct_interleave8(p0, p2); // a0b0c0d0...
      dct_interleave8(p1, p3); // a4b4c4d4...

      // store
      _mm_storel_epi64((__m128i *) out, p0); out += out_stride;
      _mm_storel_epi64((__m128i *) out, _mm_shuffle_epi32(p0, 0x4e)); out += out_stride;
      _mm_storel_epi64((__m128i *) out, p2); out += out_stride;
      _mm_storel_epi64((__m128i *) out, _mm_shuffle_epi32(p2, 0x4e)); out += out_stride;
      _mm_storel_epi64((__m128i *) out, p1); out += out_stride;
      _mm_storel_epi64((__m128i *) out, _mm_shuffle_epi32(p1, 0x4e)); out += out_stride;
      _mm_storel_epi64((__m128i *) out, p3); out += out_stride;
      _mm_storel_epi64((__m128i *) out, _mm_shuffle_epi32(p3, 0x4e));
   }

#undef dct_const
#undef dct_rot
#undef dct_widen
#undef dct_wadd
#undef dct_wsub
#undef dct_bfly32o
#undef dct_interleave8
#undef dct_interleave16
#undef dct_pass
}

#endif // STBI__SSE2

#ifdef STBI_NEON

// NEON integer IDCT. should produce bit-identical
// results to the generic C version.
static void stbi__idct_simd(stbi_uc *out, int out_stride, short data[64])
{
   int16x8_t row0, row1, row2, row3, row4, row5, row6, row7;

   int16x4_t rot0_0 = vdup_n_s16(stbi__f2f(0.5411961f));
   int16x4_t rot0_1 = vdup_n_s16(stbi__f2f(-1.847759065f));
   int16x4_t rot0_2 = vdup_n_s16(stbi__f2f( 0.765366865f));
   int16x4_t rot1_0 = vdup_n_s16(stbi__f2f( 1.175875602f));
   int16x4_t rot1_1 = vdup_n_s16(stbi__f2f(-0.899976223f));
   int16x4_t rot1_2 = vdup_n_s16(stbi__f2f(-2.562915447f));
   int16x4_t rot2_0 = vdup_n_s16(stbi__f2f(-1.961570560f));
   int16x4_t rot2_1 = vdup_n_s16(stbi__f2f(-0.390180644f));
   int16x4_t rot3_0 = vdup_n_s16(stbi__f2f( 0.298631336f));
   int16x4_t rot3_1 = vdup_n_s16(stbi__f2f( 2.053119869f));
   int16x4_t rot3_2 = vdup_n_s16(stbi__f2f( 3.072711026f));
   int16x4_t rot3_3 = vdup_n_s16(stbi__f2f( 1.501321110f));

#define dct_long_mul(out, inq, coeff) \
   int32x4_t out##_l = vmull_s16(vget_low_s16(inq), coeff); \
   int32x4_t out##_h = vmull_s16(vget_high_s16(inq), coeff)

#define dct_long_mac(out, acc, inq, coeff) \
   int32x4_t out##_l = vmlal_s16(acc##_l, vget_low_s16(inq), coeff); \
   int32x4_t out##_h = vmlal_s16(acc##_h, vget_high_s16(inq), coeff)

#define dct_widen(out, inq) \
   int32x4_t out##_l = vshll_n_s16(vget_low_s16(inq), 12); \
   int32x4_t out##_h = vshll_n_s16(vget_high_s16(inq), 12)

// wide add
#define dct_wadd(out, a, b) \
   int32x4_t out##_l = vaddq_s32(a##_l, b##_l); \
   int32x4_t out##_h = vaddq_s32(a##_h, b##_h)

// wide sub
#define dct_wsub(out, a, b) \
   int32x4_t out##_l = vsubq_s32(a##_l, b##_l); \
   int32x4_t out##_h = vsubq_s32(a##_h, b##_h)

// butterfly a/b, then shift using "shiftop" by "s" and pack
#define dct_bfly32o(out0,out1, a,b,shiftop,s) \
   { \
      dct_wadd(sum, a, b); \
      dct_wsub(dif, a, b); \
      out0 = vcombine_s16(shiftop(sum_l, s), shiftop(sum_h, s)); \
      out1 = vcombine_s16(shiftop(dif_l, s), shiftop(dif_h, s)); \
   }

#define dct_pass(shiftop, shift) \
   { \
      /* even part */ \
      int16x8_t sum26 = vaddq_s16(row2, row6); \
      dct_long_mul(p1e, sum26, rot0_0); \
      dct_long_mac(t2e, p1e, row6, rot0_1); \
      dct_long_mac(t3e, p1e, row2, rot0_2); \
      int16x8_t sum04 = vaddq_s16(row0, row4); \
      int16x8_t dif04 = vsubq_s16(row0, row4); \
      dct_widen(t0e, sum04); \
      dct_widen(t1e, dif04); \
      dct_wadd(x0, t0e, t3e); \
      dct_wsub(x3, t0e, t3e); \
      dct_wadd(x1, t1e, t2e); \
      dct_wsub(x2, t1e, t2e); \
      /* odd part */ \
      int16x8_t sum15 = vaddq_s16(row1, row5); \
      int16x8_t sum17 = vaddq_s16(row1, row7); \
      int16x8_t sum35 = vaddq_s16(row3, row5); \
      int16x8_t sum37 = vaddq_s16(row3, row7); \
      int16x8_t sumodd = vaddq_s16(sum17, sum35); \
      dct_long_mul(p5o, sumodd, rot1_0); \
      dct_long_mac(p1o, p5o, sum17, rot1_1); \
      dct_long_mac(p2o, p5o, sum35, rot1_2); \
      dct_long_mul(p3o, sum37, rot2_0); \
      dct_long_mul(p4o, sum15, rot2_1); \
      dct_wadd(sump13o, p1o, p3o); \
      dct_wadd(sump24o, p2o, p4o); \
      dct_wadd(sump23o, p2o, p3o); \
      dct_wadd(sump14o, p1o, p4o); \
      dct_long_mac(x4, sump13o, row7, rot3_0); \
      dct_long_mac(x5, sump24o, row5, rot3_1); \
      dct_long_mac(x6, sump23o, row3, rot3_2); \
      dct_long_mac(x7, sump14o, row1, rot3_3); \
      dct_bfly32o(row0,row7, x0,x7,shiftop,shift); \
      dct_bfly32o(row1,row6, x1,x6,shiftop,shift); \
      dct_bfly32o(row2,row5, x2,x5,shiftop,shift); \
      dct_bfly32o(row3,row4, x3,x4,shiftop,shift); \
   }

   // load
   row0 = vld1q_s16(data + 0*8);
   row1 = vld1q_s16(data + 1*8);
   row2 = vld1q_s16(data + 2*8);
   row3 = vld1q_s16(data + 3*8);
   row4 = vld1q_s16(data + 4*8);
   row5 = vld1q_s16(data + 5*8);
   row6 = vld1q_s16(data + 6*8);
   row7 = vld1q_s16(data + 7*8);

   // add DC bias
   row0 = vaddq_s16(row0, vsetq_lane_s16(1024, vdupq_n_s16(0), 0));

   // column pass
   dct_pass(vrshrn_n_s32, 10);

   // 16bit 8x8 transpose
   {
// these three map to a single VTRN.16, VTRN.32, and VSWP, respectively.
// whether compilers actually get this is another story, sadly.
#define dct_trn16(x, y) { int16x8x2_t t = vtrnq_s16(x, y); x = t.val[0]; y = t.val[1]; }
#define dct_trn32(x, y) { int32x4x2_t t = vtrnq_s32(vreinterpretq_s32_s16(x), vreinterpretq_s32_s16(y)); x = vreinterpretq_s16_s32(t.val[0]); y = vreinterpretq_s16_s32(t.val[1]); }
#define dct_trn64(x, y) { int16x8_t x0 = x; int16x8_t y0 = y; x = vcombine_s16(vget_low_s16(x0), vget_low_s16(y0)); y = vcombine_s16(vget_high_s16(x0), vget_high_s16(y0)); }

      // pass 1
      dct_trn16(row0, row1); // a0b0a2b2a4b4a6b6
      dct_trn16(row2, row3);
      dct_trn16(row4, row5);
      dct_trn16(row6, row7);

      // pass 2
      dct_trn32(row0, row2); // a0b0c0d0a4b4c4d4
      dct_trn32(row1, row3);
      dct_trn32(row4, row6);
      dct_trn32(row5, row7);

      // pass 3
      dct_trn64(row0, row4); // a0b0c0d0e0f0g0h0
      dct_trn64(row1, row5);
      dct_trn64(row2, row6);
      dct_trn64(row3, row7);

#undef dct_trn16
#undef dct_trn32
#undef dct_trn64
   }

   // row pass
   // vrshrn_n_s32 only supports shifts up to 16, we need
   // 17. so do a non-rounding shift of 16 first then follow
   // up with a rounding shift by 1.
   dct_pass(vshrn_n_s32, 16);

   {
      // pack and round
      uint8x8_t p0 = vqrshrun_n_s16(row0, 1);
      uint8x8_t p1 = vqrshrun_n_s16(row1, 1);
      uint8x8_t p2 = vqrshrun_n_s16(row2, 1);
      uint8x8_t p3 = vqrshrun_n_s16(row3, 1);
      uint8x8_t p4 = vqrshrun_n_s16(row4, 1);
      uint8x8_t p5 = vqrshrun_n_s16(row5, 1);
      uint8x8_t p6 = vqrshrun_n_s16(row6, 1);
      uint8x8_t p7 = vqrshrun_n_s16(row7, 1);

      // again, these can translate into one instruction, but often don't.
#define dct_trn8_8(x, y) { uint8x8x2_t t = vtrn_u8(x, y); x = t.val[0]; y = t.val[1]; }
#define dct_trn8_16(x, y) { uint16x4x2_t t = vtrn_u16(vreinterpret_u16_u8(x), vreinterpret_u16_u8(y)); x = vreinterpret_u8_u16(t.val[0]); y = vreinterpret_u8_u16(t.val[1]); }
#define dct_trn8_32(x, y) { uint32x2x2_t t = vtrn_u32(vreinterpret_u32_u8(x), vreinterpret_u32_u8(y)); x = vreinterpret_u8_u32(t.val[0]); y = vreinterpret_u8_u32(t.val[1]); }

      // sadly can't use interleaved stores here since we only write
      // 8 bytes to each scan line!

      // 8x8 8-bit transpose pass 1
      dct_trn8_8(p0, p1);
      dct_trn8_8(p2, p3);
      dct_trn8_8(p4, p5);
      dct_trn8_8(p6, p7);

      // pass 2
      dct_trn8_16(p0, p2);
      dct_trn8_16(p1, p3);
      dct_trn8_16(p4, p6);
      dct_trn8_16(p5, p7);

      // pass 3
      dct_trn8_32(p0, p4);
      dct_trn8_32(p1, p5);
      dct_trn8_32(p2, p6);
      dct_trn8_32(p3, p7);

      // store
      vst1_u8(out, p0); out += out_stride;
      vst1_u8(out, p1); out += out_stride;
      vst1_u8(out, p2); out += out_stride;
      vst1_u8(out, p3); out += out_stride;
      vst1_u8(out, p4); out += out_stride;
      vst1_u8(out, p5); out += out_stride;
      vst1_u8(out, p6); out += out_stride;
      vst1_u8(out, p7);

#undef dct_trn8_8
#undef dct_trn8_16
#undef dct_trn8_32
   }

#undef dct_long_mul
#undef dct_long_mac
#undef dct_widen
#undef dct_wadd
#undef dct_wsub
#undef dct_bfly32o
#undef dct_pass
}

#endif // STBI_NEON

#define STBI__MARKER_none  0xff
// if there's a pending marker from the entropy stream, return that
// otherwise, fetch from the stream and get a marker. if there's no
// marker, return 0xff, which is never a valid marker value
static stbi_uc stbi__get_marker(stbi__context *s, stbi__jpeg_scan *j)
{
   stbi_uc x;
   if (j->marker != STBI__MARKER_none) { x = j->marker; j->marker = STBI__MARKER_none; return x; }
   x = stbi__get8(s);
   if (x != 0xff) return STBI__MARKER_none;
   while (x == 0xff)
      x = stbi__get8(s); // consume repeated 0xff fill bytes
   return x;
}

// in each scan, we'll have scan_n components, and the order
// of the components is specified by order[]
#define STBI__RESTART(x)     ((x) >= 0xd0 && (x) <= 0xd7)

// after a restart interval, stbi__jpeg_reset the entropy decoder and
// the dc prediction
static void stbi__jpeg_reset(stbi__jpeg *j)
{
   j->sc.code_bits = 0;
   j->sc.code_buffer = 0;
   j->sc.nomore = 0;
   j->sc.dc_pred[0] = j->sc.dc_pred[1] = j->sc.dc_pred[2] = j->sc.dc_pred[3] = 0;
   j->sc.marker = STBI__MARKER_none;
   j->todo = j->restart_interval ? j->restart_interval : 0x7fffffff;
   j->sc.eob_run = 0;
   // no more than 1<<31 MCUs if no restart_interal? that's plenty safe,
   // since we don't even allow 1<<30 pixels
}

static int stbi__parse_entropy_coded_data(stbi__context *s, stbi__jpeg *z)
{
   // Safe C port: each block's place in its plane (or in its coefficients)
   // is taken from the plane where it is used, so the write is checked
   // against the plane's size; the planes are always there at this point
   // (stbi__process_frame_header made them), the null tests say so.
   stbi__jpeg_reset(z);
   if (!z->progressive) {
      if (z->scan_n == 1) {
         int i,j;
         short data[64];
         int n = z->order[0];
         // non-interleaved data, we just need to process one block at a time,
         // in trivial scanline order
         // number of blocks to do just depends on how many actual "pixels" this
         // component has, independent of interleaved MCU blocking and such
         int w = (z->img_comp[n].x+7) >> 3;
         int h = (z->img_comp[n].y+7) >> 3;
         for (j=0; j < h; ++j) {
            for (i=0; i < w; ++i) {
               const struct stbi__jpeg_comp *comp = &z->img_comp[n];
               int ha = comp->ha;
               stbi_uc *_Nullable plane;
               if (!stbi__jpeg_decode_block(s, &z->sc, data, &z->huff_dc[comp->hd], &z->huff_ac[ha], z->fast_ac[ha], n, z->dequant[comp->tq])) return 0;
               plane = z->img_comp[n].data;
               if (!plane) return stbi__err("no plane", "Corrupt JPEG");
               z->idct_block_kernel(plane+z->img_comp[n].w2*j*8+i*8, z->img_comp[n].w2, data);
               // every data block is an MCU, so countdown the restart interval
               if (--z->todo <= 0) {
                  if (z->sc.code_bits < 24) stbi__grow_buffer_unsafe(s, &z->sc);
                  // if it's NOT a restart, then just bail, so we get corrupt data
                  // rather than no data
                  if (!STBI__RESTART(z->sc.marker)) return 1;
                  stbi__jpeg_reset(z);
               }
            }
         }
         return 1;
      } else { // interleaved
         int i,j,k,x,y;
         short data[64];
         for (j=0; j < z->img_mcu_y; ++j) {
            for (i=0; i < z->img_mcu_x; ++i) {
               // scan an interleaved mcu... process scan_n components in order
               for (k=0; k < z->scan_n; ++k) {
                  int n = z->order[k];
                  // scan out an mcu's worth of this component; that's just determined
                  // by the basic H and V specified for the component
                  for (y=0; y < z->img_comp[n].v; ++y) {
                     for (x=0; x < z->img_comp[n].h; ++x) {
                        int x2 = (i*z->img_comp[n].h + x)*8;
                        int y2 = (j*z->img_comp[n].v + y)*8;
                        const struct stbi__jpeg_comp *comp = &z->img_comp[n];
                        int ha = comp->ha;
                        stbi_uc *_Nullable plane;
                        if (!stbi__jpeg_decode_block(s, &z->sc, data, &z->huff_dc[comp->hd], &z->huff_ac[ha], z->fast_ac[ha], n, z->dequant[comp->tq])) return 0;
                        plane = z->img_comp[n].data;
                        if (!plane) return stbi__err("no plane", "Corrupt JPEG");
                        z->idct_block_kernel(plane+z->img_comp[n].w2*y2+x2, z->img_comp[n].w2, data);
                     }
                  }
               }
               // after all interleaved components, that's an interleaved MCU,
               // so now count down the restart interval
               if (--z->todo <= 0) {
                  if (z->sc.code_bits < 24) stbi__grow_buffer_unsafe(s, &z->sc);
                  if (!STBI__RESTART(z->sc.marker)) return 1;
                  stbi__jpeg_reset(z);
               }
            }
         }
         return 1;
      }
   } else {
      if (z->scan_n == 1) {
         int i,j;
         int n = z->order[0];
         // non-interleaved data, we just need to process one block at a time,
         // in trivial scanline order
         // number of blocks to do just depends on how many actual "pixels" this
         // component has, independent of interleaved MCU blocking and such
         int w = (z->img_comp[n].x+7) >> 3;
         int h = (z->img_comp[n].y+7) >> 3;
         for (j=0; j < h; ++j) {
            for (i=0; i < w; ++i) {
               short *_Nullable coeff = z->img_comp[n].coeff;
               short *__indexable data;
               if (!coeff) return stbi__err("no coefficients", "Corrupt JPEG");
               data = coeff + 64 * (i + j * z->img_comp[n].coeff_w);
               // if we're out of data, just skip decoding this MCU
               // progressive coeffs got initialized at setup so this is fine
               if (!z->sc.nomore) {
                  if (z->sc.spec_start == 0) {
                     const struct stbi__jpeg_comp *comp = &z->img_comp[n];
                     if (!stbi__jpeg_decode_block_prog_dc(s, &z->sc, data, &z->huff_dc[comp->hd], n))
                        return 0;
                  } else {
                     const struct stbi__jpeg_comp *comp = &z->img_comp[n];
                     int ha = comp->ha;
                     if (!stbi__jpeg_decode_block_prog_ac(s, &z->sc, data, &z->huff_ac[ha], z->fast_ac[ha]))
                        return 0;
                  }
               }
               // every data block is an MCU, so countdown the restart interval
               if (--z->todo <= 0) {
                  if (z->sc.code_bits < 24) stbi__grow_buffer_unsafe(s, &z->sc);
                  if (!STBI__RESTART(z->sc.marker)) return 1;
                  stbi__jpeg_reset(z);
               }
            }
         }
         return 1;
      } else { // interleaved
         int i,j,k,x,y;
         for (j=0; j < z->img_mcu_y; ++j) {
            for (i=0; i < z->img_mcu_x; ++i) {
               // scan an interleaved mcu... process scan_n components in order
               for (k=0; k < z->scan_n; ++k) {
                  int n = z->order[k];
                  // scan out an mcu's worth of this component; that's just determined
                  // by the basic H and V specified for the component
                  for (y=0; y < z->img_comp[n].v; ++y) {
                     for (x=0; x < z->img_comp[n].h; ++x) {
                        int x2 = (i*z->img_comp[n].h + x);
                        int y2 = (j*z->img_comp[n].v + y);
                        short *_Nullable coeff = z->img_comp[n].coeff;
                        short *__indexable data;
                        if (!coeff) return stbi__err("no coefficients", "Corrupt JPEG");
                        data = coeff + 64 * (x2 + y2 * z->img_comp[n].coeff_w);
                        const struct stbi__jpeg_comp *comp = &z->img_comp[n];
                        if (!stbi__jpeg_decode_block_prog_dc(s, &z->sc, data, &z->huff_dc[comp->hd], n))
                           return 0;
                     }
                  }
               }
               // after all interleaved components, that's an interleaved MCU,
               // so now count down the restart interval
               if (--z->todo <= 0) {
                  if (z->sc.code_bits < 24) stbi__grow_buffer_unsafe(s, &z->sc);
                  if (!STBI__RESTART(z->sc.marker)) return 1;
                  stbi__jpeg_reset(z);
               }
            }
         }
         return 1;
      }
   }
}

static void stbi__jpeg_dequantize(short *__counted_by(64) data, const stbi__uint16 *__counted_by(64) dequant)
{
   int i;
   for (i=0; i < 64; ++i)
      data[i] *= dequant[i];
}

static void stbi__jpeg_finish(stbi__context *s, stbi__jpeg *z)
{
   if (z->progressive) {
      // dequantize and idct the data
      int i,j,n;
      for (n=0; n < s->img_n; ++n) {
         int w = (z->img_comp[n].x+7) >> 3;
         int h = (z->img_comp[n].y+7) >> 3;
         short *_Nullable coeff = z->img_comp[n].coeff;
         stbi_uc *_Nullable plane = z->img_comp[n].data;
         if (!coeff || !plane) continue; // (Safe C port: never, see stbi__parse_entropy_coded_data)
         for (j=0; j < h; ++j) {
            for (i=0; i < w; ++i) {
               short *__indexable data = coeff + 64 * (i + j * z->img_comp[n].coeff_w);
               const struct stbi__jpeg_comp *comp = &z->img_comp[n];
               stbi__jpeg_dequantize(data, z->dequant[comp->tq]);
               z->idct_block_kernel(plane+z->img_comp[n].w2*j*8+i*8, z->img_comp[n].w2, data);
            }
         }
      }
   }
}

static int stbi__process_marker(stbi__context *s, stbi__jpeg *z, int m)
{
   int L;
   switch (m) {
      case STBI__MARKER_none: // no marker found
         return stbi__err("expected marker","Corrupt JPEG");

      case 0xDD: // DRI - specify restart interval
         if (stbi__get16be(s) != 4) return stbi__err("bad DRI len","Corrupt JPEG");
         z->restart_interval = stbi__get16be(s);
         return 1;

      case 0xDB: // DQT - define quantization table
         L = stbi__get16be(s)-2;
         while (L > 0) {
            int q = stbi__get8(s);
            int p = q >> 4, sixteen = (p != 0);
            int t = q & 15,i;
            if (p != 0 && p != 1) return stbi__err("bad DQT type","Corrupt JPEG");
            if (t > 3) return stbi__err("bad DQT table","Corrupt JPEG");

            for (i=0; i < 64; ++i)
               z->dequant[t][stbi__jpeg_dezigzag[i]] = (stbi__uint16)(sixteen ? stbi__get16be(s) : stbi__get8(s));
            L -= (sixteen ? 129 : 65);
         }
         return L==0;

      case 0xC4: // DHT - define huffman table
         L = stbi__get16be(s)-2;
         while (L > 0) {
            stbi_uc *__indexable v;
            int sizes[16],i,n=0;
            int q = stbi__get8(s);
            int tc = q >> 4;
            int th = q & 15;
            if (tc > 1 || th > 3) return stbi__err("bad DHT header","Corrupt JPEG");
            for (i=0; i < 16; ++i) {
               sizes[i] = stbi__get8(s);
               n += sizes[i];
            }
            if(n > 256) return stbi__err("bad DHT header","Corrupt JPEG"); // Loop over i < n would write past end of values!
            L -= 17;
            if (tc == 0) {
               if (!stbi__build_huffman(z->huff_dc+th, sizes)) return 0;
               v = z->huff_dc[th].values;
            } else {
               if (!stbi__build_huffman(z->huff_ac+th, sizes)) return 0;
               v = z->huff_ac[th].values;
            }
            for (i=0; i < n; ++i)
               v[i] = stbi__get8(s);
            if (tc != 0)
               stbi__build_fast_ac(z->fast_ac[th], z->huff_ac + th);
            L -= n;
         }
         return L==0;
   }

   // check for comment block or APP blocks
   if ((m >= 0xE0 && m <= 0xEF) || m == 0xFE) {
      L = stbi__get16be(s);
      if (L < 2) {
         if (m == 0xFE)
            return stbi__err("bad COM len","Corrupt JPEG");
         else
            return stbi__err("bad APP len","Corrupt JPEG");
      }
      L -= 2;

      if (m == 0xE0 && L >= 5) { // JFIF APP0 segment
         static const unsigned char tag[5] = {'J','F','I','F','\0'};
         int ok = 1;
         int i;
         for (i=0; i < 5; ++i)
            if (stbi__get8(s) != tag[i])
               ok = 0;
         L -= 5;
         if (ok)
            z->jfif = 1;
      } else if (m == 0xEE && L >= 12) { // Adobe APP14 segment
         static const unsigned char tag[6] = {'A','d','o','b','e','\0'};
         int ok = 1;
         int i;
         for (i=0; i < 6; ++i)
            if (stbi__get8(s) != tag[i])
               ok = 0;
         L -= 6;
         if (ok) {
            stbi__get8(s); // version
            stbi__get16be(s); // flags0
            stbi__get16be(s); // flags1
            z->app14_color_transform = stbi__get8(s); // color transform
            L -= 6;
         }
      }

      stbi__skip(s, L);
      return 1;
   }

   return stbi__err("unknown marker","Corrupt JPEG");
}

// after we see SOS
static int stbi__process_scan_header(stbi__context *s, stbi__jpeg *z)
{
   int i;
   int Ls = stbi__get16be(s);
   int scan_n = stbi__get8(s), img_n = s->img_n;
   if (scan_n < 1 || scan_n > 4 || scan_n > img_n) return stbi__err("bad SOS component count","Corrupt JPEG");
   z->scan_n = scan_n;
   if (Ls != 6+2*z->scan_n) return stbi__err("bad SOS len","Corrupt JPEG");
   for (i=0; i < z->scan_n; ++i) {
      int id = stbi__get8(s), which;
      int q = stbi__get8(s);
      for (which = 0; which < img_n; ++which)
         if (z->img_comp[which].id == id)
            break;
      if (which >= img_n) return 0; // no match
      int hd = q >> 4, ha = q & 15;
      if (hd < 0 || hd > 3) return stbi__err("bad DC huff","Corrupt JPEG");
      z->img_comp[which].hd = hd;
      if (ha > 3) return stbi__err("bad AC huff","Corrupt JPEG");
      z->img_comp[which].ha = ha;
      z->order[i] = which;
   }

   {
      int aa;
      int spec_start = stbi__get8(s); // (Safe C port: stored once checked)
      int spec_end   = stbi__get8(s); // should be 63, but might be 0
      aa = stbi__get8(s);
      z->sc.succ_high = (aa >> 4);
      z->sc.succ_low  = (aa & 15);
      if (z->progressive) {
         if (spec_start > 63 || spec_end > 63  || spec_start > spec_end || z->sc.succ_high > 13 || z->sc.succ_low > 13)
            return stbi__err("bad SOS", "Corrupt JPEG");
      } else {
         if (spec_start != 0) return stbi__err("bad SOS","Corrupt JPEG");
         if (z->sc.succ_high != 0 || z->sc.succ_low != 0) return stbi__err("bad SOS","Corrupt JPEG");
         spec_end = 63;
      }
      z->sc.spec_start = spec_start;
      z->sc.spec_end   = spec_end;
   }

   return 1;
}

// Safe C port: frees all four components, so that every plane is known to be
// empty afterwards (those past the image's components are null)
static int stbi__free_jpeg_components(stbi__jpeg *_Empties z, int why)
{
   int i;
   for (i=0; i < 4; ++i) {
      struct stbi__jpeg_comp *c = &z->img_comp[i];
      STBI_FREE(_Take(c->data));
      STBI_FREE(_Take(c->coeff));
      STBI_FREE(_Take(c->linebuf));
   }
   return why;
}

static int stbi__process_frame_header(stbi__context *s, stbi__jpeg *z, int scan)
{
   int Lf,p,i,q, h_max=1,v_max=1,c;
   stbi__uint32 x,y; // (Safe C port: tested before the context holds them)
   Lf = stbi__get16be(s);         if (Lf < 11) return stbi__err("bad SOF len","Corrupt JPEG"); // JPEG
   p  = stbi__get8(s);            if (p != 8) return stbi__err("only 8-bit","JPEG format not supported: 8-bit only"); // JPEG baseline
   y = stbi__get16be(s);   if (y == 0) return stbi__err("no header height", "JPEG format not supported: delayed height"); // Legal, but we don't handle it--but neither does IJG
   x = stbi__get16be(s);   if (x == 0) return stbi__err("0 width","Corrupt JPEG"); // JPEG requires
   if (y > STBI_MAX_DIMENSIONS) return stbi__err("too large","Very large image (corrupt?)");
   if (x > STBI_MAX_DIMENSIONS) return stbi__err("too large","Very large image (corrupt?)");
   s->img_x = x;
   s->img_y = y;
   c = stbi__get8(s);
   if (c != 3 && c != 1 && c != 4) return stbi__err("bad component count","Corrupt JPEG");
   s->img_n = c;
   // (Safe C port: the planes are null here: stbi__jpeg starts zeroed, and they are made below)

   if (Lf != 8+3*s->img_n) return stbi__err("bad SOF len","Corrupt JPEG");

   z->rgb = 0;
   for (i=0; i < c; ++i) {
      static const unsigned char rgb[3] = { 'R', 'G', 'B' };
      z->img_comp[i].id = stbi__get8(s);
      if (c == 3 && z->img_comp[i].id == rgb[i])
         ++z->rgb;
      q = stbi__get8(s);
      z->img_comp[i].h = (q >> 4);  if (!z->img_comp[i].h || z->img_comp[i].h > 4) return stbi__err("bad H","Corrupt JPEG");
      z->img_comp[i].v = q & 15;    if (!z->img_comp[i].v || z->img_comp[i].v > 4) return stbi__err("bad V","Corrupt JPEG");
      q = stbi__get8(s);  if (q > 3) return stbi__err("bad TQ","Corrupt JPEG");
      z->img_comp[i].tq = q;
   }

   if (scan != STBI__SCAN_load) return 1;

   if (!stbi__mad3sizes_valid(s->img_x, s->img_y, s->img_n, 0)) return stbi__err("too large", "Image too large to decode");

   for (i=0; i < s->img_n; ++i) {
      if (z->img_comp[i].h > h_max) h_max = z->img_comp[i].h;
      if (z->img_comp[i].v > v_max) v_max = z->img_comp[i].v;
   }

   // check that plane subsampling factors are integer ratios; our resamplers can't deal with fractional ratios
   // and I've never seen a non-corrupted JPEG file actually use them
   for (i=0; i < s->img_n; ++i) {
      if (h_max % z->img_comp[i].h != 0) return stbi__err("bad H","Corrupt JPEG");
      if (v_max % z->img_comp[i].v != 0) return stbi__err("bad V","Corrupt JPEG");
   }

   // compute interleaved mcu info
   z->img_h_max = h_max;
   z->img_v_max = v_max;
   z->img_mcu_w = h_max * 8;
   z->img_mcu_h = v_max * 8;
   // these sizes can't be more than 17 bits
   z->img_mcu_x = (s->img_x + z->img_mcu_w-1) / z->img_mcu_w;
   z->img_mcu_y = (s->img_y + z->img_mcu_h-1) / z->img_mcu_h;

   for (i=0; i < s->img_n; ++i) {
      struct stbi__jpeg_comp *c = &z->img_comp[i];
      stbi_uc *_Owned _Nullable __indexable plane;
      int w2;
      // number of effective pixels (e.g. for non-interleaved MCU)
      c->x = (s->img_x * c->h + h_max-1) / h_max;
      c->y = (s->img_y * c->v + v_max-1) / v_max;
      // to simplify generation, we'll allocate enough memory to decode
      // the bogus oversized data from using interleaved MCUs and their
      // big blocks (e.g. a 16x16 iMCU on an image of width 33); we won't
      // discard the extra data until colorspace conversion
      //
      // img_mcu_x, img_mcu_y: <=17 bits; comp[i].h and .v are <=4 (checked earlier)
      // so these muls can't overflow with 32-bit ints (which we require)
      w2 = z->img_mcu_x * c->h * 8;
      // (Safe C port: never; w2 is img_x rounded up to at most one MCU)
      if (w2 < 0 || w2 - 32 > STBI_MAX_DIMENSIONS)
         return stbi__free_jpeg_components(z, stbi__err("too large", "Image too large to decode"));
      c->w2 = w2;
      c->h2 = z->img_mcu_y * c->v * 8;
      // (Safe C port: the planes are empty here; _Take says so to the checker)
      STBI_FREE(_Take(c->data));
      STBI_FREE(_Take(c->coeff));
      STBI_FREE(_Take(c->linebuf));
      plane = stbi__malloc_mad2(c->w2, c->h2, 0);
      if (plane == NULL)
         return stbi__free_jpeg_components(z, stbi__err("outofmem", "Out of memory"));
      c->data = plane;
      c->size = c->w2 * c->h2;
      if (z->progressive) {
         short *_Owned _Nullable __indexable coeff = NULL;
         // w2, h2 are multiples of 8 (see above)
         c->coeff_w = c->w2 / 8;
         c->coeff_h = c->h2 / 8;
         if (stbi__mad3sizes_valid(c->w2, c->h2, sizeof(short), 0))
            coeff = stbi__malloc(c->w2 * c->h2 * sizeof(short));
         if (coeff == NULL)
            return stbi__free_jpeg_components(z, stbi__err("outofmem", "Out of memory"));
         // 0 all the coeffs now so they're guaranteed to be initialized
         memset(coeff,0,c->w2 * c->h2 * sizeof(short));
         c->coeff = coeff;
      }
   }

   return 1;
}

// use comparisons since in some cases we handle more than one case (e.g. SOF)
#define stbi__DNL(x)         ((x) == 0xdc)
#define stbi__SOI(x)         ((x) == 0xd8)
#define stbi__EOI(x)         ((x) == 0xd9)
#define stbi__SOF(x)         ((x) == 0xc0 || (x) == 0xc1 || (x) == 0xc2)
#define stbi__SOS(x)         ((x) == 0xda)

#define stbi__SOF_progressive(x)   ((x) == 0xc2)

static int stbi__decode_jpeg_header(stbi__context *s, stbi__jpeg *z, int scan)
{
   int m;
   z->jfif = 0;
   z->app14_color_transform = -1; // valid values are 0,1,2
   z->sc.marker = STBI__MARKER_none; // initialize cached marker to empty
   m = stbi__get_marker(s, &z->sc);
   if (!stbi__SOI(m)) return stbi__err("no SOI","Corrupt JPEG");
   if (scan == STBI__SCAN_type) return 1;
   m = stbi__get_marker(s, &z->sc);
   while (!stbi__SOF(m)) {
      if (!stbi__process_marker(s, z,m)) return 0;
      m = stbi__get_marker(s, &z->sc);
      while (m == STBI__MARKER_none) {
         // some files have extra padding after their blocks, so ok, we'll scan
         if (stbi__at_eof(s)) return stbi__err("no SOF", "Corrupt JPEG");
         m = stbi__get_marker(s, &z->sc);
      }
   }
   z->progressive = stbi__SOF_progressive(m);
   if (!stbi__process_frame_header(s, z, scan)) return 0;
   return 1;
}

static stbi_uc stbi__skip_jpeg_junk_at_end(stbi__context *s)
{
   // some JPEGs have junk at end, skip over it but if we find what looks
   // like a valid marker, resume there
   while (!stbi__at_eof(s)) {
      stbi_uc x = stbi__get8(s);
      while (x == 0xff) { // might be a marker
         if (stbi__at_eof(s)) return STBI__MARKER_none;
         x = stbi__get8(s);
         if (x != 0x00 && x != 0xff) {
            // not a stuffed zero or lead-in to another marker, looks
            // like an actual marker, return it
            return x;
         }
         // stuffed zero has x=0 now which ends the loop, meaning we go
         // back to regular scan loop.
         // repeated 0xff keeps trying to read the next byte of the marker.
      }
   }
   return STBI__MARKER_none;
}

// decode image to YCbCr format
static int stbi__decode_jpeg_image(stbi__context *s, stbi__jpeg *j)
{
   int m;
   int got_data = 0;
   // (Safe C port: the planes start null, as stbi__jpeg starts zeroed)
   j->restart_interval = 0;
   if (!stbi__decode_jpeg_header(s, j, STBI__SCAN_load)) return 0;
   m = stbi__get_marker(s, &j->sc);
   while (!stbi__EOI(m)) {
      if (stbi__SOS(m)) {
         got_data = 1;
         if (!stbi__process_scan_header(s, j)) return 0;
         if (!stbi__parse_entropy_coded_data(s, j)) return 0;
         if (j->sc.marker == STBI__MARKER_none ) {
            j->sc.marker = stbi__skip_jpeg_junk_at_end(s);
            // if we reach eof without hitting a marker, stbi__get_marker() below will fail and we'll eventually return 0
         }
         m = stbi__get_marker(s, &j->sc);
         if (STBI__RESTART(m))
            m = stbi__get_marker(s, &j->sc);
      } else if (stbi__DNL(m)) {
         int Ld = stbi__get16be(s);
         stbi__uint32 NL = stbi__get16be(s);
         if (Ld != 4) return stbi__err("bad DNL len", "Corrupt JPEG");
         if (NL != s->img_y) return stbi__err("bad DNL height", "Corrupt JPEG");
         m = stbi__get_marker(s, &j->sc);
      } else {
         if (!stbi__process_marker(s, j, m)) return 0;
         m = stbi__get_marker(s, &j->sc);
      }
   }
   if (j->progressive)
      stbi__jpeg_finish(s, j);
   return got_data;
}

// static jfif-centered resampling (across block boundaries)

// Safe C port: a resampler writes its row into out and returns nothing
// (returning in_near or out was a pointer that could be either); a component
// that needs no resampling has none, and its row is read from its plane
typedef stbi__resample_kernel resample_row_func;

#define stbi__div4(x) ((stbi_uc) ((x) >> 2))

static void stbi__resample_row_v_2(stbi_uc *__counted_by(w*hs) out, const stbi_uc *__counted_by(w) in_near, const stbi_uc *__counted_by(w) in_far, int w, int hs)
   _Pre(1 <= w && w <= STBI_MAX_DIMENSIONS && 1 <= hs && hs <= 4)
{
   // need to generate two samples vertically for every one in input
   int i;
   STBI_NOTUSED(hs);
   for (i=0; i < w; ++i)
      out[i] = stbi__div4(3*in_near[i] + in_far[i] + 2);
   return;
}

static void stbi__resample_row_h_2(stbi_uc *__counted_by(w*hs) out, const stbi_uc *__counted_by(w) in_near, const stbi_uc *__counted_by(w) in_far, int w, int hs)
   _Pre(1 <= w && w <= STBI_MAX_DIMENSIONS && 1 <= hs && hs <= 4)
{
   // need to generate two samples horizontally for every one in input
   int i;

   if (hs < 2) return; // (Safe C port: never; it is 2)
   if (w == 1) {
      // if only one sample, can't do any interpolation
      out[0] = out[1] = in_near[0];
      return;
   }

   out[0] = in_near[0];
   out[1] = stbi__div4(in_near[0]*3 + in_near[1] + 2);
   for (i=1; i < w-1; ++i) {
      int n = 3*in_near[i]+2;
      out[i*2+0] = stbi__div4(n+in_near[i-1]);
      out[i*2+1] = stbi__div4(n+in_near[i+1]);
   }
   out[i*2+0] = stbi__div4(in_near[w-2]*3 + in_near[w-1] + 2);
   out[i*2+1] = in_near[w-1];

   STBI_NOTUSED(in_far);

   return;
}

#define stbi__div16(x) ((stbi_uc) ((x) >> 4))

static void stbi__resample_row_hv_2(stbi_uc *__counted_by(w*hs) out_row, const stbi_uc *__counted_by(w) in_near, const stbi_uc *__counted_by(w) in_far, int w, int hs)
   _Pre(1 <= w && w <= STBI_MAX_DIMENSIONS && 1 <= hs && hs <= 4)
{
   // need to generate 2x2 samples for every one in input
   int i,t0,t1;
   if (hs < 2) return; // (Safe C port: never; it is 2)
   // (Safe C port: the output row, checked once, so the loop needs no checks)
   _Slice(stbi_uc, out, out_row, 0, 2*w);
   if (w == 1) {
      out[0] = out[1] = stbi__div4(3*in_near[0] + in_far[0] + 2);
      return;
   }

   t1 = 3*in_near[0] + in_far[0];
   out[0] = stbi__div4(t1+2);
   for (i=1; i < w; ++i) {
      t0 = t1;
      t1 = 3*in_near[i]+in_far[i];
      out[i*2-1] = stbi__div16(3*t0 + t1 + 8);
      out[i*2  ] = stbi__div16(3*t1 + t0 + 8);
   }
   out[w*2-1] = stbi__div4(t1+2);

   return;
}

#if defined(STBI__SSE2) || defined(STBI_NEON)
static stbi_uc *stbi__resample_row_hv_2_simd(stbi_uc *out, stbi_uc *in_near, stbi_uc *in_far, int w, int hs)
{
   // need to generate 2x2 samples for every one in input
   int i=0,t0,t1;

   if (w == 1) {
      out[0] = out[1] = stbi__div4(3*in_near[0] + in_far[0] + 2);
      return out;
   }

   t1 = 3*in_near[0] + in_far[0];
   // process groups of 8 pixels for as long as we can.
   // note we can't handle the last pixel in a row in this loop
   // because we need to handle the filter boundary conditions.
   for (; i < ((w-1) & ~7); i += 8) {
#if defined(STBI__SSE2)
      // load and perform the vertical filtering pass
      // this uses 3*x + y = 4*x + (y - x)
      __m128i zero  = _mm_setzero_si128();
      __m128i farb  = _mm_loadl_epi64((__m128i *) (in_far + i));
      __m128i nearb = _mm_loadl_epi64((__m128i *) (in_near + i));
      __m128i farw  = _mm_unpacklo_epi8(farb, zero);
      __m128i nearw = _mm_unpacklo_epi8(nearb, zero);
      __m128i diff  = _mm_sub_epi16(farw, nearw);
      __m128i nears = _mm_slli_epi16(nearw, 2);
      __m128i curr  = _mm_add_epi16(nears, diff); // current row

      // horizontal filter works the same based on shifted vers of current
      // row. "prev" is current row shifted right by 1 pixel; we need to
      // insert the previous pixel value (from t1).
      // "next" is current row shifted left by 1 pixel, with first pixel
      // of next block of 8 pixels added in.
      __m128i prv0 = _mm_slli_si128(curr, 2);
      __m128i nxt0 = _mm_srli_si128(curr, 2);
      __m128i prev = _mm_insert_epi16(prv0, t1, 0);
      __m128i next = _mm_insert_epi16(nxt0, 3*in_near[i+8] + in_far[i+8], 7);

      // horizontal filter, polyphase implementation since it's convenient:
      // even pixels = 3*cur + prev = cur*4 + (prev - cur)
      // odd  pixels = 3*cur + next = cur*4 + (next - cur)
      // note the shared term.
      __m128i bias  = _mm_set1_epi16(8);
      __m128i curs = _mm_slli_epi16(curr, 2);
      __m128i prvd = _mm_sub_epi16(prev, curr);
      __m128i nxtd = _mm_sub_epi16(next, curr);
      __m128i curb = _mm_add_epi16(curs, bias);
      __m128i even = _mm_add_epi16(prvd, curb);
      __m128i odd  = _mm_add_epi16(nxtd, curb);

      // interleave even and odd pixels, then undo scaling.
      __m128i int0 = _mm_unpacklo_epi16(even, odd);
      __m128i int1 = _mm_unpackhi_epi16(even, odd);
      __m128i de0  = _mm_srli_epi16(int0, 4);
      __m128i de1  = _mm_srli_epi16(int1, 4);

      // pack and write output
      __m128i outv = _mm_packus_epi16(de0, de1);
      _mm_storeu_si128((__m128i *) (out + i*2), outv);
#elif defined(STBI_NEON)
      // load and perform the vertical filtering pass
      // this uses 3*x + y = 4*x + (y - x)
      uint8x8_t farb  = vld1_u8(in_far + i);
      uint8x8_t nearb = vld1_u8(in_near + i);
      int16x8_t diff  = vreinterpretq_s16_u16(vsubl_u8(farb, nearb));
      int16x8_t nears = vreinterpretq_s16_u16(vshll_n_u8(nearb, 2));
      int16x8_t curr  = vaddq_s16(nears, diff); // current row

      // horizontal filter works the same based on shifted vers of current
      // row. "prev" is current row shifted right by 1 pixel; we need to
      // insert the previous pixel value (from t1).
      // "next" is current row shifted left by 1 pixel, with first pixel
      // of next block of 8 pixels added in.
      int16x8_t prv0 = vextq_s16(curr, curr, 7);
      int16x8_t nxt0 = vextq_s16(curr, curr, 1);
      int16x8_t prev = vsetq_lane_s16(t1, prv0, 0);
      int16x8_t next = vsetq_lane_s16(3*in_near[i+8] + in_far[i+8], nxt0, 7);

      // horizontal filter, polyphase implementation since it's convenient:
      // even pixels = 3*cur + prev = cur*4 + (prev - cur)
      // odd  pixels = 3*cur + next = cur*4 + (next - cur)
      // note the shared term.
      int16x8_t curs = vshlq_n_s16(curr, 2);
      int16x8_t prvd = vsubq_s16(prev, curr);
      int16x8_t nxtd = vsubq_s16(next, curr);
      int16x8_t even = vaddq_s16(curs, prvd);
      int16x8_t odd  = vaddq_s16(curs, nxtd);

      // undo scaling and round, then store with even/odd phases interleaved
      uint8x8x2_t o;
      o.val[0] = vqrshrun_n_s16(even, 4);
      o.val[1] = vqrshrun_n_s16(odd,  4);
      vst2_u8(out + i*2, o);
#endif

      // "previous" value for next iter
      t1 = 3*in_near[i+7] + in_far[i+7];
   }

   t0 = t1;
   t1 = 3*in_near[i] + in_far[i];
   out[i*2] = stbi__div16(3*t1 + t0 + 8);

   for (++i; i < w; ++i) {
      t0 = t1;
      t1 = 3*in_near[i]+in_far[i];
      out[i*2-1] = stbi__div16(3*t0 + t1 + 8);
      out[i*2  ] = stbi__div16(3*t1 + t0 + 8);
   }
   out[w*2-1] = stbi__div4(t1+2);

   STBI_NOTUSED(hs);

   return out;
}
#endif

static void stbi__resample_row_generic(stbi_uc *__counted_by(w*hs) out, const stbi_uc *__counted_by(w) in_near, const stbi_uc *__counted_by(w) in_far, int w, int hs)
   _Pre(1 <= w && w <= STBI_MAX_DIMENSIONS && 1 <= hs && hs <= 4)
{
   // resample with nearest-neighbor
   int i,j;
   STBI_NOTUSED(in_far);
   for (i=0; i < w; ++i)
      for (j=0; j < hs; ++j)
         out[i*hs+j] = in_near[i];
   return;
}

// this is a reduced-precision calculation of YCbCr-to-RGB introduced
// to make sure the code produces the same results in both SIMD and scalar
#define stbi__float2fixed(x)  (((int) ((x) * 4096.0f + 0.5f)) << 8)
static void stbi__YCbCr_to_RGB_row(stbi_uc *__counted_by(count*step + 1) out_row, const stbi_uc *__counted_by(count) y, const stbi_uc *__counted_by(count) pcb, const stbi_uc *__counted_by(count) pcr, int count, int step)
   _Pre(0 <= count && count <= STBI_MAX_DIMENSIONS && 3 <= step && step <= 4)
{
   int i;
   // (Safe C port: each pixel's 4 bytes are checked once)
   for (i=0; i < count; ++i) {
      _Slice(stbi_uc, out, out_row, i*step, 4);
      int y_fixed = (y[i] << 20) + (1<<19); // rounding
      int r,g,b;
      int cr = pcr[i] - 128;
      int cb = pcb[i] - 128;
      r = y_fixed +  cr* stbi__float2fixed(1.40200f);
      g = y_fixed + (cr*-stbi__float2fixed(0.71414f)) + ((cb*-stbi__float2fixed(0.34414f)) & 0xffff0000);
      b = y_fixed                                     +   cb* stbi__float2fixed(1.77200f);
      r >>= 20;
      g >>= 20;
      b >>= 20;
      if ((unsigned) r > 255) { if (r < 0) r = 0; else r = 255; }
      if ((unsigned) g > 255) { if (g < 0) g = 0; else g = 255; }
      if ((unsigned) b > 255) { if (b < 0) b = 0; else b = 255; }
      out[0] = (stbi_uc)r;
      out[1] = (stbi_uc)g;
      out[2] = (stbi_uc)b;
      out[3] = 255;
   }
}

#if defined(STBI__SSE2) || defined(STBI_NEON)
static void stbi__YCbCr_to_RGB_simd(stbi_uc *out, stbi_uc const *y, stbi_uc const *pcb, stbi_uc const *pcr, int count, int step)
{
   int i = 0;

#ifdef STBI__SSE2
   // step == 3 is pretty ugly on the final interleave, and i'm not convinced
   // it's useful in practice (you wouldn't use it for textures, for example).
   // so just accelerate step == 4 case.
   if (step == 4) {
      // this is a fairly straightforward implementation and not super-optimized.
      __m128i signflip  = _mm_set1_epi8(-0x80);
      __m128i cr_const0 = _mm_set1_epi16(   (short) ( 1.40200f*4096.0f+0.5f));
      __m128i cr_const1 = _mm_set1_epi16( - (short) ( 0.71414f*4096.0f+0.5f));
      __m128i cb_const0 = _mm_set1_epi16( - (short) ( 0.34414f*4096.0f+0.5f));
      __m128i cb_const1 = _mm_set1_epi16(   (short) ( 1.77200f*4096.0f+0.5f));
      __m128i y_bias = _mm_set1_epi8((char) (unsigned char) 128);
      __m128i xw = _mm_set1_epi16(255); // alpha channel

      for (; i+7 < count; i += 8) {
         // load
         __m128i y_bytes = _mm_loadl_epi64((__m128i *) (y+i));
         __m128i cr_bytes = _mm_loadl_epi64((__m128i *) (pcr+i));
         __m128i cb_bytes = _mm_loadl_epi64((__m128i *) (pcb+i));
         __m128i cr_biased = _mm_xor_si128(cr_bytes, signflip); // -128
         __m128i cb_biased = _mm_xor_si128(cb_bytes, signflip); // -128

         // unpack to short (and left-shift cr, cb by 8)
         __m128i yw  = _mm_unpacklo_epi8(y_bias, y_bytes);
         __m128i crw = _mm_unpacklo_epi8(_mm_setzero_si128(), cr_biased);
         __m128i cbw = _mm_unpacklo_epi8(_mm_setzero_si128(), cb_biased);

         // color transform
         __m128i yws = _mm_srli_epi16(yw, 4);
         __m128i cr0 = _mm_mulhi_epi16(cr_const0, crw);
         __m128i cb0 = _mm_mulhi_epi16(cb_const0, cbw);
         __m128i cb1 = _mm_mulhi_epi16(cbw, cb_const1);
         __m128i cr1 = _mm_mulhi_epi16(crw, cr_const1);
         __m128i rws = _mm_add_epi16(cr0, yws);
         __m128i gwt = _mm_add_epi16(cb0, yws);
         __m128i bws = _mm_add_epi16(yws, cb1);
         __m128i gws = _mm_add_epi16(gwt, cr1);

         // descale
         __m128i rw = _mm_srai_epi16(rws, 4);
         __m128i bw = _mm_srai_epi16(bws, 4);
         __m128i gw = _mm_srai_epi16(gws, 4);

         // back to byte, set up for transpose
         __m128i brb = _mm_packus_epi16(rw, bw);
         __m128i gxb = _mm_packus_epi16(gw, xw);

         // transpose to interleave channels
         __m128i t0 = _mm_unpacklo_epi8(brb, gxb);
         __m128i t1 = _mm_unpackhi_epi8(brb, gxb);
         __m128i o0 = _mm_unpacklo_epi16(t0, t1);
         __m128i o1 = _mm_unpackhi_epi16(t0, t1);

         // store
         _mm_storeu_si128((__m128i *) (out + 0), o0);
         _mm_storeu_si128((__m128i *) (out + 16), o1);
         out += 32;
      }
   }
#endif

#ifdef STBI_NEON
   // in this version, step=3 support would be easy to add. but is there demand?
   if (step == 4) {
      // this is a fairly straightforward implementation and not super-optimized.
      uint8x8_t signflip = vdup_n_u8(0x80);
      int16x8_t cr_const0 = vdupq_n_s16(   (short) ( 1.40200f*4096.0f+0.5f));
      int16x8_t cr_const1 = vdupq_n_s16( - (short) ( 0.71414f*4096.0f+0.5f));
      int16x8_t cb_const0 = vdupq_n_s16( - (short) ( 0.34414f*4096.0f+0.5f));
      int16x8_t cb_const1 = vdupq_n_s16(   (short) ( 1.77200f*4096.0f+0.5f));

      for (; i+7 < count; i += 8) {
         // load
         uint8x8_t y_bytes  = vld1_u8(y + i);
         uint8x8_t cr_bytes = vld1_u8(pcr + i);
         uint8x8_t cb_bytes = vld1_u8(pcb + i);
         int8x8_t cr_biased = vreinterpret_s8_u8(vsub_u8(cr_bytes, signflip));
         int8x8_t cb_biased = vreinterpret_s8_u8(vsub_u8(cb_bytes, signflip));

         // expand to s16
         int16x8_t yws = vreinterpretq_s16_u16(vshll_n_u8(y_bytes, 4));
         int16x8_t crw = vshll_n_s8(cr_biased, 7);
         int16x8_t cbw = vshll_n_s8(cb_biased, 7);

         // color transform
         int16x8_t cr0 = vqdmulhq_s16(crw, cr_const0);
         int16x8_t cb0 = vqdmulhq_s16(cbw, cb_const0);
         int16x8_t cr1 = vqdmulhq_s16(crw, cr_const1);
         int16x8_t cb1 = vqdmulhq_s16(cbw, cb_const1);
         int16x8_t rws = vaddq_s16(yws, cr0);
         int16x8_t gws = vaddq_s16(vaddq_s16(yws, cb0), cr1);
         int16x8_t bws = vaddq_s16(yws, cb1);

         // undo scaling, round, convert to byte
         uint8x8x4_t o;
         o.val[0] = vqrshrun_n_s16(rws, 4);
         o.val[1] = vqrshrun_n_s16(gws, 4);
         o.val[2] = vqrshrun_n_s16(bws, 4);
         o.val[3] = vdup_n_u8(255);

         // store, interleaving r/g/b/a
         vst4_u8(out, o);
         out += 8*4;
      }
   }
#endif

   for (; i < count; ++i) {
      int y_fixed = (y[i] << 20) + (1<<19); // rounding
      int r,g,b;
      int cr = pcr[i] - 128;
      int cb = pcb[i] - 128;
      r = y_fixed + cr* stbi__float2fixed(1.40200f);
      g = y_fixed + cr*-stbi__float2fixed(0.71414f) + ((cb*-stbi__float2fixed(0.34414f)) & 0xffff0000);
      b = y_fixed                                   +   cb* stbi__float2fixed(1.77200f);
      r >>= 20;
      g >>= 20;
      b >>= 20;
      if ((unsigned) r > 255) { if (r < 0) r = 0; else r = 255; }
      if ((unsigned) g > 255) { if (g < 0) g = 0; else g = 255; }
      if ((unsigned) b > 255) { if (b < 0) b = 0; else b = 255; }
      out[0] = (stbi_uc)r;
      out[1] = (stbi_uc)g;
      out[2] = (stbi_uc)b;
      out[3] = 255;
      out += step;
   }
}
#endif

// set up the kernels
static void stbi__setup_jpeg(stbi__jpeg *j)
{
   j->idct_block_kernel = stbi__idct_block;
   j->YCbCr_to_RGB_kernel = stbi__YCbCr_to_RGB_row;
   j->resample_row_hv_2_kernel = stbi__resample_row_hv_2;

#ifdef STBI__SSE2
   if (stbi__sse2_available()) {
      j->idct_block_kernel = stbi__idct_simd;
      j->YCbCr_to_RGB_kernel = stbi__YCbCr_to_RGB_simd;
      j->resample_row_hv_2_kernel = stbi__resample_row_hv_2_simd;
   }
#endif

#ifdef STBI_NEON
   j->idct_block_kernel = stbi__idct_simd;
   j->YCbCr_to_RGB_kernel = stbi__YCbCr_to_RGB_simd;
   j->resample_row_hv_2_kernel = stbi__resample_row_hv_2_simd;
#endif
}

// clean up the temporary component buffers
static void stbi__cleanup_jpeg(stbi__jpeg *j)
{
   stbi__free_jpeg_components(j, 0);
}

typedef struct
{
   resample_row_func _Nullable resample; // (Safe C port: null when the row is the plane's own)
   int line0,line1; // (Safe C port: offsets into the component's plane; were pointers)
   int line;        // (Safe C port: the one of them this output row is nearest to)
   int last,w2;     // (Safe C port: the offset of the plane's last row of pixels, and the size of a row)
   int hs,vs;   // expansion factor in each axis
   int w_lores; // horizontal pixels pre-expansion
   int ystep;   // how far through vertical expansion we are
} _Invariant(1 <= hs && hs <= 4 && 1 <= w_lores && w_lores <= STBI_MAX_DIMENSIONS && w_lores <= w2 && 0 <= line0 && line0 <= last && 0 <= line1 && line1 <= last && 0 <= line && line <= last) stbi__resample;

// fast 0..255 * 0..255 => 0..255 rounded multiplication
static stbi_uc stbi__blinn_8x8(stbi_uc x, stbi_uc y)
{
   unsigned int t = x*y + 128;
   return (stbi_uc) ((t + (t >>8)) >> 8);
}

// Safe C port: the w pixels component k produced this time: its line buffer,
// or, when it is not resampled, a row of its plane (stb_image kept the pointer
// the resampler returned). Never null: both hold w pixels
static const stbi_uc *_Nullable __counted_by_or_null(w) stbi__jpeg_out_row(const stbi__jpeg *z, const stbi__resample *__counted_by(4) res, int k, int w)
   _Pre(0 <= k && k <= 3 && 0 <= w)
{
   const struct stbi__jpeg_comp *c = &z->img_comp[k];
   const stbi__resample *r = &res[k];
   if (r->resample) {
      if (w > c->line_n) return NULL;
      return c->linebuf;
   }
   if (!c->data || w > r->w2 || r->last > c->size - r->w2) return NULL;
   return c->data + r->line;
}

static stbi_uc *_Owned _Nullable __indexable load_jpeg_image(stbi__context *s, stbi__jpeg *z, int *out_x, int *out_y, int *_Nullable comp, int req_comp)
{
   int n, decode_n, is_rgb;
   s->img_n = 0; // make stbi__cleanup_jpeg safe

   // validate req_comp
   if (req_comp < 0 || req_comp > 4) return stbi__errpuc("bad req_comp", "Internal error");

   // load a jpeg image from whichever source, but leave in YCbCr format
   if (!stbi__decode_jpeg_image(s, z)) { stbi__cleanup_jpeg(z); return NULL; }

   // determine actual number of components to generate
   n = req_comp ? req_comp : s->img_n >= 3 ? 3 : 1;

   is_rgb = s->img_n == 3 && (z->rgb == 3 || (z->app14_color_transform == 0 && !z->jfif));

   if (s->img_n == 3 && n < 3 && !is_rgb)
      decode_n = 1;
   else
      decode_n = s->img_n;

   // nothing to do if no components requested; check this now to avoid
   // accessing uninitialized coutput[0] later
   if (decode_n <= 0) { stbi__cleanup_jpeg(z); return NULL; }

   // resample and color-convert
   {
      int k;
      unsigned int i,j;
      const unsigned int w = s->img_x, h = s->img_y;
      stbi_uc *_Owned _Nullable __indexable output;
      const int line_n = w + 3;

      stbi__resample res_comp[4] = {
         { .hs = 1, .w_lores = 1, .w2 = 1 }, { .hs = 1, .w_lores = 1, .w2 = 1 },
         { .hs = 1, .w_lores = 1, .w2 = 1 }, { .hs = 1, .w_lores = 1, .w2 = 1 }
      };

      for (k=0; k < decode_n; ++k) {
         stbi__resample *r = &res_comp[k];
         struct stbi__jpeg_comp *c = &z->img_comp[k];

         // allocate line buffer big enough for upsampling off the edges
         // with upsample factor of 4
         stbi_uc *_Owned _Nullable __indexable linebuf = stbi__malloc(line_n);
         if (!linebuf) { stbi__cleanup_jpeg(z); return stbi__errpuc("outofmem", "Out of memory"); }
         STBI_FREE(_Take(c->linebuf)); // (Safe C port: empty; says so)
         c->linebuf = linebuf;
         c->line_n = line_n;

         // (Safe C port: the sizes the rows rest on, tested once for the image; they always hold)
         {
            const int hs = z->img_h_max / c->h, w2 = c->w2, below = c->y - 1;
            const int w_lores = (s->img_x + hs-1) / hs;
            if (hs < 1 || hs > 4 || w_lores < 1 || w_lores > w2 || w_lores > STBI_MAX_DIMENSIONS || below < 0 || below > INT_MAX / w2) {
               stbi__cleanup_jpeg(z);
               return stbi__errpuc("bad size", "Internal error");
            }
            *r = (stbi__resample) { .hs = hs, .w_lores = w_lores, .w2 = w2, .last = w2 * below };
         }
         r->vs      = z->img_v_max / c->v;
         r->ystep   = r->vs >> 1;

         if      (r->hs == 1 && r->vs == 1) r->resample = NULL;
         else if (r->hs == 1 && r->vs == 2) r->resample = stbi__resample_row_v_2;
         else if (r->hs == 2 && r->vs == 1) r->resample = stbi__resample_row_h_2;
         else if (r->hs == 2 && r->vs == 2) r->resample = z->resample_row_hv_2_kernel;
         else                               r->resample = stbi__resample_row_generic;
      }

      // can't error after this so, this is safe
      output = stbi__malloc_mad3(n, w, h, 1);
      if (!output) { stbi__cleanup_jpeg(z); return stbi__errpuc("outofmem", "Out of memory"); }

      // now go ahead and resample
      for (j=0; j < h; ++j) {
         stbi_uc *__indexable out = output + n * w * j;
         const stbi_uc *_Nullable __indexable row0, *_Nullable __indexable row1, *_Nullable __indexable row2, *_Nullable __indexable row3;
         const stbi_uc *__indexable co0, *__indexable co1, *__indexable co2, *__indexable co3;
         for (k=0; k < decode_n; ++k) {
            stbi__resample *r = &res_comp[k];
            int y_bot = r->ystep >= (r->vs >> 1);
            resample_row_func _Nullable resample = r->resample;
            r->line = y_bot ? r->line1 : r->line0;
            if (resample) {
               struct stbi__jpeg_comp *c = &z->img_comp[k];
               stbi_uc *_Nullable linebuf = c->linebuf;
               const stbi_uc *_Nullable plane = c->data;
               if (linebuf && plane && r->w_lores * r->hs <= c->line_n && r->last <= c->size - r->w2) // (Safe C port: always)
                  resample(linebuf,
                           plane + (y_bot ? r->line1 : r->line0),
                           plane + (y_bot ? r->line0 : r->line1),
                           r->w_lores, r->hs);
            }
            if (++r->ystep >= r->vs) {
               r->ystep = 0;
               r->line0 = r->line1;
               if (r->line1 <= r->last - r->w2)
                  r->line1 += r->w2;
            }
         }
         // (Safe C port: a row past decode_n, null in stb_image, is the first one; it is not read)
         row0 = stbi__jpeg_out_row(z, res_comp, 0, w);
         row1 = stbi__jpeg_out_row(z, res_comp, decode_n > 1 ? 1 : 0, w);
         row2 = stbi__jpeg_out_row(z, res_comp, decode_n > 2 ? 2 : 0, w);
         row3 = stbi__jpeg_out_row(z, res_comp, decode_n > 3 ? 3 : 0, w);
         if (!row0 || !row1 || !row2 || !row3) { // (Safe C port: never)
            STBI_FREE(output);
            stbi__cleanup_jpeg(z);
            return stbi__errpuc("bad size", "Internal error");
         }
         co0 = row0; co1 = row1; co2 = row2; co3 = row3;
         if (n >= 3) {
            const stbi_uc *__indexable y = co0;
            if (s->img_n == 3) {
               if (is_rgb) {
                  for (i=0; i < w; ++i) {
                     out[0] = y[i];
                     out[1] = co1[i];
                     out[2] = co2[i];
                     out[3] = 255;
                     out += n;
                  }
               } else {
                  z->YCbCr_to_RGB_kernel(out, y, co1, co2, w, n);
               }
            } else if (s->img_n == 4) {
               if (z->app14_color_transform == 0) { // CMYK
                  for (i=0; i < w; ++i) {
                     stbi_uc m = co3[i];
                     out[0] = stbi__blinn_8x8(co0[i], m);
                     out[1] = stbi__blinn_8x8(co1[i], m);
                     out[2] = stbi__blinn_8x8(co2[i], m);
                     out[3] = 255;
                     out += n;
                  }
               } else if (z->app14_color_transform == 2) { // YCCK
                  z->YCbCr_to_RGB_kernel(out, y, co1, co2, w, n);
                  for (i=0; i < w; ++i) {
                     stbi_uc m = co3[i];
                     out[0] = stbi__blinn_8x8(255 - out[0], m);
                     out[1] = stbi__blinn_8x8(255 - out[1], m);
                     out[2] = stbi__blinn_8x8(255 - out[2], m);
                     out += n;
                  }
               } else { // YCbCr + alpha?  Ignore the fourth channel for now
                  z->YCbCr_to_RGB_kernel(out, y, co1, co2, w, n);
               }
            } else
               for (i=0; i < w; ++i) {
                  out[0] = out[1] = out[2] = y[i];
                  out[3] = 255; // not used if n==3
                  out += n;
               }
         } else {
            if (is_rgb) {
               if (n == 1)
                  for (i=0; i < w; ++i)
                     *out++ = stbi__compute_y(co0[i], co1[i], co2[i]);
               else {
                  for (i=0; i < w; ++i, out += 2) {
                     out[0] = stbi__compute_y(co0[i], co1[i], co2[i]);
                     out[1] = 255;
                  }
               }
            } else if (s->img_n == 4 && z->app14_color_transform == 0) {
               for (i=0; i < w; ++i) {
                  stbi_uc m = co3[i];
                  stbi_uc r = stbi__blinn_8x8(co0[i], m);
                  stbi_uc g = stbi__blinn_8x8(co1[i], m);
                  stbi_uc b = stbi__blinn_8x8(co2[i], m);
                  out[0] = stbi__compute_y(r, g, b);
                  out[1] = 255;
                  out += n;
               }
            } else if (s->img_n == 4 && z->app14_color_transform == 2) {
               for (i=0; i < w; ++i) {
                  out[0] = stbi__blinn_8x8(255 - co0[i], co3[i]);
                  out[1] = 255;
                  out += n;
               }
            } else {
               const stbi_uc *__indexable y = co0;
               if (n == 1)
                  for (i=0; i < w; ++i) out[i] = y[i];
               else
                  for (i=0; i < w; ++i) { *out++ = y[i]; *out++ = 255; }
            }
         }
      }
      stbi__cleanup_jpeg(z);
      *out_x = s->img_x;
      *out_y = s->img_y;
      if (comp) *comp = s->img_n >= 3 ? 3 : 1; // report original components, not output
      return output;
   }
}

// (Safe C port: stbi__jpeg is calloc'd, and its planes are freed before it on every path)
static stbi_uc *_Owned _Nullable __indexable stbi__jpeg_load(stbi__context *s, int *x, int *y, int *_Nullable comp, int req_comp, stbi__result_info *ri)
{
   stbi_uc *_Owned _Nullable __indexable result;
   stbi__jpeg *_Owned _Nullable j = calloc(1, sizeof(stbi__jpeg));
   if (!j) return stbi__errpuc("outofmem", "Out of memory");
   STBI_NOTUSED(ri);
   stbi__setup_jpeg(j);
   result = load_jpeg_image(s, j, x,y,comp,req_comp);
   stbi__free_jpeg_components(j, 0);
   STBI_FREE(j);
   return result;
}

static int stbi__jpeg_test(stbi__context *s)
{
   int r;
   stbi__jpeg *_Owned _Nullable j = calloc(1, sizeof(stbi__jpeg));
   if (!j) return stbi__err("outofmem", "Out of memory");
   stbi__setup_jpeg(j);
   r = stbi__decode_jpeg_header(s, j, STBI__SCAN_type);
   stbi__rewind(s);
   stbi__free_jpeg_components(j, 0);
   STBI_FREE(j);
   return r;
}

static int stbi__jpeg_info_raw(stbi__context *s, stbi__jpeg *j, int *_Nullable x, int *_Nullable y, int *_Nullable comp)
{
   if (!stbi__decode_jpeg_header(s, j, STBI__SCAN_header)) {
      stbi__rewind( s );
      return 0;
   }
   if (x) *x = s->img_x;
   if (y) *y = s->img_y;
   if (comp) *comp = s->img_n >= 3 ? 3 : 1;
   return 1;
}

static int stbi__jpeg_info(stbi__context *s, stbi_info_res *res)
{
   int result;
   stbi__jpeg *_Owned _Nullable j = calloc(1, sizeof(stbi__jpeg));
   if (!j) return stbi__err("outofmem", "Out of memory");
   result = stbi__jpeg_info_raw(s, j, &res->x, &res->y, &res->comp);
   if (result) {
       res->type = STBI_type_jpeg;
   }
   stbi__free_jpeg_components(j, 0);
   STBI_FREE(j);
   return result;
}
#endif

// public domain zlib decode    v0.2  Sean Barrett 2006-11-18
//    simple implementation
//      - all input must be provided in an upfront buffer
//      - all output is written to a single output buffer (can malloc/realloc)
//    performance
//      - fast huffman

#ifndef STBI_NO_ZLIB

// fast-way is faster to check than jpeg huffman, but slow way is slower
#define STBI__ZFAST_BITS  9 // accelerate all cases in default tables
#define STBI__ZFAST_MASK  ((1 << STBI__ZFAST_BITS) - 1)
#define STBI__ZNSYMS 288 // number of symbols in literal/length alphabet

// zlib-style huffman encoding
// (jpegs packs from left, zlib from right, so can't share code)
typedef struct
{
   stbi__uint16 fast[1 << STBI__ZFAST_BITS];
   stbi__uint16 firstcode[16];
   int maxcode[17];
   stbi__uint16 firstsymbol[16];
   stbi_uc  size[STBI__ZNSYMS];
   stbi__uint16 value[STBI__ZNSYMS];
} stbi__zhuffman;

stbi_inline static int stbi__bitreverse16(int n)
   _Post(0 <= return && return <= 65535)
{
  n = ((n & 0xAAAA) >>  1) | ((n & 0x5555) << 1);
  n = ((n & 0xCCCC) >>  2) | ((n & 0x3333) << 2);
  n = ((n & 0xF0F0) >>  4) | ((n & 0x0F0F) << 4);
  n = ((n & 0xFF00) >>  8) | ((n & 0x00FF) << 8);
  return n;
}

stbi_inline static int stbi__bit_reverse(int v, int bits)
   _Pre(0 <= bits && bits <= 16) _Post(0 <= return)
{
   STBI_ASSERT(bits <= 16);
   // to bit reverse n bits, reverse 16 and shift
   // e.g. 11 bits, bit reverse and shift away 5
   return stbi__bitreverse16(v) >> (16-bits);
}

// Safe C port: code lengths with their limit; a table is built from the entries
// 'from' to 'end'-1 (was a pointer to the first one and a count)
typedef struct
{
   stbi_uc len[286+32+137];//padding for maximum single op
} _Invariant(len[] <= 15) stbi__zlengths;

static int stbi__zbuild_huffman(stbi__zhuffman *z, const stbi__zlengths *sizelist, int from, int end)
   _Pre(0 <= from && from <= end && end <= 455)
{
   int i,k=0;
   int code, next_code[16], sizes[17];

   // DEFLATE spec for generating codes
   memset(sizes, 0, sizeof(sizes));
   memset(z->fast, 0, sizeof(z->fast));
   for (i=from; i < end; ++i)
      ++sizes[sizelist->len[i]];
   sizes[0] = 0;
   for (i=1; i < 16; ++i)
      if (sizes[i] > (1 << i))
         return stbi__err("bad sizes", "Corrupt PNG");
   code = 0;
   for (i=1; i < 16; ++i) {
      next_code[i] = code;
      z->firstcode[i] = (stbi__uint16) code;
      z->firstsymbol[i] = (stbi__uint16) k;
      code = (code + sizes[i]);
      if (sizes[i])
         if (code-1 >= (1 << i)) return stbi__err("bad codelengths","Corrupt PNG");
      z->maxcode[i] = code << (16-i); // preshift for inner loop
      code <<= 1;
      k += sizes[i];
   }
   z->maxcode[16] = 0x10000; // sentinel
   for (i=from; i < end; ++i) {
      int s = sizelist->len[i];
      if (s) {
         int c = next_code[s] - z->firstcode[s] + z->firstsymbol[s];
         stbi__uint16 fastv = (stbi__uint16) ((s << 9) | (i - from));
         z->size [c] = (stbi_uc     ) s;
         z->value[c] = (stbi__uint16) (i - from);
         if (s <= STBI__ZFAST_BITS) {
            int j = stbi__bit_reverse(next_code[s],s);
            while (j < (1 << STBI__ZFAST_BITS)) {
               z->fast[j] = fastv;
               j += (1 << s);
            }
         }
         ++next_code[s];
      }
   }
   return 1;
}

// zlib-from-memory implementation for PNG reading
//    because PNG allows splitting the zlib stream arbitrarily,
//    and it's annoying structurally to have PNG call ZLIB call PNG,
//    we require PNG read all the IDATs and combine them into a single
//    memory buffer
//
// Safe C port: the input is borrowed (a '_View', read by index) and the
// output is owned, so they are two structs: stbi__zbuf and stbi__zout.

typedef struct _View
{
   const stbi_uc *__counted_by(zbuffer_len) zbuffer;
   int zbuffer_len;
   int zpos;
   int num_bits;
   int hit_zeof_once;
   stbi__uint32 code_buffer;

   stbi__zhuffman z_length, z_distance;
} _Invariant(0 <= zpos && zpos <= zbuffer_len) stbi__zbuf;

typedef struct
{
   char *_Owned _Nullable __sized_by_or_null(zout_len) zout_start;
   int   zout_len; // bytes allocated (was zout_end)
   int   zout;     // bytes written (was a pointer)
   int   z_expandable;
} _Invariant(0 <= zout && 0 <= zout_len) stbi__zout;

stbi_inline static int stbi__zeof(stbi__zbuf *z)
{
   return (z->zpos >= z->zbuffer_len);
}

stbi_inline static stbi_uc stbi__zget8(stbi__zbuf *z)
{
   return z->zpos >= z->zbuffer_len ? 0 : z->zbuffer[z->zpos++]; // (Safe C port: stbi__zeof)
}

static void stbi__fill_bits(stbi__zbuf *z)
{
   do {
      if (z->code_buffer >= (1U << z->num_bits)) {
        z->zpos = z->zbuffer_len;  /* treat this as EOF so we fail. */
        return;
      }
      z->code_buffer |= (unsigned int) stbi__zget8(z) << z->num_bits;
      z->num_bits += 8;
   } while (z->num_bits <= 24);
}

stbi_inline static unsigned int stbi__zreceive(stbi__zbuf *z, int n)
{
   unsigned int k;
   if (z->num_bits < n) stbi__fill_bits(z);
   k = z->code_buffer & ((1 << n) - 1);
   z->code_buffer >>= n;
   z->num_bits -= n;
   return k;
}

static int stbi__zhuffman_decode_slowpath(stbi__zbuf *a, const stbi__zhuffman *z)
{
   int b,s,k;
   // not resolved by fast table, so compute it the slow way
   // use jpeg approach, which requires MSbits at top
   k = stbi__bit_reverse(a->code_buffer, 16);
   for (s=STBI__ZFAST_BITS+1; ; ++s)
      if (k < z->maxcode[s])
         break;
   if (s >= 16) return -1; // invalid code!
   // code size is s, so:
   b = (k >> (16-s)) - z->firstcode[s] + z->firstsymbol[s];
   if (b >= STBI__ZNSYMS) return -1; // some data was corrupt somewhere!
   if (z->size[b] != s) return -1;  // was originally an assert, but report failure instead.
   a->code_buffer >>= s;
   a->num_bits -= s;
   return z->value[b];
}

stbi_inline static int stbi__zhuffman_decode(stbi__zbuf *a, const stbi__zhuffman *z)
{
   int b,s;
   if (a->num_bits < 16) {
      if (stbi__zeof(a)) {
         if (!a->hit_zeof_once) {
            // This is the first time we hit eof, insert 16 extra padding btis
            // to allow us to keep going; if we actually consume any of them
            // though, that is invalid data. This is caught later.
            a->hit_zeof_once = 1;
            a->num_bits += 16; // add 16 implicit zero bits
         } else {
            // We already inserted our extra 16 padding bits and are again
            // out, this stream is actually prematurely terminated.
            return -1;
         }
      } else {
         stbi__fill_bits(a);
      }
   }
   b = z->fast[a->code_buffer & STBI__ZFAST_MASK];
   if (b) {
      s = b >> 9;
      a->code_buffer >>= s;
      a->num_bits -= s;
      return b & 511;
   }
   return stbi__zhuffman_decode_slowpath(a, z);
}

static int stbi__zexpand(stbi__zout *z, int n)  // need to make room for n bytes
   _Post(return == 0 || z->zout + n <= z->zout_len)
{
   char *_Owned _Nullable __indexable q;
   char *_Owned _Nullable __indexable old;
   unsigned int cur, limit, old_limit;
   if (!z->z_expandable) return stbi__err("output buffer limit","Corrupt PNG");
   if (n < 0) return stbi__err("outofmem", "Out of memory"); // (Safe C port: no caller asks this)
   cur   = (unsigned int) z->zout;
   limit = old_limit = (unsigned) z->zout_len;
   if (limit == 0) limit = 1;
   if (UINT_MAX - cur < (unsigned) n) return stbi__err("outofmem", "Out of memory");
   while (cur + n > limit) {
      if(limit > UINT_MAX / 2) return stbi__err("outofmem", "Out of memory");
      limit *= 2;
   }
   // (Safe C port: a buffer past INT_MAX could not be counted; stb_image would fail on it later)
   if (limit > INT_MAX) return stbi__err("outofmem", "Out of memory");
   old = _Take(z->zout_start);
   q = STBI_REALLOC_SIZED(old, old_limit, limit);
   // (Safe C port: the block is still there; the caller frees it as z->zout_start)
   if (q == NULL) { z->zout_start = _Take(old); z->zout_len = old_limit; return stbi__err("outofmem", "Out of memory"); }
   z->zout_start = q;
   z->zout_len   = limit;
   return 1;
}

static const int stbi__zlength_base[31] = {
   3,4,5,6,7,8,9,10,11,13,
   15,17,19,23,27,31,35,43,51,59,
   67,83,99,115,131,163,195,227,258,0,0 };

static const int stbi__zlength_extra[31]=
{ 0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0,0,0 };

static const int stbi__zdist_base[32] = { 1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,
257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577,0,0};

static const int stbi__zdist_extra[32] =
{ 0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13};

// Safe C port: the output is written by index into o->zout_start, which is
// tested for null where it is fetched (it is not null once there is room:
// stbi__zexpand made it); a match is copied between two slices, checked once
static int stbi__parse_huffman_block(stbi__zbuf *a, stbi__zout *o)
{
   int zout = o->zout;
   for(;;) {
      _Invariant(0 <= zout);
      int z = stbi__zhuffman_decode(a, &a->z_length);
      if (z < 256) {
         char *_Nullable out;
         if (z < 0) return stbi__err("bad huffman code","Corrupt PNG"); // error in huffman codes
         if (zout >= o->zout_len) {
            o->zout = zout;
            if (!stbi__zexpand(o, 1)) return 0;
            zout = o->zout;
         }
         out = o->zout_start;
         if (!out) return stbi__err("outofmem", "Out of memory");
         out[zout++] = (char) z;
      } else {
         char *_Nullable out;
         int len,dist;
         if (z == 256) {
            o->zout = zout;
            if (a->hit_zeof_once && a->num_bits < 16) {
               // The first time we hit zeof, we inserted 16 extra zero bits into our bit
               // buffer so the decoder can just do its speculative decoding. But if we
               // actually consumed any of those bits (which is the case when num_bits < 16),
               // the stream actually read past the end so it is malformed.
               return stbi__err("unexpected end","Corrupt PNG");
            }
            return 1;
         }
         if (z >= 286) return stbi__err("bad huffman code","Corrupt PNG"); // per DEFLATE, length codes 286 and 287 must not appear in compressed data
         z -= 257;
         len = stbi__zlength_base[z];
         if (stbi__zlength_extra[z]) len += stbi__zreceive(a, stbi__zlength_extra[z]);
         z = stbi__zhuffman_decode(a, &a->z_distance);
         if (z < 0 || z >= 30) return stbi__err("bad huffman code","Corrupt PNG"); // per DEFLATE, distance codes 30 and 31 must not appear in compressed data
         dist = stbi__zdist_base[z];
         if (stbi__zdist_extra[z]) dist += stbi__zreceive(a, stbi__zdist_extra[z]);
         if (zout < dist) return stbi__err("bad dist","Corrupt PNG");
         if (len > o->zout_len - zout) {
            o->zout = zout;
            if (!stbi__zexpand(o, len)) return 0;
            zout = o->zout;
         }
         out = o->zout_start;
         if (!out) return stbi__err("outofmem", "Out of memory");
         if (len > 0) {
            _Slice(char, to, out, zout, len);
            _Slice(char, from, out, zout - dist, len);
            int i;
            if (dist == 1) { // run of one byte; common in images.
               char v = from[0];
               for (i = 0; i < len; ++i) to[i] = v;
            } else {
               // (overlapping when dist < len: byte by byte, as stb_image does)
               for (i = 0; i < len; ++i) to[i] = from[i];
            }
            zout += len;
         }
      }
   }
}

static int stbi__compute_huffman_codes(stbi__zbuf *a)
{
   static const stbi_uc length_dezigzag[19] = { 16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15 };
   stbi__zhuffman z_codelength;
   stbi__zlengths lencodes = {{0}};
   stbi__zlengths codelength_sizes = {{0}};
   int i,n;

   int hlit  = (stbi__zreceive(a,5) & 31) + 257;
   int hdist = (stbi__zreceive(a,5) & 31) + 1;
   int hclen = (stbi__zreceive(a,4) & 15) + 4;
   int ntot  = hlit + hdist;

   for (i=0; i < hclen; ++i) {
      int s = stbi__zreceive(a,3) & 7;
      codelength_sizes.len[length_dezigzag[i]] = (stbi_uc) s;
   }
   if (!stbi__zbuild_huffman(&z_codelength, &codelength_sizes, 0, 19)) return 0;

   n = 0;
   while (n < ntot) {
      _Invariant(0 <= n);
      int c = stbi__zhuffman_decode(a, &z_codelength);
      if (c < 0 || c >= 19) return stbi__err("bad codelengths", "Corrupt PNG");
      if (c < 16)
         lencodes.len[n++] = (stbi_uc) c;
      else {
         stbi_uc fill = 0;
         if (c == 16) {
            c = (stbi__zreceive(a,2) & 3)+3;
            if (n == 0) return stbi__err("bad codelengths", "Corrupt PNG");
            fill = lencodes.len[n-1];
         } else if (c == 17) {
            c = (stbi__zreceive(a,3) & 7)+3;
         } else if (c == 18) {
            c = (stbi__zreceive(a,7) & 127)+11;
         } else {
            return stbi__err("bad codelengths", "Corrupt PNG");
         }
         if (ntot - n < c) return stbi__err("bad codelengths", "Corrupt PNG");
         int end = n + c;
         for (int k = n; k < end; ++k)
            lencodes.len[k] = fill;
         n = end;
      }
   }
   if (n != ntot) return stbi__err("bad codelengths","Corrupt PNG");
   if (!stbi__zbuild_huffman(&a->z_length, &lencodes, 0, hlit)) return 0;
   if (!stbi__zbuild_huffman(&a->z_distance, &lencodes, hlit, ntot)) return 0;
   return 1;
}

static int stbi__parse_uncompressed_block(stbi__zbuf *a, stbi__zout *o)
{
   stbi_uc header[4];
   int len,nlen,k,end;
   char *_Nullable out;
   const stbi_uc *in; // (Safe C port: the block's bytes)
   if (a->num_bits & 7)
      stbi__zreceive(a, a->num_bits & 7); // discard
   // drain the bit-packed data into header
   k = 0;
   while (a->num_bits > 0) {
      header[k++] = (stbi_uc) (a->code_buffer & 255); // suppress MSVC run-time check
      a->code_buffer >>= 8;
      a->num_bits -= 8;
   }
   if (a->num_bits < 0) return stbi__err("zlib corrupt","Corrupt PNG");
   // now fill header the normal way
   while (k < 4)
      header[k++] = stbi__zget8(a);
   len  = header[1] * 256 + header[0];
   nlen = header[3] * 256 + header[2];
   if (nlen != (len ^ 0xffff)) return stbi__err("zlib corrupt","Corrupt PNG");
   if (len > a->zbuffer_len - a->zpos) return stbi__err("read past buffer","Corrupt PNG");
   in = a->zbuffer + a->zpos;
   a->zpos += len;
   if (len > o->zout_len - o->zout)
      if (!stbi__zexpand(o, len)) return 0;
   out = o->zout_start;
   end = o->zout + len;
   if (len) {
      if (!out) return stbi__err("outofmem", "Out of memory");
      memcpy(out + o->zout, in, len);
   }
   o->zout = end;
   return 1;
}

static int stbi__parse_zlib_header(stbi__zbuf *a)
{
   int cmf   = stbi__zget8(a);
   int cm    = cmf & 15;
   /* int cinfo = cmf >> 4; */
   int flg   = stbi__zget8(a);
   if (stbi__zeof(a)) return stbi__err("bad zlib header","Corrupt PNG"); // zlib spec
   if ((cmf*256+flg) % 31 != 0) return stbi__err("bad zlib header","Corrupt PNG"); // zlib spec
   if (flg & 32) return stbi__err("no preset dict","Corrupt PNG"); // preset dictionary not allowed in png
   if (cm != 8) return stbi__err("bad compression","Corrupt PNG"); // DEFLATE required for png
   // window = 1 << (8 + cinfo)... but who cares, we fully buffer output
   return 1;
}

static const stbi__zlengths stbi__zdefault_length =
{{
   8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8, 8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,
   8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8, 8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,
   8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8, 8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,
   8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8, 8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,
   8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8, 9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,
   9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9, 9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,
   9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9, 9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,
   9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9, 9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,
   7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7, 7,7,7,7,7,7,7,7,8,8,8,8,8,8,8,8
}};
static const stbi__zlengths stbi__zdefault_distance =
{{
   5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5
}};
/*
Init algorithm:
{
   int i;   // use <= to match clearly with spec
   for (i=0; i <= 143; ++i)     stbi__zdefault_length[i]   = 8;
   for (   ; i <= 255; ++i)     stbi__zdefault_length[i]   = 9;
   for (   ; i <= 279; ++i)     stbi__zdefault_length[i]   = 7;
   for (   ; i <= 287; ++i)     stbi__zdefault_length[i]   = 8;

   for (i=0; i <=  31; ++i)     stbi__zdefault_distance[i] = 5;
}
*/

static int stbi__parse_zlib(stbi__zbuf *a, stbi__zout *o, int parse_header)
{
   int final, type;
   if (parse_header)
      if (!stbi__parse_zlib_header(a)) return 0;
   a->num_bits = 0;
   a->code_buffer = 0;
   a->hit_zeof_once = 0;
   do {
      final = stbi__zreceive(a,1);
      type = stbi__zreceive(a,2);
      if (type == 0) {
         if (!stbi__parse_uncompressed_block(a, o)) return 0;
      } else if (type == 3) {
         return 0;
      } else {
         if (type == 1) {
            // use fixed code lengths
            if (!stbi__zbuild_huffman(&a->z_length  , &stbi__zdefault_length  , 0, STBI__ZNSYMS)) return 0;
            if (!stbi__zbuild_huffman(&a->z_distance, &stbi__zdefault_distance, 0, 32)) return 0;
         } else {
            if (!stbi__compute_huffman_codes(a)) return 0;
         }
         if (!stbi__parse_huffman_block(a, o)) return 0;
      }
   } while (!final);
   return 1;
}

// Safe C port: stbi__do_zlib, with the output always a buffer this owns
// (initial_size bytes, grown as needed); returns it, and its length in *outlen
static char *_Owned _Nullable __sized_by_or_null(*outlen) stbi__zlib_decode_owned(const stbi_uc *__counted_by(len) buffer, int len, int initial_size, int *outlen, int parse_header)
{
   stbi__zbuf a = { buffer, len, 0 };
   if (initial_size < 0) return NULL; // (Safe C port: malloc would refuse it)
   stbi__zout o = {0};
   char *_Owned _Nullable __indexable p = stbi__malloc(initial_size);
   if (p == NULL) return NULL;
   o.zout_start = p;
   o.zout_len = initial_size;
   o.zout = 0;
   o.z_expandable = 1;
   // (Safe C port: zout is never past zout_len)
   if (stbi__parse_zlib(&a, &o, parse_header) && o.zout <= o.zout_len) {
      p = _Take(o.zout_start);
      *outlen = o.zout;
      return p;
   } else {
      STBI_FREE(_Take(o.zout_start));
      return NULL;
   }
}

STBIDEF char *_Owned _Nullable __unsafe_indexable stbi_zlib_decode_malloc_guesssize(const char *__counted_by(len) buffer, int len, int initial_size, int *_Nullable outlen)
{
   int n = 0;
   char *_Owned _Nullable __indexable p = stbi__zlib_decode_owned((const stbi_uc *) buffer, len, initial_size, &n, 1);
   if (p && outlen) *outlen = n;
   return p;
}

STBIDEF char *_Owned _Nullable __unsafe_indexable stbi_zlib_decode_malloc(char const *__counted_by(len) buffer, int len, int *_Nullable outlen)
{
   return stbi_zlib_decode_malloc_guesssize(buffer, len, 16384, outlen);
}

STBIDEF char *_Owned _Nullable __unsafe_indexable stbi_zlib_decode_malloc_guesssize_headerflag(const char *__counted_by(len) buffer, int len, int initial_size, int *_Nullable outlen, int parse_header)
{
   int n = 0;
   char *_Owned _Nullable __indexable p = stbi__zlib_decode_owned((const stbi_uc *) buffer, len, initial_size, &n, parse_header);
   if (p && outlen) *outlen = n;
   return p;
}

STBIDEF char *_Owned _Nullable __unsafe_indexable stbi_zlib_decode_noheader_malloc(char const *__counted_by(len) buffer, int len, int *_Nullable outlen)
{
   int n = 0;
   char *_Owned _Nullable __indexable p = stbi__zlib_decode_owned((const stbi_uc *) buffer, len, 16384, &n, 0);
   if (p && outlen) *outlen = n;
   return p;
}
#endif


// public domain "baseline" PNG decoder   v0.10  Sean Barrett 2006-11-18
//    simple implementation
//      - only 8-bit samples
//      - no CRC checking
//      - allocates lots of intermediate memory
//        - avoids problem of streaming data between subsystems
//        - avoids explicit window management
//    performance
//      - uses stb_zlib, a PD zlib implementation with fast huffman decoding

#ifndef STBI_NO_PNG
typedef struct
{
   stbi__uint32 length;
   stbi__uint32 type;
} stbi__pngchunk;

static stbi__pngchunk stbi__get_chunk_header(stbi__context *s) _Writes(s)
{
   stbi__pngchunk c;
   c.length = stbi__get32be(s);
   c.type   = stbi__get32be(s);
   return c;
}

static int stbi__check_png_header(stbi__context *s) _Writes(s, &stbi__g_failure)
{
   static const stbi_uc png_sig[8] = { 137,80,78,71,13,10,26,10 };
   int i;
   for (i=0; i < 8; ++i)
      if (stbi__get8(s) != png_sig[i]) return stbi__err("bad png sig","Not a PNG");
   return 1;
}

// Safe C port: the context is passed beside it (it borrows the caller's
// buffer), and the decompressed data is a local of stbi__parse_png_file
// (it is read while out is written)
// (idata carries its count, not its bounds: the ownership checker loses the
// _Take of one of two __indexable owner fields of a struct; PORT.md)
typedef struct
{
   stbi_uc *_Owned _Nullable __counted_by_or_null(idata_len) idata;
   int idata_len;
   stbi_uc *_Owned _Nullable __indexable out;
   int depth;
   int is_iphone;
} _Invariant(idata_len >= 0) stbi__png;


enum {
   STBI__F_none=0,
   STBI__F_sub=1,
   STBI__F_up=2,
   STBI__F_avg=3,
   STBI__F_paeth=4,
   // synthetic filter used for first scanline to avoid needing a dummy row of 0s
   STBI__F_avg_first
};

static const stbi_uc first_row_filter[5] =
{
   STBI__F_none,
   STBI__F_sub,
   STBI__F_none,
   STBI__F_avg_first,
   STBI__F_sub // Paeth with b=c=0 turns out to be equivalent to sub
};

static int stbi__paeth(int a, int b, int c)
{
   // This formulation looks very different from the reference in the PNG spec, but is
   // actually equivalent and has favorable data dependencies and admits straightforward
   // generation of branch-free code, which helps performance significantly.
   int thresh = c*3 - (a + b);
   int lo = a < b ? a : b;
   int hi = a < b ? b : a;
   int t0 = (hi <= thresh) ? lo : c;
   int t1 = (thresh <= lo) ? hi : t0;
   return t1;
}

static const stbi_uc stbi__depth_scale_table[9] = { 0, 0xff, 0x55, 0, 0x11, 0,0,0, 0x01 };

// adds an extra all-255 alpha channel
// dest == src is legal
// img_n must be 1 or 3
static void stbi__create_png_alpha_expand8(stbi_uc *__counted_by(x * (img_n + 1)) dest, const stbi_uc *__counted_by(x * img_n) src, stbi__uint32 x, int img_n)
   _Pre(x <= STBI_MAX_DIMENSIONS && 0 <= img_n && img_n <= 3)
{
   int i;
   // must process data backwards since we allow dest==src
   if (img_n == 1) {
      for (i=x-1; i >= 0; --i) {
         dest[i*2+1] = 255;
         dest[i*2+0] = src[i];
      }
   } else {
      STBI_ASSERT(img_n == 3);
      for (i=x-1; i >= 0; --i) {
         dest[i*4+3] = 255;
         dest[i*4+2] = src[i*3+2];
         dest[i*4+1] = src[i*3+1];
         dest[i*4+0] = src[i*3+0];
      }
   }
}

// Safe C port: gives a->out a new buffer, freeing the one it had
static void stbi__png_set_out(stbi__png *a, stbi_uc *_Owned _Nullable __indexable p)
{
   STBI_FREE(_Take(a->out));
   a->out = p;
}

// create the png data from post-deflated data
static int stbi__create_png_image_raw(stbi__context *s, stbi__png *a, const stbi_uc *__counted_by(raw_len) data, stbi__uint32 raw_len, int out_n, stbi__uint32 x, stbi__uint32 y, int depth, int color)
{
   int bytes = (depth == 16 ? 2 : 1);
   stbi__uint32 i,j,stride;
   stbi__uint32 img_len, img_width_bytes;
   stbi_uc *_Owned _Nullable __indexable filter_buf;
   stbi_uc *_Nullable out;
   int all_ok = 1;
   int k;
   int img_n = s->img_n; // copy it into a local for later

   int filter_bytes = img_n*bytes;

   STBI_ASSERT(out_n == s->img_n || out_n == s->img_n+1);
   // (Safe C port: the ranges the row sizes below rest on)
   if (out_n < 1 || out_n > 4 || depth < 1 || depth > 16) return stbi__err("bad format", "Corrupt PNG");
   if (x < 1 || x > STBI_MAX_DIMENSIONS || y < 1 || y > STBI_MAX_DIMENSIONS) return stbi__err("too large", "Corrupt PNG");
   stride = x*out_n*bytes;
   STBI_FREE(_Take(a->out));
   a->out = stbi__malloc_mad3(x, y, out_n*bytes, 0); // extra bytes to write off the end into
   out = a->out;
   if (!out) return stbi__err("outofmem", "Out of memory");

   // note: error exits here don't need to clean up a->out individually,
   // stbi__do_png always does on error.
   if (!stbi__mad3sizes_valid(img_n, x, depth, 7)) return stbi__err("too large", "Corrupt PNG");
   if (depth < 8) {
      // Filtering for low-bit-depth images
      filter_bytes = 1;
      img_width_bytes = (((img_n * x * depth) + 7) >> 3);
   } else {
      img_width_bytes = x * filter_bytes;
   }
   // (Safe C port: never; a row holds a pixel and fits in the output row)
   if ((stbi__uint32) filter_bytes > img_width_bytes || img_width_bytes > stride) return stbi__err("too large", "Corrupt PNG");
   if (!stbi__mad2sizes_valid(img_width_bytes, y, img_width_bytes)) return stbi__err("too large", "Corrupt PNG");
   img_len = (img_width_bytes + 1) * y;

   // we used to check for exact match between raw_len and img_len on non-interlaced PNGs,
   // but issue #276 reported a PNG in the wild that had extra data at the end (all zeros),
   // so just check for raw_len < img_len always.
   if (raw_len < img_len) return stbi__err("not enough pixels","Corrupt PNG");

   // Allocate two scan lines worth of filter workspace buffer.
   filter_buf = stbi__malloc_mad2(img_width_bytes, 2, 0);
   if (!filter_buf) return stbi__err("outofmem", "Out of memory");

   for (j=0; j < y; ++j) {
      // cur/prior filter buffers alternate
      stbi_uc *__indexable cur = filter_buf + (j & 1)*img_width_bytes;
      stbi_uc *__indexable prior = filter_buf + (~j & 1)*img_width_bytes;
      stbi_uc *__indexable dest = out + stride*j;
      const stbi_uc *__indexable raw = data + (img_width_bytes + 1)*j; // (Safe C port: from the row number, not stepped row by row)
      int nk = img_width_bytes;
      int filter = *raw++;

      // check filter type
      if (filter > 4) {
         all_ok = stbi__err("invalid filter","Corrupt PNG");
         break;
      }

      // if first row, use special filter that doesn't sample previous row
      if (j == 0) filter = first_row_filter[filter];

      // perform actual filtering
      switch (filter) {
      case STBI__F_none:
         memcpy(cur, raw, nk);
         break;
      case STBI__F_sub:
         memcpy(cur, raw, filter_bytes);
         for (k = filter_bytes; k < nk; ++k)
            cur[k] = STBI__BYTECAST(raw[k] + cur[k-filter_bytes]);
         break;
      case STBI__F_up:
         for (k = 0; k < nk; ++k)
            cur[k] = STBI__BYTECAST(raw[k] + prior[k]);
         break;
      case STBI__F_avg:
         for (k = 0; k < filter_bytes; ++k)
            cur[k] = STBI__BYTECAST(raw[k] + (prior[k]>>1));
         for (k = filter_bytes; k < nk; ++k)
            cur[k] = STBI__BYTECAST(raw[k] + ((prior[k] + cur[k-filter_bytes])>>1));
         break;
      case STBI__F_paeth:
         for (k = 0; k < filter_bytes; ++k)
            cur[k] = STBI__BYTECAST(raw[k] + prior[k]); // prior[k] == stbi__paeth(0,prior[k],0)
         for (k = filter_bytes; k < nk; ++k)
            cur[k] = STBI__BYTECAST(raw[k] + stbi__paeth(cur[k-filter_bytes], prior[k], prior[k-filter_bytes]));
         break;
      case STBI__F_avg_first:
         memcpy(cur, raw, filter_bytes);
         for (k = filter_bytes; k < nk; ++k)
            cur[k] = STBI__BYTECAST(raw[k] + (cur[k-filter_bytes] >> 1));
         break;
      }

      // expand decoded bits in cur to dest, also adding an extra alpha channel if desired
      if (depth < 8) {
         stbi_uc scale = (color == 0) ? stbi__depth_scale_table[depth] : 1; // scale grayscale values to 0..255 range
         stbi_uc *__indexable in = cur;
         stbi_uc *__indexable out = dest;
         stbi_uc inb = 0;
         stbi__uint32 nsmp = x*img_n;

         // expand bits to bytes first
         if (depth == 4) {
            for (i=0; i < nsmp; ++i) {
               if ((i & 1) == 0) inb = *in++;
               *out++ = scale * (inb >> 4);
               inb <<= 4;
            }
         } else if (depth == 2) {
            for (i=0; i < nsmp; ++i) {
               if ((i & 3) == 0) inb = *in++;
               *out++ = scale * (inb >> 6);
               inb <<= 2;
            }
         } else {
            STBI_ASSERT(depth == 1);
            for (i=0; i < nsmp; ++i) {
               if ((i & 7) == 0) inb = *in++;
               *out++ = scale * (inb >> 7);
               inb <<= 1;
            }
         }

         // insert alpha=255 values if desired
         if (img_n != out_n)
            stbi__create_png_alpha_expand8(dest, dest, x, img_n);
      } else if (depth == 8) {
         if (img_n == out_n)
            memcpy(dest, cur, img_width_bytes);
         else
            stbi__create_png_alpha_expand8(dest, cur, x, img_n);
      } else if (depth == 16) {
         // convert the image data from big-endian to platform-native
         // (Safe C port: dest16 counts samples into dest; see stbi__put16n)
         int dest16 = 0;
         stbi__uint32 nsmp = img_width_bytes/2;

         if (img_n == out_n) {
            for (i = 0; i < nsmp; ++i, ++dest16, cur += 2)
               stbi__put16n(dest, dest16, (cur[0] << 8) | cur[1]);
         } else {
            STBI_ASSERT(img_n+1 == out_n);
            if (img_n == 1) {
               for (i = 0; i < nsmp; ++i, dest16 += 2, cur += 2) {
                  stbi__put16n(dest, dest16+0, (cur[0] << 8) | cur[1]);
                  stbi__put16n(dest, dest16+1, 0xffff);
               }
            } else {
               STBI_ASSERT(img_n == 3);
               for (i = 0; i < nsmp/3; ++i, dest16 += 4, cur += 6) {
                  stbi__put16n(dest, dest16+0, (cur[0] << 8) | cur[1]);
                  stbi__put16n(dest, dest16+1, (cur[2] << 8) | cur[3]);
                  stbi__put16n(dest, dest16+2, (cur[4] << 8) | cur[5]);
                  stbi__put16n(dest, dest16+3, 0xffff);
               }
            }
         }
      }
   }

   STBI_FREE(filter_buf);
   if (!all_ok) return 0;

   return 1;
}

static int stbi__create_png_image(stbi__context *s, stbi__png *a, const stbi_uc *__counted_by(image_data_len) image_data, stbi__uint32 image_data_len, int out_n, int depth, int color, int interlaced)
{
   int bytes = (depth == 16 ? 2 : 1);
   int out_bytes = out_n * bytes;
   stbi_uc *_Owned _Nullable __indexable final;
   int p;
   if (!interlaced)
      return stbi__create_png_image_raw(s, a, image_data, image_data_len, out_n, s->img_x, s->img_y, depth, color);

   // de-interlacing
   final = stbi__malloc_mad3(s->img_x, s->img_y, out_bytes, 0);
   if (!final) return stbi__err("outofmem", "Out of memory");
   for (p=0; p < 7; ++p) {
      int xorig[] = { 0,4,0,2,0,1,0 };
      int yorig[] = { 0,0,4,0,2,0,1 };
      int xspc[]  = { 8,8,4,4,2,2,1 };
      int yspc[]  = { 8,8,8,4,4,2,2 };
      int i,j,x,y;
      // pass1_x[4] = 0, pass1_x[5] = 1, pass1_x[12] = 1
      x = (s->img_x - xorig[p] + xspc[p]-1) / xspc[p];
      y = (s->img_y - yorig[p] + yspc[p]-1) / yspc[p];
      if (x && y) {
         stbi__uint32 img_len = ((((s->img_n * x * depth) + 7) >> 3) + 1) * y;
         stbi_uc *_Nullable pass;
         if (!stbi__create_png_image_raw(s, a, image_data, image_data_len, out_n, x, y, depth, color)) {
            STBI_FREE(final);
            return 0;
         }
         pass = a->out;
         if (!pass) { STBI_FREE(final); return 0; } // (never: made by stbi__create_png_image_raw)
         for (j=0; j < y; ++j) {
            for (i=0; i < x; ++i) {
               int out_y = j*yspc[p]+yorig[p];
               int out_x = i*xspc[p]+xorig[p];
               memcpy(final + out_y*s->img_x*out_bytes + out_x*out_bytes,
                      pass + (j*x+i)*out_bytes, out_bytes);
            }
         }
         stbi__png_set_out(a, NULL);
         // (Safe C port: never; stbi__create_png_image_raw read img_len bytes)
         if (image_data_len < img_len) { STBI_FREE(final); return stbi__err("not enough pixels", "Corrupt PNG"); }
         image_data += img_len;
         image_data_len -= img_len;
      }
   }
   stbi__png_set_out(a, final);

   return 1;
}

static int stbi__compute_transparency(stbi__context *s, stbi__png *z, const stbi_uc *__counted_by(3) tc, int out_n)
{
   stbi__uint32 i, pixel_count = s->img_x * s->img_y;
   stbi_uc *_Nullable out = z->out;
   stbi_uc *__indexable p;
   if (!out) return 0; // (Safe C port: never; the image is made)
   p = out;

   // compute color-based transparency, assuming we've
   // already got 255 as the alpha value in the output
   STBI_ASSERT(out_n == 2 || out_n == 4);

   if (out_n == 2) {
      for (i=0; i < pixel_count; ++i) {
         p[1] = (p[0] == tc[0] ? 0 : 255);
         p += 2;
      }
   } else {
      for (i=0; i < pixel_count; ++i) {
         if (p[0] == tc[0] && p[1] == tc[1] && p[2] == tc[2])
            p[3] = 0;
         p += 4;
      }
   }
   return 1;
}

static int stbi__compute_transparency16(stbi__context *s, stbi__png *z, const stbi__uint16 *__counted_by(3) tc, int out_n)
{
   stbi__uint32 i, pixel_count = s->img_x * s->img_y;
   stbi_uc *_Nullable out = z->out;
   int p = 0; // (Safe C port: a sample index into out; see stbi__get16n)
   if (!out) return 0; // (Safe C port: never; the image is made)

   // compute color-based transparency, assuming we've
   // already got 65535 as the alpha value in the output
   STBI_ASSERT(out_n == 2 || out_n == 4);

   if (out_n == 2) {
      for (i = 0; i < pixel_count; ++i) {
         stbi__put16n(out, p+1, stbi__get16n(out, p) == tc[0] ? 0 : 65535);
         p += 2;
      }
   } else {
      for (i = 0; i < pixel_count; ++i) {
         if (stbi__get16n(out, p) == tc[0] && stbi__get16n(out, p+1) == tc[1] && stbi__get16n(out, p+2) == tc[2])
            stbi__put16n(out, p+3, 0);
         p += 4;
      }
   }
   return 1;
}

static int stbi__expand_png_palette(stbi__context *s, stbi__png *a, const stbi_uc *__counted_by(1024) palette, int len, int pal_img_n)
   _Pre(3 <= pal_img_n && pal_img_n <= 4)
{
   stbi__uint32 i, pixel_count = s->img_x * s->img_y;
   stbi_uc *_Owned _Nullable __indexable temp_out;
   stbi_uc *__indexable p;
   stbi_uc *_Nullable orig = a->out;
   if (!orig) return 0; // (Safe C port: never; the image is made)

   temp_out = stbi__malloc_mad2(pixel_count, pal_img_n, 0);
   if (temp_out == NULL) return stbi__err("outofmem", "Out of memory");

   // between here and free(out) below, exitting would leak
   p = temp_out;

   if (pal_img_n == 3) {
      for (i=0; i < pixel_count; ++i) {
         int n = orig[i]*4;
         p[0] = palette[n  ];
         p[1] = palette[n+1];
         p[2] = palette[n+2];
         p += 3;
      }
   } else {
      for (i=0; i < pixel_count; ++i) {
         int n = orig[i]*4;
         p[0] = palette[n  ];
         p[1] = palette[n+1];
         p[2] = palette[n+2];
         p[3] = palette[n+3];
         p += 4;
      }
   }
   stbi__png_set_out(a, temp_out);

   STBI_NOTUSED(len);

   return 1;
}

// Safe C port: _Atomic, as stbi__vertically_flip_on_load_global
static _Atomic int stbi__unpremultiply_on_load_global = 0;
static _Atomic int stbi__de_iphone_flag_global = 0;

STBIDEF void stbi_set_unpremultiply_on_load(int flag_true_if_should_unpremultiply)
{
   stbi__unpremultiply_on_load_global = flag_true_if_should_unpremultiply;
}

STBIDEF void stbi_convert_iphone_png_to_rgb(int flag_true_if_should_convert)
{
   stbi__de_iphone_flag_global = flag_true_if_should_convert;
}

#ifndef STBI_THREAD_LOCAL
#define stbi__unpremultiply_on_load  stbi__unpremultiply_on_load_global
#define stbi__de_iphone_flag  stbi__de_iphone_flag_global
#else
static STBI_THREAD_LOCAL int stbi__unpremultiply_on_load_local, stbi__unpremultiply_on_load_set;
static STBI_THREAD_LOCAL int stbi__de_iphone_flag_local, stbi__de_iphone_flag_set;

STBIDEF void stbi_set_unpremultiply_on_load_thread(int flag_true_if_should_unpremultiply)
{
   stbi__unpremultiply_on_load_local = flag_true_if_should_unpremultiply;
   stbi__unpremultiply_on_load_set = 1;
}

STBIDEF void stbi_convert_iphone_png_to_rgb_thread(int flag_true_if_should_convert)
{
   stbi__de_iphone_flag_local = flag_true_if_should_convert;
   stbi__de_iphone_flag_set = 1;
}

#define stbi__unpremultiply_on_load  (stbi__unpremultiply_on_load_set           \
                                       ? stbi__unpremultiply_on_load_local      \
                                       : stbi__unpremultiply_on_load_global)
#define stbi__de_iphone_flag  (stbi__de_iphone_flag_set                         \
                                ? stbi__de_iphone_flag_local                    \
                                : stbi__de_iphone_flag_global)
#endif // STBI_THREAD_LOCAL

static void stbi__de_iphone(stbi__context *s, stbi__png *z)
{
   stbi__uint32 i, pixel_count = s->img_x * s->img_y;
   stbi_uc *_Nullable out = z->out;
   stbi_uc *__indexable p;
   if (!out) return; // (Safe C port: never; the image is made)
   p = out;

   if (s->img_out_n == 3) {  // convert bgr to rgb
      for (i=0; i < pixel_count; ++i) {
         stbi_uc t = p[0];
         p[0] = p[2];
         p[2] = t;
         p += 3;
      }
   } else {
      STBI_ASSERT(s->img_out_n == 4);
      if (stbi__unpremultiply_on_load) {
         // convert bgr to rgb and unpremultiply
         for (i=0; i < pixel_count; ++i) {
            stbi_uc a = p[3];
            stbi_uc t = p[0];
            if (a) {
               stbi_uc half = a / 2;
               p[0] = (p[2] * 255 + half) / a;
               p[1] = (p[1] * 255 + half) / a;
               p[2] = ( t   * 255 + half) / a;
            } else {
               p[0] = p[2];
               p[2] = t;
            }
            p += 4;
         }
      } else {
         // convert bgr to rgb
         for (i=0; i < pixel_count; ++i) {
            stbi_uc t = p[0];
            p[0] = p[2];
            p[2] = t;
            p += 4;
         }
      }
   }
}

#define STBI__PNG_TYPE(a,b,c,d)  (((unsigned) (a) << 24) + ((unsigned) (b) << 16) + ((unsigned) (c) << 8) + (unsigned) (d))

static int stbi__parse_png_file(stbi__context *s, stbi__png *z, int scan, int req_comp)
   _Pre(z->idata_len == 0)
   _Pre(0 <= req_comp && req_comp <= 4)
{
   stbi_uc palette[1024], pal_img_n=0;
   stbi_uc has_trans=0, tc[3]={0,0,0};
   stbi__uint16 tc16[3];
   stbi__uint32 ioff=0, idata_limit=0, i, pal_len=0;
   int first=1,k,interlace=0, color=0;

   // (Safe C port: idata and out start null; the callers make z so)
   z->is_iphone = 0;

   if (!stbi__check_png_header(s)) return 0;

   if (scan == STBI__SCAN_type) return 1;

   for (;;) {
      _Invariant(ioff <= idata_limit && idata_limit <= 2147483647 && z->idata_len == idata_limit);
      stbi__pngchunk c = stbi__get_chunk_header(s);
      switch (c.type) {
         case STBI__PNG_TYPE('C','g','B','I'):
            z->is_iphone = 1;
            stbi__skip(s, c.length);
            break;
         case STBI__PNG_TYPE('I','H','D','R'): {
            int comp,filter;
            stbi__uint32 x,y;
            if (!first) return stbi__err("multiple IHDR","Corrupt PNG");
            first = 0;
            if (c.length != 13) return stbi__err("bad IHDR len","Corrupt PNG");
            x = stbi__get32be(s);
            y = stbi__get32be(s);
            if (y > STBI_MAX_DIMENSIONS) return stbi__err("too large","Very large image (corrupt?)");
            if (x > STBI_MAX_DIMENSIONS) return stbi__err("too large","Very large image (corrupt?)");
            s->img_x = x;
            s->img_y = y;
            z->depth = stbi__get8(s);  if (z->depth != 1 && z->depth != 2 && z->depth != 4 && z->depth != 8 && z->depth != 16)  return stbi__err("1/2/4/8/16-bit only","PNG not supported: 1/2/4/8/16-bit only");
            color = stbi__get8(s);  if (color > 6)         return stbi__err("bad ctype","Corrupt PNG");
            if (color == 3 && z->depth == 16)                  return stbi__err("bad ctype","Corrupt PNG");
            if (color == 3) pal_img_n = 3; else if (color & 1) return stbi__err("bad ctype","Corrupt PNG");
            if (z->depth < 8 && color != 0 && color != 3) return stbi__err("bad ctype","Corrupt PNG");
            comp  = stbi__get8(s);  if (comp) return stbi__err("bad comp method","Corrupt PNG");
            filter= stbi__get8(s);  if (filter) return stbi__err("bad filter method","Corrupt PNG");
            interlace = stbi__get8(s); if (interlace>1) return stbi__err("bad interlace method","Corrupt PNG");
            if (!s->img_x || !s->img_y) return stbi__err("0-pixel image","Corrupt PNG");
            if (!pal_img_n) {
               s->img_n = (color & 2 ? 3 : 1) + (color & 4 ? 1 : 0);
               if ((1 << 30) / s->img_x / s->img_n < s->img_y) return stbi__err("too large", "Image too large to decode");
            } else {
               // if paletted, then pal_n is our final components, and
               // img_n is # components to decompress/filter.
               s->img_n = 1;
               if ((1 << 30) / s->img_x / 4 < s->img_y) return stbi__err("too large","Corrupt PNG");
               memset(palette, 0, sizeof(palette));
            }
            // even with SCAN_header, have to scan to see if we have a tRNS
            break;
         }

         case STBI__PNG_TYPE('P','L','T','E'):  {
            if (first) return stbi__err("first not IHDR", "Corrupt PNG");
            if (c.length > 256*3) return stbi__err("invalid PLTE","Corrupt PNG");
            pal_len = c.length / 3;
            if (pal_len * 3 != c.length) return stbi__err("invalid PLTE","Corrupt PNG");
            for (i=0; i < pal_len; ++i) {
               palette[i*4+0] = stbi__get8(s);
               palette[i*4+1] = stbi__get8(s);
               palette[i*4+2] = stbi__get8(s);
               palette[i*4+3] = 255;
            }
            break;
         }

         case STBI__PNG_TYPE('t','R','N','S'): {
            if (first) return stbi__err("first not IHDR", "Corrupt PNG");
            if (z->idata) return stbi__err("tRNS after IDAT","Corrupt PNG");
            if (pal_img_n) {
               if (scan == STBI__SCAN_header) { s->img_n = 4; return 1; }
               if (pal_len == 0) return stbi__err("tRNS before PLTE","Corrupt PNG");
               if (c.length > pal_len) return stbi__err("bad tRNS len","Corrupt PNG");
               pal_img_n = 4;
               for (i=0; i < c.length; ++i)
                  palette[i*4+3] = stbi__get8(s);
            } else {
               if (!(s->img_n & 1) || s->img_n > 3) return stbi__err("tRNS with alpha","Corrupt PNG");
               if (c.length != (stbi__uint32) s->img_n*2) return stbi__err("bad tRNS len","Corrupt PNG");
               has_trans = 1;
               // non-paletted with tRNS = constant alpha. if header-scanning, we can stop now.
               if (scan == STBI__SCAN_header) { ++s->img_n; return 1; }
               if (z->depth == 16) {
                  for (k = 0; k < s->img_n && k < 3; ++k) // extra loop test to suppress false GCC warning
                     tc16[k] = (stbi__uint16)stbi__get16be(s); // copy the values as-is
               } else {
                  for (k = 0; k < s->img_n && k < 3; ++k)
                     tc[k] = (stbi_uc)(stbi__get16be(s) & 255) * stbi__depth_scale_table[z->depth]; // non 8-bit images will be larger
               }
            }
            break;
         }

         case STBI__PNG_TYPE('I','D','A','T'): {
            stbi_uc *_Nullable idata;
            if (first) return stbi__err("first not IHDR", "Corrupt PNG");
            if (pal_img_n && !pal_len) return stbi__err("no PLTE","Corrupt PNG");
            if (scan == STBI__SCAN_header) {
               // header scan definitely stops at first IDAT
               if (pal_img_n)
                  s->img_n = pal_img_n == 3 ? 3 : 4;
               return 1;
            }
            if (c.length > (1u << 30)) return stbi__err("IDAT size limit", "IDAT section larger than 2^30 bytes");
            if (!stbi__addsizes_valid(ioff, c.length)) return 0;
            if (ioff + c.length > idata_limit) {
               stbi__uint32 idata_limit_old = idata_limit;
               stbi_uc *_Owned _Nullable __indexable p;
               stbi_uc *_Owned _Nullable __indexable old;
               if (idata_limit == 0) idata_limit = c.length > 4096 ? c.length : 4096;
               while (ioff + c.length > idata_limit) {
                  if (idata_limit > INT_MAX/2) return stbi__err("IDAT size limit", "Too much image data");
                  idata_limit *= 2;
               }
               old = _Take(z->idata);
               p = STBI_REALLOC_SIZED(old, idata_limit_old, idata_limit);
               if (p == NULL) { z->idata = _Take(old); z->idata_len = idata_limit_old; return stbi__err("outofmem", "Out of memory"); }
               z->idata = p;
               z->idata_len = idata_limit;
            }
            idata = z->idata;
            // (Safe C port: an empty IDAT before any data leaves idata null, and reads nothing)
            if (idata && !stbi__getn(s, idata+ioff,c.length)) return stbi__err("outofdata","Corrupt PNG");
            ioff += c.length;
            break;
         }

         case STBI__PNG_TYPE('I','E','N','D'): {
            stbi__uint32 raw_len, bpl;
            int expanded_len = 0;
            const stbi_uc *_Nullable idata = z->idata;
            char *_Owned _Nullable __indexable expanded;
            if (first) return stbi__err("first not IHDR", "Corrupt PNG");
            if (scan != STBI__SCAN_load) return 1;
            if (idata == NULL) return stbi__err("no IDAT","Corrupt PNG");
            // initial guess for decoded data size to avoid unnecessary reallocs
            bpl = (s->img_x * z->depth + 7) / 8; // bytes per line, per component
            raw_len = bpl * s->img_y * s->img_n /* pixels */ + s->img_y /* filter mode per row */;
            // (Safe C port: the decompressed data is a local, freed on every way out of here)
            expanded = stbi__zlib_decode_owned(idata, ioff, raw_len, &expanded_len, !z->is_iphone);
            if (expanded == NULL) return 0; // zlib should set error
            raw_len = expanded_len;
            STBI_FREE(_Take(z->idata)); z->idata = NULL; z->idata_len = 0;
            if ((req_comp == s->img_n+1 && req_comp != 3 && !pal_img_n) || has_trans)
               s->img_out_n = s->img_n+1;
            else
               s->img_out_n = s->img_n;
            if (!stbi__create_png_image(s, z, (const stbi_uc *) expanded, raw_len, s->img_out_n, z->depth, color, interlace)) { STBI_FREE(expanded); return 0; }
            if (has_trans) {
               if (z->depth == 16) {
                  if (!stbi__compute_transparency16(s, z, tc16, s->img_out_n)) { STBI_FREE(expanded); return 0; }
               } else {
                  if (!stbi__compute_transparency(s, z, tc, s->img_out_n)) { STBI_FREE(expanded); return 0; }
               }
            }
            if (z->is_iphone && stbi__de_iphone_flag && s->img_out_n > 2)
               stbi__de_iphone(s, z);
            if (pal_img_n) {
               // pal_img_n == 3 or 4
               s->img_n = pal_img_n == 3 ? 3 : 4; // record the actual colors we had
               s->img_out_n = req_comp >= 3 ? req_comp : pal_img_n == 3 ? 3 : 4;
               if (!stbi__expand_png_palette(s, z, palette, pal_len, s->img_out_n)) {
                  STBI_FREE(expanded);
                  return 0;
               }
            } else if (has_trans && s->img_n < 4) {
               // non-paletted image with tRNS -> source image has (constant) alpha
               // (Safe C port: img_n is 1 or 3 here)
               ++s->img_n;
            }
            STBI_FREE(expanded);
            // end of PNG chunk, read and skip CRC
            stbi__get32be(s);
            return 1;
         }

         default:
            // if critical, fail
            if (first) return stbi__err("first not IHDR", "Corrupt PNG");
            if ((c.type & (1 << 29)) == 0) {
               return stbi__err("PNG chunk not known", "PNG not supported: unknown PNG chunk type");
            }
            stbi__skip(s, c.length);
            break;
      }
      // end of PNG chunk, read and skip CRC
      stbi__get32be(s);
   }
}

// (Safe C port: leaves p's buffers freed, which its callers rely on)
static stbi_uc *_Owned _Nullable __indexable stbi__do_png(stbi__context *s, stbi__png *_Empties p, int *x, int *y, int *_Nullable n, int req_comp, stbi__result_info *ri)
   _Pre(p->idata_len == 0)
{
   stbi_uc *_Owned _Nullable __indexable result=NULL;
   if (req_comp < 0 || req_comp > 4) {
      STBI_FREE(_Take(p->idata)); p->idata = NULL; p->idata_len = 0;
      STBI_FREE(_Take(p->out));
      return stbi__errpuc("bad req_comp", "Internal error");
   }
   if (stbi__parse_png_file(s, p, STBI__SCAN_load, req_comp)) {
      int bad_depth = 0;
      if (p->depth <= 8)
         ri->bits_per_channel = 8;
      else if (p->depth == 16)
         ri->bits_per_channel = 16;
      else
         bad_depth = 1;
      if (!bad_depth) {
         result = _Take(p->out);
         if (req_comp && req_comp != s->img_out_n) {
            if (ri->bits_per_channel == 8)
               result = stbi__convert_format(result, s->img_out_n, req_comp, s->img_x, s->img_y);
            else
               result = stbi__convert_format16(result, s->img_out_n, req_comp, s->img_x, s->img_y);
            s->img_out_n = req_comp;
         }
         if (result != NULL) {
            *x = s->img_x;
            *y = s->img_y;
            if (n) *n = s->img_n;
         }
      } else
         stbi__err("bad bits_per_channel", "PNG not supported: unsupported color depth");
   }
   STBI_FREE(_Take(p->idata)); p->idata = NULL; p->idata_len = 0;
   STBI_FREE(_Take(p->out));

   return result;
}

static stbi_uc *_Owned _Nullable __indexable stbi__png_load(stbi__context *s, int *x, int *y, int *_Nullable comp, int req_comp, stbi__result_info *ri)
{
   stbi__png p = {0};
   p.idata = NULL; p.idata_len = 0;
   p.out = NULL;
   return stbi__do_png(s, &p, x,y,comp,req_comp, ri);
}

static int stbi__png_test(stbi__context *s)
{
   int r;
   r = stbi__check_png_header(s);
   stbi__rewind(s);
   return r;
}

static int stbi__png_info(stbi__context *s, stbi_info_res *res) 
{
   stbi__png p = {0};
   int r;
   p.idata = NULL; p.idata_len = 0;
   p.out = NULL;
   p.depth = 0;
   r = stbi__parse_png_file(s, &p, STBI__SCAN_header, 0);
   // (Safe C port: a header scan makes no buffers; freed to say so)
   STBI_FREE(_Take(p.idata));
   STBI_FREE(_Take(p.out));
   if (!r) {
      stbi__rewind( s );
      return 0;
   }
   res->type = STBI_type_png;
   res->x = s->img_x;
   res->y = s->img_y;
   res->comp = s->img_n;
   res->is_16_bit = p.depth == 16;
   res->is_iphone_png = p.is_iphone;
   return 1;
}
#endif

// Microsoft/Windows BMP image

#ifndef STBI_NO_BMP
static int stbi__bmp_test_raw(stbi__context *s)
{
   int r;
   int sz;
   if (stbi__get8(s) != 'B') return 0;
   if (stbi__get8(s) != 'M') return 0;
   stbi__get32le(s); // discard filesize
   stbi__get16le(s); // discard reserved
   stbi__get16le(s); // discard reserved
   stbi__get32le(s); // discard data offset
   sz = stbi__get32le(s);
   r = (sz == 12 || sz == 40 || sz == 56 || sz == 108 || sz == 124);
   return r;
}

static int stbi__bmp_test(stbi__context *s)
{
   int r = stbi__bmp_test_raw(s);
   stbi__rewind(s);
   return r;
}


// returns 0..31 for the highest set bit
static int stbi__high_bit(unsigned int z)
{
   int n=0;
   if (z == 0) return -1;
   if (z >= 0x10000) { n += 16; z >>= 16; }
   if (z >= 0x00100) { n +=  8; z >>=  8; }
   if (z >= 0x00010) { n +=  4; z >>=  4; }
   if (z >= 0x00004) { n +=  2; z >>=  2; }
   if (z >= 0x00002) { n +=  1;/* >>=  1;*/ }
   return n;
}

static int stbi__bitcount(unsigned int a)
{
   a = (a & 0x55555555) + ((a >>  1) & 0x55555555); // max 2
   a = (a & 0x33333333) + ((a >>  2) & 0x33333333); // max 4
   a = (a + (a >> 4)) & 0x0f0f0f0f; // max 8 per 4, now 8 bits
   a = (a + (a >> 8)); // max 16 per 8 bits
   a = (a + (a >> 16)); // max 32 per 8 bits
   return a & 0xff;
}

// extract an arbitrarily-aligned N-bit value (N=bits)
// from v, and then make it 8-bits long and fractionally
// extend it to full full range.
static int stbi__shiftsigned(unsigned int v, int shift, int bits)
{
   static const unsigned int mul_table[9] = {
      0,
      0xff/*0b11111111*/, 0x55/*0b01010101*/, 0x49/*0b01001001*/, 0x11/*0b00010001*/,
      0x21/*0b00100001*/, 0x41/*0b01000001*/, 0x81/*0b10000001*/, 0x01/*0b00000001*/,
   };
   static const unsigned int shift_table[9] = {
      0, 0,0,1,0,2,4,6,0,
   };
   if (shift < 0)
      v <<= -shift;
   else
      v >>= shift;
   STBI_ASSERT(v < 256);
   v >>= (8-bits);
   STBI_ASSERT(bits >= 0 && bits <= 8);
   return (int) ((unsigned) v * mul_table[bits]) >> shift_table[bits];
}

typedef struct
{
   int bpp, offset, hsz;
   unsigned int mr,mg,mb,ma, all_a;
   int extra_read;
   stbi__uint32 x,y; // (Safe C port: as in the file, y negative if top-down)
} stbi__bmp_data;

static int stbi__bmp_set_mask_defaults(stbi__bmp_data *info, int compress)
{
   // BI_BITFIELDS specifies masks explicitly, don't override
   if (compress == 3)
      return 1;

   if (compress == 0) {
      if (info->bpp == 16) {
         info->mr = 31u << 10;
         info->mg = 31u <<  5;
         info->mb = 31u <<  0;
         info->ma = 0;
      } else if (info->bpp == 32) {
         info->mr = 0xffu << 16;
         info->mg = 0xffu <<  8;
         info->mb = 0xffu <<  0;
         info->ma = 0; // BI_BITFIELDS BMPs can have alpha, but BI_RGB ones never do
         info->all_a = 0; // if all_a is 0 at end, then we loaded alpha channel but it was all 0
      } else {
         // otherwise, use defaults, which is all-0
         info->mr = info->mg = info->mb = info->ma = 0;
      }
      return 1;
   }
   return 0; // error
}

// (Safe C port: returns 1 or 0; it was a pointer, (void *) 1 or NULL)
static int stbi__bmp_parse_header(stbi__context *s, stbi__bmp_data *info)
{
   int hsz;
   if (stbi__get8(s) != 'B' || stbi__get8(s) != 'M') return stbi__err("not BMP", "Corrupt BMP");
   stbi__get32le(s); // discard filesize
   stbi__get16le(s); // discard reserved
   stbi__get16le(s); // discard reserved
   info->offset = stbi__get32le(s);
   info->hsz = hsz = stbi__get32le(s);
   info->mr = info->mg = info->mb = info->ma = 0;
   info->extra_read = 14;

   if (info->offset < 0) return stbi__err("bad BMP", "bad BMP");

   if (hsz != 12 && hsz != 40 && hsz != 56 && hsz != 108 && hsz != 124) return stbi__err("unknown BMP", "BMP type not supported: unknown");
   if (hsz == 12) {
      info->x = stbi__get16le(s);
      info->y = stbi__get16le(s);
   } else {
      info->x = stbi__get32le(s);
      info->y = stbi__get32le(s);
   }
   if (stbi__get16le(s) != 1) return stbi__err("bad BMP", "bad BMP");
   info->bpp = stbi__get16le(s);
   if (hsz != 12) {
      int compress = stbi__get32le(s);
      if (compress == 1 || compress == 2) return stbi__err("BMP RLE", "BMP type not supported: RLE");
      if (compress >= 4) return stbi__err("BMP JPEG/PNG", "BMP type not supported: unsupported compression"); // this includes PNG/JPEG modes
      if (compress == 3 && info->bpp != 16 && info->bpp != 32) return stbi__err("bad BMP", "bad BMP"); // bitfields requires 16 or 32 bits/pixel
      stbi__get32le(s); // discard sizeof
      stbi__get32le(s); // discard hres
      stbi__get32le(s); // discard vres
      stbi__get32le(s); // discard colorsused
      stbi__get32le(s); // discard max important
      if (hsz == 40) { // BITMAPINFOHEADER
         if (info->bpp == 16 || info->bpp == 32) {
            if (compress == 0) {
               stbi__bmp_set_mask_defaults(info, compress);
            } else if (compress == 3) {
               info->mr = stbi__get32le(s);
               info->mg = stbi__get32le(s);
               info->mb = stbi__get32le(s);
               info->extra_read += 12;
               // not documented, but generated by photoshop and handled by mspaint
               if (info->mr == info->mg && info->mg == info->mb) {
                  // ?!?!?
                  return stbi__err("bad BMP", "bad BMP");
               }
            } else
               return stbi__err("bad BMP", "bad BMP");
         }
      } else {
         // V3/V4/V5 header
         int i;
         if (hsz != 56 && hsz != 108 && hsz != 124)
            return stbi__err("bad BMP", "bad BMP");
         info->mr = stbi__get32le(s);
         info->mg = stbi__get32le(s);
         info->mb = stbi__get32le(s);
         info->ma = stbi__get32le(s);
         if (compress != 3) // override mr/mg/mb unless in BI_BITFIELDS mode, as per docs
            stbi__bmp_set_mask_defaults(info, compress);
         if (hsz >= 108) {
            stbi__get32le(s); // discard color space
            for (i=0; i < 12; ++i)
               stbi__get32le(s); // discard color space parameters
         }
         if (hsz == 124) {
            stbi__get32le(s); // discard rendering intent
            stbi__get32le(s); // discard offset of profile data
            stbi__get32le(s); // discard size of profile data
            stbi__get32le(s); // discard reserved
         }
      }
   }
   return 1;
}


static stbi_uc *_Owned _Nullable __indexable stbi__bmp_load(stbi__context *s, int *x, int *y, int *_Nullable comp, int req_comp, stbi__result_info *ri)
{
   stbi_uc *_Owned _Nullable __indexable out;
   unsigned int mr=0,mg=0,mb=0,ma=0, all_a;
   stbi_uc pal[256][4];
   int psize=0,i,j,width;
   int flip_vertically, pad, target;
   int bytes_read_so_far;
   stbi__bmp_data info;
   int height, w;
   STBI_NOTUSED(ri);

   info.all_a = 255;
   if (stbi__bmp_parse_header(s, &info) == 0)
      return NULL; // error code already set

   if (info.y > STBI_MAX_DIMENSIONS || (int)info.y < -STBI_MAX_DIMENSIONS || !info.y ||
       info.x > STBI_MAX_DIMENSIONS || info.x <= 0) {
      return stbi__errpuc("bad size","Invalid image dimensions (corrupt?)");
   }

   height = (int) info.y;
   w = (int) info.x;
   flip_vertically = height > 0;
   if (height < 0) height = -height;
   s->img_x = info.x;
   s->img_y = height;

   mr = info.mr;
   mg = info.mg;
   mb = info.mb;
   ma = info.ma;
   all_a = info.all_a;

   bytes_read_so_far = info.hsz + info.extra_read;
   if (info.offset < bytes_read_so_far)
      return stbi__errpuc("bad header", "Corrupt BMP");

   if (info.hsz == 12) {
      if (info.bpp < 24)
         psize = (info.offset - bytes_read_so_far) / 3;
   } else {
      if (info.bpp < 16)
         psize = (info.offset - bytes_read_so_far) >> 2;
   }
   if (psize == 0) {
      // accept some number of extra bytes after the header, but if the offset points either to before
      // the header ends or implies a large amount of extra data, reject the file as malformed
      int header_limit = 1024; // max we actually read is below 256 bytes currently.
      int extra_data_limit = 256*4; // what ordinarily goes here is a palette; 256 entries*4 bytes is its max size.
      if (bytes_read_so_far <= 0 || bytes_read_so_far > header_limit) {
         return stbi__errpuc("bad header", "Corrupt BMP");
      }
      // we established that bytes_read_so_far is positive and sensible.
      // the first half of this test rejects offsets that are either too small positives, or
      // negative, and guarantees that info.offset >= bytes_read_so_far > 0. this in turn
      // ensures the number computed in the second half of the test can't overflow.
      if (info.offset < bytes_read_so_far || info.offset - bytes_read_so_far > extra_data_limit) {
         return stbi__errpuc("bad offset", "Corrupt BMP");
      } else {
         stbi__skip(s, info.offset - bytes_read_so_far);
      }
   }

   if (info.bpp == 24 && ma == 0xff000000)
      s->img_n = 3;
   else
      s->img_n = ma ? 4 : 3;
   if (req_comp && req_comp >= 3) // we can directly decode 3 or 4
      target = req_comp;
   else
      target = s->img_n; // if they want monochrome, we'll post-convert

   // sanity-check size
   if (!stbi__mad3sizes_valid(target, w, height, 0))
      return stbi__errpuc("too large", "Corrupt BMP");

   out = stbi__malloc_mad3(target, w, height, 0);
   if (!out) return stbi__errpuc("outofmem", "Out of memory");
   // (Safe C port: below, where a pixel goes is computed from its row and
   // column, not counted up byte by byte)
   if (info.bpp < 16) {
      if (psize == 0 || psize > 256) { STBI_FREE(out); return stbi__errpuc("invalid", "Corrupt BMP"); }
      memset(pal, 0, sizeof(pal));
      for (i=0; i < psize; ++i) {
         pal[i][2] = stbi__get8(s);
         pal[i][1] = stbi__get8(s);
         pal[i][0] = stbi__get8(s);
         if (info.hsz != 12) stbi__get8(s);
         pal[i][3] = 255;
      }
      stbi__skip(s, info.offset - info.extra_read - info.hsz - psize * (info.hsz == 12 ? 3 : 4));
      if (info.bpp == 1) width = (s->img_x + 7) >> 3;
      else if (info.bpp == 4) width = (s->img_x + 1) >> 1;
      else if (info.bpp == 8) width = s->img_x;
      else { STBI_FREE(out); return stbi__errpuc("bad bpp", "Corrupt BMP"); }
      pad = (-width)&3;
      if (info.bpp == 1) {
         for (j=0; j < height; ++j) {
            const unsigned row = (unsigned) target * w * j;
            int bit_offset = 7, v = stbi__get8(s);
            for (i=0; i < w; ++i) {
               int color = (v>>bit_offset)&0x1;
               const unsigned z = row + (unsigned) i * target;
               out[z+0] = pal[color][0];
               out[z+1] = pal[color][1];
               out[z+2] = pal[color][2];
               if (target == 4) out[z+3] = 255;
               if (i+1 == w) break;
               if((--bit_offset) < 0) {
                  bit_offset = 7;
                  v = stbi__get8(s);
               }
            }
            stbi__skip(s, pad);
         }
      } else {
         for (j=0; j < height; ++j) {
            const unsigned row = (unsigned) target * w * j;
            for (i=0; i < w; ++i) {
               unsigned z = row + (unsigned) i * target;
               int v=stbi__get8(s),v2=0;
               if (info.bpp == 4) {
                  v2 = v & 15;
                  v >>= 4;
               }
               out[z+0] = pal[v][0];
               out[z+1] = pal[v][1];
               out[z+2] = pal[v][2];
               if (target == 4) out[z+3] = 255;
               if (++i == w) break;
               z += target;
               v = (info.bpp == 8) ? stbi__get8(s) : v2;
               out[z+0] = pal[v][0];
               out[z+1] = pal[v][1];
               out[z+2] = pal[v][2];
               if (target == 4) out[z+3] = 255;
            }
            stbi__skip(s, pad);
         }
      }
   } else {
      int rshift=0,gshift=0,bshift=0,ashift=0,rcount=0,gcount=0,bcount=0,acount=0;
      int easy=0;
      stbi_uc alpha_override=0;
      // psize is 0, already skipped to line data above
      if (info.bpp == 24) width = 3 * s->img_x;
      else if (info.bpp == 16) width = 2*s->img_x;
      else /* bpp = 32 and pad = 0 */ width=0;
      pad = (-width) & 3;
      if (info.bpp == 24) {
         easy = 1;
      } else if (info.bpp == 32) {
         if (info.hsz < 56) // before v3 header, no real alpha support, so treat alpha as not present
            ma = 0;
         if (mb == 0xff && mg == 0xff00 && mr == 0x00ff0000 && (ma == 0xff000000 || ma == 0)) {
            easy = 2;
            alpha_override = ma ? 0 : 255;
         }
      }
      if (!easy) {
         if (!mr || !mg || !mb) { STBI_FREE(out); return stbi__errpuc("bad masks", "Corrupt BMP"); }
         // right shift amt to put high bit in position #7
         rshift = stbi__high_bit(mr)-7; rcount = stbi__bitcount(mr);
         gshift = stbi__high_bit(mg)-7; gcount = stbi__bitcount(mg);
         bshift = stbi__high_bit(mb)-7; bcount = stbi__bitcount(mb);
         ashift = stbi__high_bit(ma)-7; acount = stbi__bitcount(ma);
         if (rcount > 8 || gcount > 8 || bcount > 8 || acount > 8) { STBI_FREE(out); return stbi__errpuc("bad masks", "Corrupt BMP"); }
      }
      for (j=0; j < height; ++j) {
         const unsigned row = (unsigned) target * w * j;
         if (easy) {
            for (i=0; i < w; ++i) {
               const unsigned z = row + (unsigned) i * target;
               unsigned char a;
               out[z+2] = stbi__get8(s);
               out[z+1] = stbi__get8(s);
               out[z+0] = stbi__get8(s);
               a = (easy == 2 ? (stbi__get8(s) | alpha_override) : 255);
               all_a |= a;
               if (target == 4) out[z+3] = a;
            }
         } else {
            int bpp = info.bpp;
            for (i=0; i < w; ++i) {
               const unsigned z = row + (unsigned) i * target;
               stbi__uint32 v = (bpp == 16 ? (stbi__uint32) stbi__get16le(s) : stbi__get32le(s));
               unsigned int a;
               out[z+0] = STBI__BYTECAST(stbi__shiftsigned(v & mr, rshift, rcount));
               out[z+1] = STBI__BYTECAST(stbi__shiftsigned(v & mg, gshift, gcount));
               out[z+2] = STBI__BYTECAST(stbi__shiftsigned(v & mb, bshift, bcount));
               a = (ma ? stbi__shiftsigned(v & ma, ashift, acount) : 255);
               all_a |= a;
               if (target == 4) out[z+3] = STBI__BYTECAST(a);
            }
         }
         stbi__skip(s, pad);
      }
   }

   // if alpha channel is all 0s, replace with all 255s
   if (target == 4 && all_a == 0)
      for (i=4*w*height-1; i >= 0; i -= 4)
         out[i] = 255;

   if (flip_vertically)
      stbi__vertical_flip(out, w, height, target);

   if (req_comp && req_comp != target) {
      out = stbi__convert_format(out, target, req_comp, w, height);
      if (out == NULL) return out; // stbi__convert_format frees input on failure
   }

   *x = s->img_x;
   *y = s->img_y;
   if (comp) *comp = s->img_n;
   return out;
}
#endif

// Targa Truevision - TGA
// by Jonathan Dummer
#ifndef STBI_NO_TGA

// returns STBI_rgb or whatever, 0 on error
static int stbi__tga_get_comp(int bits_per_pixel, int is_grey, int* is_rgb16)
{
   // only RGB or RGBA (incl. 16bit) or grey allowed
   if (is_rgb16) *is_rgb16 = 0;
   if (is_grey && bits_per_pixel == 16) return STBI_grey_alpha;
   if (bits_per_pixel == 15 || bits_per_pixel == 16) {
      if (is_rgb16) *is_rgb16 = 1;
      return STBI_rgb;
   }

   switch (bits_per_pixel) {
   case 8: return STBI_grey;
   case 24: return STBI_rgb;
   case 32: return STBI_rgb_alpha;
   default: return 0;
   }
}

static int stbi__tga_info_impl(stbi__context *s, int *x, int *y, int *comp)
{
   int tga_w, tga_h, tga_comp, tga_image_type, tga_bits_per_pixel, tga_colormap_bpp;
   int sz, tga_colormap_type;
   stbi__get8(s);                   // discard Offset
   tga_colormap_type = stbi__get8(s); // colormap type
   if (tga_colormap_type > 1) return 0; // only RGB/indexed allowed
   tga_image_type = stbi__get8(s); // image type
   if (tga_colormap_type == 1) { // colormapped (paletted) image
      if (tga_image_type != 1 && tga_image_type != 9) return 0;
      stbi__skip(s,4);       // skip index of first colormap entry and number of entries
      sz = stbi__get8(s);    //   check bits per palette color entry
      if ((sz != 8) && (sz != 15) && (sz != 16) && (sz != 24) && (sz != 32)) return 0;
      stbi__skip(s,4);       // skip image x and y origin
      tga_colormap_bpp = sz;
   } else { // "normal" image w/o colormap - only RGB or grey allowed, +/- RLE
      if ((tga_image_type != 2) && (tga_image_type != 3) && (tga_image_type != 10) && (tga_image_type != 11)) {
         return 0; // only RGB or grey allowed, +/- RLE
      }
      stbi__skip(s,9); // skip colormap specification and image x/y origin
      tga_colormap_bpp = 0;
   }
   tga_w = stbi__get16le(s);
   tga_h = stbi__get16le(s);
   if (tga_w < 1 || tga_h < 1) return 0;
   tga_bits_per_pixel = stbi__get8(s); // bits per pixel
   stbi__get8(s); // ignore alpha bits
   if (tga_colormap_bpp != 0) {
      // only support 8- and 16-bit indexes for colormaps
      if((tga_bits_per_pixel != 8) && (tga_bits_per_pixel != 16)) return 0;
      tga_comp = stbi__tga_get_comp(tga_colormap_bpp, 0, NULL);
   } else {
      tga_comp = stbi__tga_get_comp(tga_bits_per_pixel, (tga_image_type == 3) || (tga_image_type == 11), NULL);
   }
   if (!tga_comp) return 0;
   if (x) *x = tga_w;
   if (y) *y = tga_h;
   if (comp) *comp = tga_comp;
   return 1;                   // seems to have passed everything
}

static int stbi__tga_info(stbi__context *s, stbi_info_res *res)
{
   if (!stbi__tga_info_impl(s, &res->x, &res->y, &res->comp)) {
      stbi__rewind(s);
      return 0;
   }
   res->type = STBI_type_tga;
   return 1;
}

static int stbi__tga_test(stbi__context *s)
{
   int res = stbi__tga_info_impl(s, NULL, NULL, NULL);
   stbi__rewind(s);
   return res;
}

// read 16bit value and convert to 24bit RGB
static void stbi__tga_read_rgb16(stbi__context *s, stbi_uc* out)
{
   stbi__uint16 px = (stbi__uint16)stbi__get16le(s);
   stbi__uint16 fiveBitMask = 31;
   // we have 3 channels with 5bits each
   int r = (px >> 10) & fiveBitMask;
   int g = (px >> 5) & fiveBitMask;
   int b = px & fiveBitMask;
   // Note that this saves the data in RGB(A) order, so it doesn't need to be swapped later
   out[0] = (stbi_uc)((r * 255)/31);
   out[1] = (stbi_uc)((g * 255)/31);
   out[2] = (stbi_uc)((b * 255)/31);

   // some people claim that the most significant bit might be used for alpha
   // (possibly if an alpha-bit is set in the "image descriptor byte")
   // but that only made 16bit test images completely translucent..
   // so let's treat all 15 and 16bit TGAs as RGB with no alpha.
}

static void *stbi__tga_load(stbi__context *s, int *x, int *y, int *comp, int req_comp, stbi__result_info *ri)
{
   // read in the TGA header
   int tga_offset = stbi__get8(s);
   int tga_indexed = stbi__get8(s);
   int tga_image_type = stbi__get8(s);
   int tga_is_RLE = 0;
   int tga_palette_start = stbi__get16le(s);
   int tga_palette_len = stbi__get16le(s);
   int tga_palette_bits = stbi__get8(s);
   int tga_x_origin = stbi__get16le(s);
   int tga_y_origin = stbi__get16le(s);
   int tga_width = stbi__get16le(s);
   int tga_height = stbi__get16le(s);
   int tga_bits_per_pixel = stbi__get8(s);
   int tga_comp, tga_rgb16=0;
   int tga_desc = stbi__get8(s);
   //   image data
   unsigned char *tga_data;
   unsigned char *tga_palette = NULL;
   int i, j;
   unsigned char raw_data[4] = {0,0,0,0};
   int RLE_count = 0;
   int RLE_repeating = 0;
   int read_next_pixel = 1;
   STBI_NOTUSED(ri);

   if (tga_width > STBI_MAX_DIMENSIONS || tga_height > STBI_MAX_DIMENSIONS)
      return stbi__errpuc("too large","Very large image (corrupt?)");
   if (!tga_width || !tga_height)
      return stbi__errpuc("zero size","Zero-size image");

   //   do a tiny bit of precessing
   if (tga_image_type >= 8) {
      tga_image_type -= 8;
      tga_is_RLE = 1;
   }

   //   If I'm paletted, then I'll use the number of bits from the palette
   if (tga_indexed)
      tga_comp = stbi__tga_get_comp(tga_palette_bits, 0, &tga_rgb16);
   else
      tga_comp = stbi__tga_get_comp(tga_bits_per_pixel, (tga_image_type == 3), &tga_rgb16);

   if(!tga_comp) // shouldn't really happen, stbi__tga_test() should have ensured basic consistency
      return stbi__errpuc("bad format", "Can't find out TGA pixelformat");

   //   tga info
   *x = tga_width;
   *y = tga_height;
   if (comp) *comp = tga_comp;

   if (!stbi__mad3sizes_valid(tga_width, tga_height, tga_comp, 0))
      return stbi__errpuc("too large", "Corrupt TGA");

   tga_data = (unsigned char*)stbi__malloc_mad3(tga_width, tga_height, tga_comp, 0);
   if (!tga_data) return stbi__errpuc("outofmem", "Out of memory");

   // skip to the data's starting position (offset usually = 0)
   stbi__skip(s, tga_offset);

   if (!tga_indexed && !tga_is_RLE && !tga_rgb16) {
      for (i=0; i < tga_height; ++i) {
         stbi_uc *tga_row = tga_data + i*tga_width*tga_comp;
         if (!stbi__getn(s, tga_row, tga_width * tga_comp)) {
            STBI_FREE(tga_data);
            return stbi__errpuc("premature EOF", "Corrupt TGA");
         }
      }
   } else {
      //   do I need to load a palette?
      if (tga_indexed) {
         if (tga_palette_len == 0) {  /* you have to have at least one entry! */
            STBI_FREE(tga_data);
            return stbi__errpuc("bad palette", "Corrupt TGA");
         }

         stbi__skip(s, tga_palette_start);
         tga_palette = (unsigned char*)stbi__malloc_mad2(tga_palette_len, tga_comp, 0);
         if (!tga_palette) {
            STBI_FREE(tga_data);
            return stbi__errpuc("outofmem", "Out of memory");
         }
         if (tga_rgb16) {
            stbi_uc *pal_entry = tga_palette;
            STBI_ASSERT(tga_comp == STBI_rgb);
            for (i=0; i < tga_palette_len; ++i) {
               stbi__tga_read_rgb16(s, pal_entry);
               pal_entry += tga_comp;
            }
         } else if (!stbi__getn(s, tga_palette, tga_palette_len * tga_comp)) {
            STBI_FREE(tga_data);
            STBI_FREE(tga_palette);
            return stbi__errpuc("bad palette", "Corrupt TGA");
         }
      }
      //   load the data
      for (i=0; i < tga_width * tga_height; ++i) {
         //   if I'm in RLE mode, do I need to get a RLE stbi__pngchunk?
         if (tga_is_RLE) {
            if (RLE_count == 0) {
               //   yep, get the next byte as a RLE command
               int RLE_cmd = stbi__get8(s);
               RLE_count = 1 + (RLE_cmd & 127);
               RLE_repeating = RLE_cmd >> 7;
               read_next_pixel = 1;
            } else if (!RLE_repeating) {
               read_next_pixel = 1;
            }
         } else {
            read_next_pixel = 1;
         }
         //   OK, if I need to read a pixel, do it now
         if (read_next_pixel) {
            //   load however much data we did have
            if (tga_indexed) {
               // read in index, then perform the lookup
               int pal_idx = (tga_bits_per_pixel == 8) ? stbi__get8(s) : stbi__get16le(s);
               if (pal_idx >= tga_palette_len) {
                  // invalid index
                  pal_idx = 0;
               }
               pal_idx *= tga_comp;
               for (j = 0; j < tga_comp; ++j) {
                  raw_data[j] = tga_palette[pal_idx+j];
               }
            } else if(tga_rgb16) {
               STBI_ASSERT(tga_comp == STBI_rgb);
               stbi__tga_read_rgb16(s, raw_data);
            } else {
               //   read in the data raw
               for (j = 0; j < tga_comp; ++j) {
                  raw_data[j] = stbi__get8(s);
               }
            }
            //   clear the reading flag for the next pixel
            read_next_pixel = 0;
         } // end of reading a pixel

         // copy data
         for (j = 0; j < tga_comp; ++j)
           tga_data[i*tga_comp+j] = raw_data[j];

         //   in case we're in RLE mode, keep counting down
         --RLE_count;
      }
      //   clear my palette, if I had one
      if (tga_palette != NULL) {
         STBI_FREE(tga_palette);
      }
   }

   // horizontal flip if required
   if (tga_desc & 0x10) {
      for (i = 0; i < tga_height; ++i) {
         stbi_uc *row = tga_data + i * tga_width * tga_comp;
         for (j = 0; j < tga_width/2; ++j) {
            stbi_uc *p = row + j * tga_comp;
            stbi_uc *q = row + (tga_width - 1 - j) * tga_comp;
            int k;
            for (k = 0; k < tga_comp; ++k) {
               stbi_uc t = p[k];
               p[k] = q[k];
               q[k] = t;
            }
         }
      }
   }

   // vertical flip if required
   if ((tga_desc & 0x20) == 0)
      stbi__vertical_flip(tga_data, tga_width, tga_height, tga_comp);

   // swap RGB - if the source data was RGB16, it already is in the right order
   if (tga_comp >= 3 && !tga_rgb16) {
      unsigned char* tga_pixel = tga_data;
      for (i=0; i < tga_width * tga_height; ++i) {
         unsigned char temp = tga_pixel[0];
         tga_pixel[0] = tga_pixel[2];
         tga_pixel[2] = temp;
         tga_pixel += tga_comp;
      }
   }

   // convert to target component count
   if (req_comp && req_comp != tga_comp)
      tga_data = stbi__convert_format(tga_data, tga_comp, req_comp, tga_width, tga_height);

   // these were just read for the side effect
   STBI_NOTUSED(tga_palette_bits);
   STBI_NOTUSED(tga_x_origin);
   STBI_NOTUSED(tga_y_origin);

   //   OK, done
   return tga_data;
}
#endif

// *************************************************************************************************
// Photoshop PSD loader -- PD by Thatcher Ulrich, integration by Nicolas Schulz, tweaked by STB

#ifndef STBI_NO_PSD
static int stbi__psd_test(stbi__context *s)
{
   int r = (stbi__get32be(s) == 0x38425053);
   stbi__rewind(s);
   return r;
}

static int stbi__psd_decode_rle(stbi__context *s, stbi_uc *p, int pixelCount)
{
   int count, nleft, len;

   count = 0;
   while ((nleft = pixelCount - count) > 0) {
      len = stbi__get8(s);
      if (len == 128) {
         // No-op.
      } else if (len < 128) {
         // Copy next len+1 bytes literally.
         len++;
         if (len > nleft) return 0; // corrupt data
         count += len;
         while (len) {
            *p = stbi__get8(s);
            p += 4;
            len--;
         }
      } else if (len > 128) {
         stbi_uc   val;
         // Next -len+1 bytes in the dest are replicated from next source byte.
         // (Interpret len as a negative 8-bit int.)
         len = 257 - len;
         if (len > nleft) return 0; // corrupt data
         val = stbi__get8(s);
         count += len;
         while (len) {
            *p = val;
            p += 4;
            len--;
         }
      }
   }

   return 1;
}

static void *stbi__psd_load(stbi__context *s, int *x, int *y, int *comp, int req_comp, stbi__result_info *ri, int bpc)
{
   int pixelCount;
   int channelCount, compression;
   int channel, i;
   int bitdepth;
   int w,h;
   stbi_uc *out;
   STBI_NOTUSED(ri);

   // Check identifier
   if (stbi__get32be(s) != 0x38425053)   // "8BPS"
      return stbi__errpuc("not PSD", "Corrupt PSD image");

   // Check file type version.
   if (stbi__get16be(s) != 1)
      return stbi__errpuc("wrong version", "Unsupported version of PSD image");

   // Skip 6 reserved bytes.
   stbi__skip(s, 6 );

   // Read the number of channels (R, G, B, A, etc).
   channelCount = stbi__get16be(s);
   if (channelCount < 0 || channelCount > 16)
      return stbi__errpuc("wrong channel count", "Unsupported number of channels in PSD image");

   // Read the rows and columns of the image.
   h = stbi__get32be(s);
   w = stbi__get32be(s);

   if (h > STBI_MAX_DIMENSIONS) return stbi__errpuc("too large","Very large image (corrupt?)");
   if (w > STBI_MAX_DIMENSIONS) return stbi__errpuc("too large","Very large image (corrupt?)");

   // Make sure the depth is 8 bits.
   bitdepth = stbi__get16be(s);
   if (bitdepth != 8 && bitdepth != 16)
      return stbi__errpuc("unsupported bit depth", "PSD bit depth is not 8 or 16 bit");

   // Make sure the color mode is RGB.
   // Valid options are:
   //   0: Bitmap
   //   1: Grayscale
   //   2: Indexed color
   //   3: RGB color
   //   4: CMYK color
   //   7: Multichannel
   //   8: Duotone
   //   9: Lab color
   if (stbi__get16be(s) != 3)
      return stbi__errpuc("wrong color format", "PSD is not in RGB color format");

   // Skip the Mode Data.  (It's the palette for indexed color; other info for other modes.)
   stbi__skip(s,stbi__get32be(s) );

   // Skip the image resources.  (resolution, pen tool paths, etc)
   stbi__skip(s, stbi__get32be(s) );

   // Skip the reserved data.
   stbi__skip(s, stbi__get32be(s) );

   // Find out if the data is compressed.
   // Known values:
   //   0: no compression
   //   1: RLE compressed
   compression = stbi__get16be(s);
   if (compression > 1)
      return stbi__errpuc("bad compression", "PSD has an unknown compression format");

   // Check size
   if (!stbi__mad3sizes_valid(4, w, h, 0))
      return stbi__errpuc("too large", "Corrupt PSD");

   // Create the destination image.

   if (!compression && bitdepth == 16 && bpc == 16) {
      out = (stbi_uc *) stbi__malloc_mad3(8, w, h, 0);
      ri->bits_per_channel = 16;
   } else
      out = (stbi_uc *) stbi__malloc(4 * w*h);

   if (!out) return stbi__errpuc("outofmem", "Out of memory");
   pixelCount = w*h;

   // Initialize the data to zero.
   //memset( out, 0, pixelCount * 4 );

   // Finally, the image data.
   if (compression) {
      // RLE as used by .PSD and .TIFF
      // Loop until you get the number of unpacked bytes you are expecting:
      //     Read the next source byte into n.
      //     If n is between 0 and 127 inclusive, copy the next n+1 bytes literally.
      //     Else if n is between -127 and -1 inclusive, copy the next byte -n+1 times.
      //     Else if n is 128, noop.
      // Endloop

      // The RLE-compressed data is preceded by a 2-byte data count for each row in the data,
      // which we're going to just skip.
      stbi__skip(s, h * channelCount * 2 );

      // Read the RLE data by channel.
      for (channel = 0; channel < 4; channel++) {
         stbi_uc *p;

         p = out+channel;
         if (channel >= channelCount) {
            // Fill this channel with default data.
            for (i = 0; i < pixelCount; i++, p += 4)
               *p = (channel == 3 ? 255 : 0);
         } else {
            // Read the RLE data.
            if (!stbi__psd_decode_rle(s, p, pixelCount)) {
               STBI_FREE(out);
               return stbi__errpuc("corrupt", "bad RLE data");
            }
         }
      }

   } else {
      // We're at the raw image data.  It's each channel in order (Red, Green, Blue, Alpha, ...)
      // where each channel consists of an 8-bit (or 16-bit) value for each pixel in the image.

      // Read the data by channel.
      for (channel = 0; channel < 4; channel++) {
         if (channel >= channelCount) {
            // Fill this channel with default data.
            if (bitdepth == 16 && bpc == 16) {
               stbi__uint16 *q = ((stbi__uint16 *) out) + channel;
               stbi__uint16 val = channel == 3 ? 65535 : 0;
               for (i = 0; i < pixelCount; i++, q += 4)
                  *q = val;
            } else {
               stbi_uc *p = out+channel;
               stbi_uc val = channel == 3 ? 255 : 0;
               for (i = 0; i < pixelCount; i++, p += 4)
                  *p = val;
            }
         } else {
            if (ri->bits_per_channel == 16) {    // output bpc
               stbi__uint16 *q = ((stbi__uint16 *) out) + channel;
               for (i = 0; i < pixelCount; i++, q += 4)
                  *q = (stbi__uint16) stbi__get16be(s);
            } else {
               stbi_uc *p = out+channel;
               if (bitdepth == 16) {  // input bpc
                  for (i = 0; i < pixelCount; i++, p += 4)
                     *p = (stbi_uc) (stbi__get16be(s) >> 8);
               } else {
                  for (i = 0; i < pixelCount; i++, p += 4)
                     *p = stbi__get8(s);
               }
            }
         }
      }
   }

   // remove weird white matte from PSD
   if (channelCount >= 4) {
      if (ri->bits_per_channel == 16) {
         for (i=0; i < w*h; ++i) {
            stbi__uint16 *pixel = (stbi__uint16 *) out + 4*i;
            if (pixel[3] != 0 && pixel[3] != 65535) {
               float a = pixel[3] / 65535.0f;
               float ra = 1.0f / a;
               float inv_a = 65535.0f * (1 - ra);
               pixel[0] = (stbi__uint16) (pixel[0]*ra + inv_a);
               pixel[1] = (stbi__uint16) (pixel[1]*ra + inv_a);
               pixel[2] = (stbi__uint16) (pixel[2]*ra + inv_a);
            }
         }
      } else {
         for (i=0; i < w*h; ++i) {
            unsigned char *pixel = out + 4*i;
            if (pixel[3] != 0 && pixel[3] != 255) {
               float a = pixel[3] / 255.0f;
               float ra = 1.0f / a;
               float inv_a = 255.0f * (1 - ra);
               pixel[0] = (unsigned char) (pixel[0]*ra + inv_a);
               pixel[1] = (unsigned char) (pixel[1]*ra + inv_a);
               pixel[2] = (unsigned char) (pixel[2]*ra + inv_a);
            }
         }
      }
   }

   // convert to desired output format
   if (req_comp && req_comp != 4) {
      if (ri->bits_per_channel == 16)
         out = (stbi_uc *) stbi__convert_format16((stbi__uint16 *) out, 4, req_comp, w, h);
      else
         out = stbi__convert_format(out, 4, req_comp, w, h);
      if (out == NULL) return out; // stbi__convert_format frees input on failure
   }

   if (comp) *comp = 4;
   *y = h;
   *x = w;

   return out;
}
#endif

// *************************************************************************************************
// GIF loader -- public domain by Jean-Marc Lienher -- simplified/shrunk by stb

#ifndef STBI_NO_GIF
typedef struct
{
   int w,h;
   stbi_uc *_Owned _Nullable __indexable out; // output buffer (always 4 components)
   int flags, bgindex, ratio, transparent, eflags;
   // Safe C port: a copy of the palette in use (lpal or pal); it was a
   // pointer to one of them, which a struct cannot hold into itself
   stbi_uc color_table[256*3];
   int parse, step;
   int lflags;
   int start_x, start_y;
   int max_x, max_y;
   int cur_x, cur_y;
   int line_size;
   int delay;
   stbi_uc suffix[4096 + 1]; // one extra slot as sentinel
   stbi__uint16 prefix[4096 + 1]; // one extra slot as sentinel
   stbi_uc  pal[256][3];
   stbi_uc lpal[256][3];
} _Invariant(0 <= w && w <= STBI_MAX_DIMENSIONS && 0 <= h && h <= STBI_MAX_DIMENSIONS && bgindex < 256 && prefix[] <= 4096) stbi__gif;

static int stbi__gif_test_raw(stbi__context *s)
{
   int sz;
   if (stbi__get8(s) != 'G' || stbi__get8(s) != 'I' || stbi__get8(s) != 'F' || stbi__get8(s) != '8') return 0;
   sz = stbi__get8(s);
   if (sz != '9' && sz != '7') return 0;
   if (stbi__get8(s) != 'a') return 0;
   return 1;
}

static int stbi__gif_test(stbi__context *s)
{
   int r = stbi__gif_test_raw(s);
   stbi__rewind(s);
   return r;
}

static void stbi__gif_parse_colortable(stbi__context *s, stbi_uc pal[256][3], int num_entries)
   _Pre(num_entries <= 256)
{
   int i;
   for (i=0; i < num_entries; ++i) {
      pal[i][0] = stbi__get8(s);
      pal[i][1] = stbi__get8(s);
      pal[i][2] = stbi__get8(s);
   }
}

static int stbi__gif_header(stbi__context *s, stbi__gif *g, int *_Nullable comp, int is_info)
{
   stbi_uc version;
   int w,h; // (Safe C port: tested before g holds them)
   if (stbi__get8(s) != 'G' || stbi__get8(s) != 'I' || stbi__get8(s) != 'F' || stbi__get8(s) != '8')
      return stbi__err("not GIF", "Corrupt GIF");

   version = stbi__get8(s);
   if (version != '7' && version != '9')    return stbi__err("not GIF", "Corrupt GIF");
   if (stbi__get8(s) != 'a')                return stbi__err("not GIF", "Corrupt GIF");

   stbi__g_failure.reason = "";
   w = stbi__get16le(s);
   h = stbi__get16le(s);
   if (w < 0 || w > STBI_MAX_DIMENSIONS || h < 0 || h > STBI_MAX_DIMENSIONS)
      return stbi__err("too large","Very large image (corrupt?)");
   g->w = w;
   g->h = h;
   g->flags = stbi__get8(s);
   g->bgindex = stbi__get8(s);
   g->ratio = stbi__get8(s);
   g->transparent = -1;

   if (!g->w || !g->h)
      return stbi__err("zero pixels","Zero-pixel image");

   if (comp != 0) *comp = 4;  // can't actually tell whether it's 3 or 4 until we parse the comments

   if (is_info) return 1;

   if (g->flags & 0x80)
      stbi__gif_parse_colortable(s,g->pal, 2 << (g->flags & 7));
   else
      g->bgindex = -1; // no global color table -> bg color ignored

   return 1;
}

static int stbi__gif_info_raw(stbi__context *s, int *_Nullable x, int *_Nullable y, int *_Nullable comp)
{
   stbi__gif *_Owned _Nullable g = calloc(1, sizeof(stbi__gif));
   if (!g) return stbi__err("outofmem", "Out of memory");
   if (!stbi__gif_header(s, g, comp, 1)) {
      STBI_FREE(_Take(g->out)); // (null: a header scan makes no image; says so)
      STBI_FREE(g);
      stbi__rewind( s );
      return 0;
   }
   if (x) *x = g->w;
   if (y) *y = g->h;
   STBI_FREE(_Take(g->out));
   STBI_FREE(g);
   return 1;
}

// (Safe C port: returns 1 when the frame is decoded into g->out, 0 on an
// error; it returned g->out or NULL)
static int stbi__process_gif_raster(stbi__context *s, stbi__gif *g)
{
   stbi_uc lzw_cs;
   stbi__int32 len, init_code;
   stbi__uint32 first;
   stbi__int32 codesize, codemask, avail, oldcode, bits, valid_bits, clear, cur;
   stbi_uc revbuf[4096];
   int revind;
   stbi_uc *_Nullable out = g->out;
   if (!out) return stbi__err("outofmem", "Out of memory"); // (never: made before the first frame)

   lzw_cs = stbi__get8(s);
   // GIF89a spec: cs should correspond to number of actual pixel values, but 1-bit
   // images need to signal 2. we don't support literals >8 bits, so legal range is
   // [2,8].
   if (lzw_cs < 2 || lzw_cs > 8) return stbi__err("bad code size", "Corrupt GIF");
   clear = 1 << lzw_cs;
   first = 1;
   codesize = lzw_cs + 1;
   codemask = (1 << codesize) - 1;
   bits = 0;
   valid_bits = 0;
   for (init_code = 0; init_code < clear; init_code++) {
      g->prefix[init_code] = 0;
      g->suffix[init_code] = (stbi_uc)init_code;
   }

   // support no starting clear code
   avail = clear+2;
   oldcode = -1;

   len = 0;
   for(;;) {
      stbi__int32 code;
      while (valid_bits < codesize) {
         if (len == 0) {
            len = stbi__get8(s); // start new block
            if (len == 0)
               return 1;
         }
         --len;
         bits |= (stbi__int32)stbi__get8(s) << valid_bits;
         valid_bits += 8;
      }

      code = bits & codemask;
      bits >>= codesize;
      valid_bits -= codesize;
      // @OPTIMIZE: is there some way we can accelerate the non-clear path?
      if (code == clear) {  // clear code
         codesize = lzw_cs + 1;
         codemask = (1 << codesize) - 1;
         avail = clear + 2;
         oldcode = -1;
         first = 0;
      } else if (code == clear + 1) { // end of stream code
         stbi__skip(s, len);
         while ((len = stbi__get8(s)) > 0)
            stbi__skip(s,len);
         return 1;
      } else if (code <= avail) {
         if (first) {
            return stbi__err("no clear code", "Corrupt GIF");
         }

         revind = 4096;
         cur = code;
         if (code == avail) { // self-reference case
            if (oldcode < 0)
               return stbi__err("illegal code in raster", "Corrupt GIF");
            // chase oldcode to find its first character
            cur = oldcode;
            while (cur >= clear)
               cur = g->prefix[cur];
            // add the first character at the end of revbuf; consumes 1 slot
            revbuf[--revind] = (stbi_uc)cur;
            cur = oldcode;
         }
         // walk linked list of prefixes to emit bytes in reverse order to revbuf
         // safe: longest chain possible can't contain more than 4096 - (clear + 2) <= 4094 bytes,
         // since every code below clear+2 terminates the chain and any code above has a
         // "prefix" link to a lower-numbered code
         for (; cur >= clear; cur = g->prefix[cur])
            revbuf[--revind] = g->suffix[cur];

         // one final slot in revbuf: still guaranteed to be <=4096 bytes, so revind >= 0 at the end
         revbuf[--revind] = (stbi_uc)cur;
         if (oldcode >= 0) {
            g->prefix[avail] = (stbi__uint16)oldcode;
            g->suffix[avail] = (stbi_uc)cur;
            if (avail < 4096) { // increment avail unless dict is already full
               ++avail;
               if (avail > codemask && avail < 4096) {
                  codesize++;
                  codemask = (1 << codesize) - 1;
               }
            }
         }
         oldcode = code;

         // turn decoded bytes into pixels
         for (; revind < 4096 && g->cur_y < g->max_y; ++revind) {
            stbi_uc col = revbuf[revind];
            if (col != g->transparent) {
               int c = col * 3;                 // (Safe C port: indexes, were
               int p = g->cur_x + g->cur_y;     // pointers to these elements)
               out[p+0] = g->color_table[c+0];
               out[p+1] = g->color_table[c+1];
               out[p+2] = g->color_table[c+2];
               out[p+3] = 255;
            }
            g->cur_x += 4;

            if (g->cur_x >= g->max_x) {
               g->cur_x = g->start_x;
               g->cur_y += g->step;

               while (g->cur_y >= g->max_y && g->parse > 0) {
                  g->step = (1 << g->parse) * g->line_size;
                  g->cur_y = g->start_y + (g->step >> 1);
                  --g->parse;
               }
            }
         }
      } else {
         return stbi__err("illegal code in raster", "Corrupt GIF");
      }
   }
}

// this function is designed to support animated gifs, although stb_image doesn't support it
// two back is the image from two frames ago, used for a very specific disposal format
// (Safe C port: returns 1 when a frame is decoded into g->out, 2 at the end of
// the stream, 0 on an error; it returned g->out, the context's address, or NULL)
static int stbi__gif_load_next(stbi__context *s, stbi__gif *g, int *_Nullable comp, int req_comp, const stbi_uc *_Nullable __indexable saved)
{
   int dispose, first_frame;
   int x, y, w, h;
   stbi_uc *_Nullable out;
   STBI_NOTUSED(req_comp);

   // on first frame, any non-written pixels get the background colour (non-transparent)
   first_frame = 0;
   if (g->out == 0) {
      stbi_uc *_Owned _Nullable __indexable made;
      if (!stbi__gif_header(s, g, comp,0)) return 0; // stbi__g_failure_reason set by stbi__gif_header
      if (!stbi__mad3sizes_valid(4, g->w, g->h, 0))
         return stbi__err("too large", "GIF image is too large");
      made = stbi__malloc(4 * g->w * g->h);
      if (!made)
         return stbi__err("outofmem", "Out of memory");

      first_frame = 1;
      memset(made, 0, 4 * g->w * g->h); // clear to transparent
      STBI_FREE(_Take(g->out)); // (Safe C port: null here; says so)
      g->out = made;
      out = g->out;
      if (!out) return 0; // (never)
   } else {
      out = g->out;
      if (!out) return 0; // (never: tested above)
      // second frame - how do we dispose of the previous one?
      dispose = (g->eflags & 0x1C) >> 2;
      if ((dispose == 3) && !saved) {
         dispose = 2; // if I don't have an image to revert back to, default to the old background
      }

      if (dispose == 3) { // use previous graphic
         if (saved) // (Safe C port: always, see above; the test says so)
            for (y = g->start_y; y < g->max_y; y += g->line_size) {
               memcpy(out + (y + g->start_x), saved + (y + g->start_x), g->max_x - g->start_x);
            }
      } else if (dispose == 2) { // use background color
         for (y = g->start_y; y < g->max_y; y += g->line_size) {
            stbi_uc bg[4] = { 0, 0, 0, 0 };

            if (g->bgindex >= 0 && g->transparent < 0) {
               memcpy(bg, g->pal[g->bgindex], 3);
               bg[3] = 255;
            }
            for (x = g->start_x; x < g->max_x; ++x)
               out[y + x] = bg[x & 3];
         }
      } else {
         // This is a non-disposal case either way, just leave the pixels as they are.
      }
   }

   for (;;) {
      int tag = stbi__get8(s);
      switch (tag) {
         case 0x2C: /* Image Descriptor */
         {
            x = stbi__get16le(s);
            y = stbi__get16le(s);
            w = stbi__get16le(s);
            h = stbi__get16le(s);
            if (((x + w) > (g->w)) || ((y + h) > (g->h)))
               return stbi__err("bad Image Descriptor", "Corrupt GIF");

            g->line_size = g->w * 4;
            g->start_x = x * 4;
            g->start_y = y * g->line_size;
            g->max_x   = g->start_x + w * 4;
            g->max_y   = g->start_y + h * g->line_size;
            g->cur_x   = g->start_x;
            g->cur_y   = g->start_y;

            // if the width of the specified rectangle is 0, that means
            // we may not see *any* pixels or the image is malformed;
            // to make sure this is caught, move the current y down to
            // max_y (which is what out_gif_code checks).
            if (w == 0)
               g->cur_y = g->max_y;

            g->lflags = stbi__get8(s);

            if (g->lflags & 0x40) {
               g->step = 8 * g->line_size; // first interlaced spacing
               g->parse = 3;
            } else {
               g->step = g->line_size;
               g->parse = 0;
            }

            if (g->lflags & 0x80) {
               stbi__gif_parse_colortable(s,g->lpal, 2 << (g->lflags & 7));
               memcpy(g->color_table, g->lpal, sizeof(g->color_table));
            } else if (g->flags & 0x80) {
               memcpy(g->color_table, g->pal, sizeof(g->color_table));
            } else
               return stbi__err("missing color table", "Corrupt GIF");

            // if we have a background color set and no transparent color, first frame should clear to background
            // first frame needs to initialize the image
            if (first_frame && g->bgindex >= 0 && g->transparent < 0) {
               stbi_uc bg[4] = { 0, 0, 0, 255 };
               for (x = 0; x < 3; ++x)
                  bg[x] = g->pal[g->bgindex][x];
               for (x = 0; x < g->h * g->line_size; ++x)
                  out[x] = bg[x & 3];
            }

            return stbi__process_gif_raster(s, g);
         }

         case 0x21: // Comment Extension.
         {
            int len;
            int ext = stbi__get8(s);
            if (ext == 0xF9) { // Graphic Control Extension.
               len = stbi__get8(s);
               if (len == 4) {
                  g->eflags = stbi__get8(s);
                  g->delay = 10 * stbi__get16le(s); // delay - 1/100th of a second, saving as 1/1000ths.

                  g->transparent = stbi__get8(s);
                  if ((g->eflags & 0x01) == 0)
                     g->transparent = -1;
               } else {
                  stbi__skip(s, len);
                  break;
               }
            }
            while ((len = stbi__get8(s)) != 0) {
               stbi__skip(s, len);
            }
            break;
         }

         case 0x3B: // gif stream termination code
            return 2;

         default:
            return stbi__err("unknown code", "Corrupt GIF");
      }
   }
}

// Safe C port: the frames go into one buffer that grows (doubling), in
// order, instead of a list of frames that was copied into one buffer at the
// end; the frame to restore ("restore previous" disposal) is an offset into
// it. The delays grow beside them when asked for.
static stbi_uc *_Owned _Nullable __indexable stbi__load_gif_main(stbi__context *s, int *_Owned _Nullable __indexable *delays, int want_delays, int *x, int *y, int *z, int *comp, int req_comp)
{
   int ok = 1;
   int layers = 0;
   int stride = 0;
   int totalbytes = 0;
   int capacity = 0;     // bytes allocated for frames
   int delay_cap = 0;    // delays allocated
   int saved_offset = -1;
   stbi_uc *_Owned _Nullable __indexable frames = NULL;
   int *_Owned _Nullable __indexable delay_buf = NULL;
   stbi__gif *_Owned _Nullable g;

   // make sure we initialize everything that is passed in so we have defined values if we return
   *x = 0;
   *y = 0;
   *z = 0;
   *comp = 0;
   STBI_FREE(_Take(*delays)); // (Safe C port: the callers pass it null)

   if (!stbi__gif_test(s))
      return stbi__errpuc("not GIF", "Image is not a GIF.");

   g = calloc(1, sizeof(stbi__gif));
   if (!g)
      return stbi__errpuc("outofmem", "Out of memory");

   for (;;) {
      int r;
      stbi_uc *_Nullable pixels;
      r = stbi__gif_load_next(s, g, comp, req_comp, (saved_offset >= 0 && frames) ? frames + saved_offset : NULL);
      if (r == 0) {
         ok = 0;
         break;
      }
      if (r == 2) // end of animated gif marker
         break;
      pixels = g->out;
      if (!pixels) { ok = 0; break; } // (never: r == 1 means it is there)

      *x = g->w;
      *y = g->h;
      stride = g->w * g->h * 4;

      // we ensure g.w > 0, g.h > 0; that means totalbytes > 0 and this check
      // also guarantees that layers doesn't overflow
      if (!stbi__addints_valid(totalbytes, stride)) {
         ok = stbi__err("toobig", "Too many bytes in decoded GIF");
         break;
      }
      totalbytes += stride;

      // make room for this frame
      if (totalbytes > capacity) {
         stbi_uc *_Owned _Nullable __indexable bigger;
         int newcap = capacity > INT_MAX / 2 ? INT_MAX : capacity * 2;
         if (newcap < totalbytes) newcap = totalbytes;
         bigger = STBI_REALLOC_SIZED(frames, capacity, newcap);
         if (!bigger) {
            ok = stbi__err("outofmem", "Out of memory");
            break;
         }
         frames = bigger;
         capacity = newcap;
      }
      if (want_delays && layers >= delay_cap) {
         int *_Owned _Nullable __indexable more;
         int newcap = delay_cap ? delay_cap * 2 : 16;
         if (!stbi__mul2sizes_valid(newcap, sizeof(int))) {
            ok = stbi__err("toobig", "Too many bytes in decoded GIF");
            break;
         }
         more = STBI_REALLOC_SIZED(delay_buf, delay_cap * sizeof(int), newcap * sizeof(int));
         if (!more) {
            ok = stbi__err("outofmem", "Out of memory");
            break;
         }
         delay_buf = more;
         delay_cap = newcap;
      }

      if (frames) // (always: made above)
         memcpy(frames + layers * stride, pixels, stride);
      if (want_delays && delay_buf)
         delay_buf[layers] = g->delay;

      // if this frame is not in "restore to previous" disposal mode (which "un-paints" it),
      // it becomes the next reference frame
      if ((g->eflags & 0x1c) != 0x0c)
         saved_offset = layers * stride;
      ++layers;
   }

   // free temp decode buffer
   STBI_FREE(_Take(g->out));

   if (!ok || !frames) {
      STBI_FREE(frames);
      STBI_FREE(delay_buf);
      STBI_FREE(g);
      *z = layers;
      return NULL;
   }

   // trim to the frames, so their bounds are the image's: a write past the
   // last frame stops the program instead of landing in the spare room
   if (capacity > totalbytes) {
      stbi_uc *_Owned _Nullable __indexable fit = STBI_REALLOC_SIZED(frames, capacity, totalbytes);
      if (!fit) {
         STBI_FREE(frames);
         STBI_FREE(delay_buf);
         STBI_FREE(g);
         *z = layers;
         return stbi__errpuc("outofmem", "Out of memory");
      }
      frames = fit;
   }

   if (stbi__vertically_flip_on_load) {
      int i;
      for (i = 0; i < layers; ++i)
         stbi__vertical_flip(frames + i*stride, g->w, g->h, 4);
   }

   // do the final conversion after loading everything
   if (req_comp && req_comp != 4)
      frames = stbi__convert_format(frames, 4, req_comp, g->w, layers * g->h);

   // if conversion failed, also free delays
   if (!frames) {
      STBI_FREE(delay_buf);
   } else {
      *delays = delay_buf;
   }

   STBI_FREE(g);
   *z = layers;
   return frames;
}

static stbi_uc *_Owned _Nullable __indexable stbi__gif_load(stbi__context *s, int *x, int *y, int *_Nullable comp, int req_comp, stbi__result_info *ri)
{
   stbi_uc *_Owned _Nullable __indexable u = NULL;
   int r;
   stbi__gif *_Owned _Nullable g = calloc(1, sizeof(stbi__gif));
   if (!g)
      return stbi__errpuc("outofmem", "Out of memory");

   STBI_NOTUSED(ri);

   r = stbi__gif_load_next(s, g, comp, req_comp, NULL);
   if (r == 1) {
      u = _Take(g->out);
      *x = g->w;
      *y = g->h;

      // moved conversion to after successful load so that the same
      // can be done for multiple frames.
      if (req_comp && req_comp != 4)
         u = stbi__convert_format(u, 4, req_comp, g->w, g->h);
   } else {
      // if there was an error and we allocated an image buffer, free it!
      STBI_FREE(_Take(g->out));
   }
   STBI_FREE(g);

   return u;
}

static int stbi__gif_info(stbi__context *s, stbi_info_res *res)
{
   if (stbi__gif_info_raw(s,&res->x,&res->y,&res->comp)) {
      res->type = STBI_type_gif;
      return 1;
   }
   return 0;
}
#endif

// *************************************************************************************************
// Radiance RGBE HDR loader
// originally by Nicolas Schulz
#ifndef STBI_NO_HDR
static int stbi__hdr_test_core(stbi__context *s, const char *signature)
{
   int i;
   for (i=0; signature[i]; ++i)
      if (stbi__get8(s) != signature[i])
          return 0;
   stbi__rewind(s);
   return 1;
}

static int stbi__hdr_test(stbi__context* s)
{
   int r = stbi__hdr_test_core(s, "#?RADIANCE\n");
   stbi__rewind(s);
   if(!r) {
       r = stbi__hdr_test_core(s, "#?RGBE\n");
       stbi__rewind(s);
   }
   return r;
}

#define STBI__HDR_BUFLEN  1024
static char *stbi__hdr_gettoken(stbi__context *z, char *buffer)
{
   int len=0;
   char c = '\0';

   c = (char) stbi__get8(z);

   while (!stbi__at_eof(z) && c != '\n') {
      buffer[len++] = c;
      if (len == STBI__HDR_BUFLEN-1) {
         // flush to end of line
         while (!stbi__at_eof(z) && stbi__get8(z) != '\n')
            ;
         break;
      }
      c = (char) stbi__get8(z);
   }

   buffer[len] = 0;
   return buffer;
}

static void stbi__hdr_makelut(float explut[256], int req_comp)
{
   int k;

   explut[0] = 0.0f; // exponent 0 always gives 0.0f
   for (k = 1; k < 256; ++k) {
      explut[k] = (float) ldexp(1.0, k - (128 + 8));
      // when req_comp <= 2, we convert to grayscale instead by averaging the three channels;
      // fold the /3 into the scale factor
      if (req_comp <= 2) explut[k] /= 3.f;
   }
}

static void stbi__hdr_convert(float *output, stbi_uc *input, int req_comp, float explut[256])
{
   float scale = explut[input[3]];
   if (req_comp <= 2) {
      output[0] = (input[0] + input[1] + input[2] + 1.5f) * scale;
      if (req_comp == 2) output[1] = 1;
   } else {
      output[0] = (input[0] + 0.5f) * scale;
      output[1] = (input[1] + 0.5f) * scale;
      output[2] = (input[2] + 0.5f) * scale;
      if (req_comp == 4) output[3] = 1;
   }
}

static int stbi__hdr_load_pixels(stbi__context *s, float *hdr_data, int width, int height, int req_comp, int isrle, stbi_uc *scanline)
{
   int x,y,k;
   stbi_uc rgbe[4];
   stbi_uc count,value;
   float explut[256];

   stbi__hdr_makelut(explut, req_comp);

   // image data is stored as some number of scanlines
   for (y = 0; y < height; ++y) {
      rgbe[0] = stbi__get8(s);
      rgbe[1] = stbi__get8(s);
      rgbe[2] = stbi__get8(s);
      rgbe[3] = stbi__get8(s);
      if (!isrle || rgbe[0] != 2 || rgbe[1] != 2 || (rgbe[2] & 0x80)) {
         // data is not RLE, this was the first pixel
         isrle = 0;
         x = 0;
         for (;;) {
            stbi__hdr_convert(hdr_data+(y*width + x)*req_comp, rgbe, req_comp, explut);
            ++x;
            if (x >= width) break;
            rgbe[0] = stbi__get8(s);
            rgbe[1] = stbi__get8(s);
            rgbe[2] = stbi__get8(s);
            rgbe[3] = stbi__get8(s);
         }
         continue;
      }
      if (((rgbe[2] << 8) | rgbe[3]) != width) return stbi__err("invalid decoded scanline length", "corrupt HDR");

      for (k = 0; k < 4; ++k) {
         x = 0;
         while (x < width) {
            count = stbi__get8(s);
            if (count > 128) {
               // Run
               value = stbi__get8(s);
               count -= 128;
               if (count == 0 || width - x < count) return stbi__err("corrupt", "bad RLE data in HDR");
               while (count--) {
                  scanline[x*4 + k] = value;
                  ++x;
               }
            } else {
               // Dump
               if (count == 0 || width - x < count) return stbi__err("corrupt", "bad RLE data in HDR");
               while (count--) {
                  scanline[x*4 + k] = stbi__get8(s);
                  ++x;
               }
            }
         }
      }
      for (x=0; x < width; ++x)
         stbi__hdr_convert(hdr_data+(y*width + x)*req_comp, scanline + x*4, req_comp, explut);
   }

   return 1;
}

static float *stbi__hdr_load(stbi__context *s, int *x, int *y, int *comp, int req_comp, stbi__result_info *ri)
{
   char buffer[STBI__HDR_BUFLEN];
   char *token;
   int valid = 0;
   int width, height;
   stbi_uc *scanline = NULL;
   float *hdr_data;
   int isrle;
   const char *headerToken;
   STBI_NOTUSED(ri);

   if (req_comp < 0 || req_comp > 4)
      return stbi__errpf("bad req_comp", "Invalid number of required components");

   // Check identifier
   headerToken = stbi__hdr_gettoken(s,buffer);
   if (strcmp(headerToken, "#?RADIANCE") != 0 && strcmp(headerToken, "#?RGBE") != 0)
      return stbi__errpf("not HDR", "Corrupt HDR image");

   // Parse header
   for(;;) {
      token = stbi__hdr_gettoken(s,buffer);
      if (token[0] == 0) break;
      if (strcmp(token, "FORMAT=32-bit_rle_rgbe") == 0) valid = 1;
   }

   if (!valid)    return stbi__errpf("unsupported format", "Unsupported HDR format");

   // Parse width and height
   // can't use sscanf() if we're not using stdio!
   token = stbi__hdr_gettoken(s,buffer);
   if (strncmp(token, "-Y ", 3))  return stbi__errpf("unsupported data layout", "Unsupported HDR format");
   token += 3;
   height = (int) strtol(token, &token, 10);
   while (*token == ' ') ++token;
   if (strncmp(token, "+X ", 3))  return stbi__errpf("unsupported data layout", "Unsupported HDR format");
   token += 3;
   width = (int) strtol(token, NULL, 10);

   if (width <= 0 || width > STBI_MAX_DIMENSIONS || height <= 0 || height > STBI_MAX_DIMENSIONS) {
      return stbi__errpf("invalid size","Invalid image size (corrupt?)");
   }

   *x = width;
   *y = height;

   if (comp) *comp = 3;
   if (req_comp == 0) req_comp = 3;

   if (!stbi__mad4sizes_valid(width, height, req_comp, sizeof(float), 0))
      return stbi__errpf("too large", "HDR image is too large");

   // Read data
   hdr_data = (float *) stbi__malloc_mad4(width, height, req_comp, sizeof(float), 0);
   if (!hdr_data)
      return stbi__errpf("outofmem", "Out of memory");

   // for sizes where it's legal, assume RLE unless proven otherwise
   isrle = (width >= 8 && width < 32768);
   if (isrle) {
      scanline = (stbi_uc *) stbi__malloc_mad2(width, 4, 0);
      if (!scanline) {
         STBI_FREE(hdr_data);
         return stbi__errpf("outofmem", "Out of memory");
      }
   }

   if (!stbi__hdr_load_pixels(s, hdr_data, width, height, req_comp, isrle, scanline))
   {
      STBI_FREE(hdr_data);
      hdr_data = NULL;
   }

   if (scanline)
      STBI_FREE(scanline);

   return hdr_data;
}

static int stbi__hdr_info(stbi__context *s, stbi_info_res *res)
{
   char buffer[STBI__HDR_BUFLEN];
   char *token;
   int valid = 0, x, y;

   if (stbi__hdr_test(s) == 0) {
       stbi__rewind( s );
       return 0;
   }

   for(;;) {
      token = stbi__hdr_gettoken(s,buffer);
      if (token[0] == 0) break;
      if (strcmp(token, "FORMAT=32-bit_rle_rgbe") == 0) valid = 1;
   }

   if (!valid) {
       stbi__rewind( s );
       return 0;
   }
   token = stbi__hdr_gettoken(s,buffer);
   if (strncmp(token, "-Y ", 3)) {
       stbi__rewind( s );
       return 0;
   }
   token += 3;
   y = (int) strtol(token, &token, 10);
   while (*token == ' ') ++token;
   if (strncmp(token, "+X ", 3)) {
       stbi__rewind( s );
       return 0;
   }
   token += 3;
   x = (int) strtol(token, NULL, 10);

   res->type = STBI_type_hdr;
   res->x = x;
   res->y = y;
   res->comp = 3;
   res->is_hdr = 1;
   return 1;
}
#endif // STBI_NO_HDR

#ifndef STBI_NO_BMP
static int stbi__bmp_info(stbi__context *s, stbi_info_res *res)
{
   int p;
   stbi__bmp_data info;

   info.all_a = 255;
   p = stbi__bmp_parse_header(s, &info);
   if (p == 0) {
      stbi__rewind( s );
      return 0;
   }
   res->type = STBI_type_bmp;
   res->x = info.x;
   res->y = info.y;
   if (info.bpp == 24 && info.ma == 0xff000000)
      res->comp = 3;
   else
      res->comp = info.ma ? 4 : 3;
   return 1;
}
#endif

#ifndef STBI_NO_PSD
static int stbi__psd_info(stbi__context *s, stbi_info_res *res)
{
   int channelCount, depth, x, y;
   if (stbi__get32be(s) != 0x38425053) {
       stbi__rewind( s );
       return 0;
   }
   if (stbi__get16be(s) != 1) {
       stbi__rewind( s );
       return 0;
   }
   stbi__skip(s, 6);
   channelCount = stbi__get16be(s);
   if (channelCount < 0 || channelCount > 16) {
       stbi__rewind( s );
       return 0;
   }
   y = stbi__get32be(s);
   x = stbi__get32be(s);
   depth = stbi__get16be(s);
   if (depth != 8 && depth != 16) {
       stbi__rewind( s );
       return 0;
   }
   if (stbi__get16be(s) != 3) {
       stbi__rewind( s );
       return 0;
   }
   res->type = STBI_type_psd;
   res->x = x;
   res->y = y;
   res->comp = 4;
   res->is_16_bit = depth == 16;
   return 1;
}
#endif

// *************************************************************************************************
// Portable Gray Map and Portable Pixel Map loader
// by Ken Miller
//
// PGM: http://netpbm.sourceforge.net/doc/pgm.html
// PPM: http://netpbm.sourceforge.net/doc/ppm.html

#ifndef STBI_NO_PNM

static int      stbi__pnm_test(stbi__context *s)
{
   char p, t;
   p = (char) stbi__get8(s);
   t = (char) stbi__get8(s);
   if (p != 'P' || (t != '2' && t != '3' && t != '5' && t != '6')) {
       stbi__rewind( s );
       return 0;
   }
   return 1;
}

static int stbi__pnm_isspace(char c)
{
   return c == ' ' || c == '\t' || c == '\n' || c == '\v' || c == '\f' || c == '\r';
}

static void stbi__pnm_skip_whitespace(stbi__context *s, char *c)
{
   for (;;) {
      while (!stbi__at_eof(s) && stbi__pnm_isspace(*c))
         *c = (char) stbi__get8(s);

      if (stbi__at_eof(s) || *c != '#')
         break;

      while (!stbi__at_eof(s) && *c != '\n' && *c != '\r' )
         *c = (char) stbi__get8(s);
   }
}

static int stbi__pnm_getinteger(stbi__context *s, char *c)
{
   int value = 0;

   while (!stbi__at_eof(s) && *c >= '0' && *c <= '9') {
      value = value*10 + (*c - '0');
      *c = (char) stbi__get8(s);
      if((value > 214748364) || (value == 214748364 && *c > '7'))
          return stbi__err("integer parse overflow", "Parsing an integer in the PPM overflowed a 32-bit int");
   }

   return value;
}

static int stbi__pnm_info_internal(stbi__context *s, int *x, int *y, int *comp, int *maxv, int *isascii)
{
   int dummy;
   char c, p, t;

   if (!x) x = &dummy;
   if (!y) y = &dummy;
   if (!comp) comp = &dummy;
   if (!isascii) isascii = &dummy;

   stbi__rewind(s);
   *isascii = 0;

   // Get identifier
   p = (char) stbi__get8(s);
   t = (char) stbi__get8(s);
   if (p != 'P' || (t != '2' && t != '3' && t != '5' && t != '6')) {
       stbi__rewind(s);
       return 0;
   }

   *comp = (t == '3' || t == '6') ? 3 : 1;  // '2'/'5' is 1-component .pgm; '3'/'6' is 3-component .ppm
   *isascii = t == '2' || t == '3';

   c = (char) stbi__get8(s);
   stbi__pnm_skip_whitespace(s, &c);

   *x = stbi__pnm_getinteger(s, &c); // read width
   if(*x == 0)
       return stbi__err("invalid width", "PPM image header had zero or overflowing width");
   stbi__pnm_skip_whitespace(s, &c);

   *y = stbi__pnm_getinteger(s, &c); // read height
   if (*y == 0)
       return stbi__err("invalid width", "PPM image header had zero or overflowing width");
   stbi__pnm_skip_whitespace(s, &c);

   *maxv = stbi__pnm_getinteger(s, &c);  // read max value
   if (*maxv == 0)
       return stbi__err("invalid maxv", "PPM image header had zero maxv");
   else if (*maxv > 65535)
      return stbi__err("max value > 65535", "PPM image supports only 8-bit and 16-bit images");
   else if (*maxv > 255)
      return 16;
   else
      return 8;
}

static void *stbi__pnm_load(stbi__context *s, int *x, int *y, int *comp, int req_comp, stbi__result_info *ri)
{
   stbi_uc *out;
   int i, maxv, expected_maxv, nvals, isascii;
   int bpv; // bytes per value

   ri->bits_per_channel = stbi__pnm_info_internal(s, (int *)&s->img_x, (int *)&s->img_y, (int *)&s->img_n, &maxv, &isascii);
   if (ri->bits_per_channel == 0)
      return 0;

   if (s->img_y > STBI_MAX_DIMENSIONS) return stbi__errpuc("too large","Very large image (corrupt?)");
   if (s->img_x > STBI_MAX_DIMENSIONS) return stbi__errpuc("too large","Very large image (corrupt?)");

   *x = s->img_x;
   *y = s->img_y;
   if (comp) *comp = s->img_n;

   bpv = ri->bits_per_channel / 8;

   if (!stbi__mad4sizes_valid(s->img_n, s->img_x, s->img_y, bpv, 0))
      return stbi__errpuc("too large", "PNM too large");

   out = (stbi_uc *) stbi__malloc_mad4(s->img_n, s->img_x, s->img_y, bpv, 0);
   if (!out) return stbi__errpuc("outofmem", "Out of memory");
   nvals = s->img_n * s->img_x * s->img_y;
   if (!isascii) {
      if (!stbi__getn(s, out, nvals * bpv)) {
         STBI_FREE(out);
         return stbi__errpuc("bad PNM", "PNM file truncated");
      }
   } else {
      char c = (char) stbi__get8(s);
      for (i = 0; i < nvals; ++i) {
         int val;
         stbi__pnm_skip_whitespace(s, &c);
         val = stbi__pnm_getinteger(s, &c);
         if (val < 0) {
            STBI_FREE(out);
            return NULL; // error already set
         }
         if (val > maxv) val = maxv - 1;
         if (bpv == 1)
            out[i] = (stbi_uc)val;
         else {
            out[i*2 + 0] = (stbi_uc)(val >> 8); // BE to match binary reader, fixed up below
            out[i*2 + 1] = (stbi_uc)val;
         }
      }
   }

   // expected_maxv conversion
   expected_maxv = (bpv == 1) ? 255 : 65535;
   if (bpv == 2) {
      stbi__uint16* out16 = (stbi__uint16 *) out;
      for (i = 0; i < nvals; ++i) {
         stbi__uint32 val = (out[i*2 + 0] << 8) + out[i*2 + 1]; // BE
         if (maxv != expected_maxv) {
            if (val >= (stbi__uint32)maxv) val = maxv - 1;
            val = (val * expected_maxv) / maxv;
         }
         out16[i] = (stbi__uint16)val;
      }
   } else if (maxv != expected_maxv) {
      for (i = 0; i < nvals; ++i) {
         int val = out[i];
         if (val >= maxv) val = maxv - 1;
         out[i] = (stbi_uc)((val * expected_maxv) / maxv);
      }
   }

   if (req_comp && req_comp != s->img_n) {
      if (bpv == 2) {
         out = (stbi_uc *) stbi__convert_format16((stbi__uint16 *) out, s->img_n, req_comp, s->img_x, s->img_y);
      } else {
         out = stbi__convert_format(out, s->img_n, req_comp, s->img_x, s->img_y);
      }
   }
   return out;
}

static int stbi__pnm_info(stbi__context *s, stbi_info_res *res)
{
   int maxv;
   int bits = stbi__pnm_info_internal(s, &res->x, &res->y, &res->comp, &maxv, NULL);
   if (bits) {
      res->type = STBI_type_pnm;
      res->is_16_bit = bits == 16;
      return 1;
   } else {
      return 0;
   }
}
#endif

static stbi_info_res stbi__info2_main(stbi__context *s)
{
   stbi_info_res res;
   memset(&res, 0, sizeof(res));

   #ifndef STBI_NO_JPEG
   if (stbi__jpeg_info(s, &res)) return res;
   #endif

   #ifndef STBI_NO_PNG
   if (stbi__png_info(s, &res)) return res;
   #endif

   #ifndef STBI_NO_GIF
   if (stbi__gif_info(s, &res)) return res;
   #endif

   #ifndef STBI_NO_BMP
   if (stbi__bmp_info(s, &res)) return res;
   #endif

   #ifndef STBI_NO_PSD
   if (stbi__psd_info(s, &res)) return res;
   #endif

   #ifndef STBI_NO_PNM
   if (stbi__pnm_info(s, &res)) return res;
   #endif

   #ifndef STBI_NO_HDR
   if (stbi__hdr_info(s, &res)) return res;
   #endif

   // test tga last because it's a crappy test!
   #ifndef STBI_NO_TGA
   if (stbi__tga_info(s, &res)) return res;
   #endif

   res.type = STBI_type_unsupported;
   stbi__err("unknown image type", "Image not of any known type, or corrupt");
   return res;
}

static int stbi__info_main(stbi__context *s, int *_Nullable x, int *_Nullable y, int *_Nullable comp)
{
   stbi_info_res res = stbi__info2_main(s);
   if (res.type == STBI_type_unsupported) return 0;
   if (x) *x = res.x;
   if (y) *y = res.y;
   if (comp) *comp = res.comp;
   return 1;
}

#ifndef STBI_NO_STDIO
STBIDEF int stbi_info(char const *filename, int *x, int *y, int *comp)
{
    FILE *f = stbi__fopen(filename, "rb");
    int result;
    if (!f) return stbi__err("can't fopen", "Unable to open file");
    result = stbi_info_from_file(f, x, y, comp);
    fclose(f);
    return result;
}

STBIDEF int stbi_info_from_file(FILE *f, int *x, int *y, int *comp)
{
   int r;
   stbi__context s;
   long pos = ftell(f);
   stbi__start_file(&s, f);
   r = stbi__info_main(&s,x,y,comp);
   fseek(f,pos,SEEK_SET);
   return r;
}

STBIDEF stbi_info_res stbi_info2(char const *filename)
{
   stbi_info_res res;
   FILE *f = stbi__fopen(filename, "rb");
   if (!f) {
      stbi__err("can't fopen", "Unable to open file");
      memset(&res,0,sizeof(res));
      return res;
   }
   res = stbi_info2_from_file(f);
   fclose(f);
   return res;
}

STBIDEF stbi_info_res stbi_info2_from_file(FILE *f)
{
   stbi_info_res res;
   stbi__context s;
   long pos = ftell(f);
   stbi__start_file(&s, f);
   res = stbi__info2_main(&s);
   fseek(f,pos,SEEK_SET);
   return res;
}

STBIDEF int stbi_is_16_bit(char const *filename)
{
    FILE *f = stbi__fopen(filename, "rb");
    int result;
    if (!f) return stbi__err("can't fopen", "Unable to open file");
    result = stbi_is_16_bit_from_file(f);
    fclose(f);
    return result;
}

STBIDEF int stbi_is_16_bit_from_file(FILE *f)
{
   stbi_info_res r;
   stbi__context s;
   long pos = ftell(f);
   stbi__start_file(&s, f);
   r = stbi__info2_main(&s);
   stbi__stop(&s);
   fseek(f,pos,SEEK_SET);
   return r.type != STBI_type_unsupported && r.is_16_bit;
}
#endif // !STBI_NO_STDIO


STBIDEF int stbi_info_from_memory(stbi_uc const *__counted_by(len) buffer, int len, int *_Nullable x, int *_Nullable y, int *_Nullable comp)
{
   stbi__context s = stbi__start_mem(buffer,len);
   return stbi__info_main(&s,x,y,comp);
}

STBIDEF stbi_info_res stbi_info2_from_memory(stbi_uc const *__counted_by(len) buffer, int len)
{
   stbi__context s = stbi__start_mem(buffer,len);
   return stbi__info2_main(&s);
}

STBIDEF int stbi_is_16_bit_from_memory(stbi_uc const *__counted_by(len) buffer, int len)
{
   stbi__context s = stbi__start_mem(buffer,len);
   stbi_info_res r;
   r = stbi__info2_main(&s);
   return r.type != STBI_type_unsupported && r.is_16_bit;
}

#endif // STB_IMAGE_IMPLEMENTATION

/*
   revision history:
      2.23  (2019-08-11) fix clang static analysis warning
      2.22  (2019-03-04) gif fixes, fix warnings
      2.21  (2019-02-25) fix typo in comment
      2.20  (2019-02-07) support utf8 filenames in Windows; fix warnings and platform ifdefs
      2.19  (2018-02-11) fix warning
      2.18  (2018-01-30) fix warnings
      2.17  (2018-01-29) bugfix, 1-bit BMP, 16-bitness query, fix warnings
      2.16  (2017-07-23) all functions have 16-bit variants; optimizations; bugfixes
      2.15  (2017-03-18) fix png-1,2,4; all Imagenet JPGs; no runtime SSE detection on GCC
      2.14  (2017-03-03) remove deprecated STBI_JPEG_OLD; fixes for Imagenet JPGs
      2.13  (2016-12-04) experimental 16-bit API, only for PNG so far; fixes
      2.12  (2016-04-02) fix typo in 2.11 PSD fix that caused crashes
      2.11  (2016-04-02) 16-bit PNGS; enable SSE2 in non-gcc x64
                         RGB-format JPEG; remove white matting in PSD;
                         allocate large structures on the stack;
                         correct channel count for PNG & BMP
      2.10  (2016-01-22) avoid warning introduced in 2.09
      2.09  (2016-01-16) 16-bit TGA; comments in PNM files; STBI_REALLOC_SIZED
      2.20  (2019-02-07) support utf8 filenames in Windows; fix warnings and platform ifdefs
      2.19  (2018-02-11) fix warning
      2.18  (2018-01-30) fix warnings
      2.17  (2018-01-29) change sbti__shiftsigned to avoid clang -O2 bug
                         1-bit BMP
                         *_is_16_bit api
                         avoid warnings
      2.16  (2017-07-23) all functions have 16-bit variants;
                         STBI_NO_STDIO works again;
                         compilation fixes;
                         fix rounding in unpremultiply;
                         optimize vertical flip;
                         disable raw_len validation;
                         documentation fixes
      2.15  (2017-03-18) fix png-1,2,4 bug; now all Imagenet JPGs decode;
                         warning fixes; disable run-time SSE detection on gcc;
                         uniform handling of optional "return" values;
                         thread-safe initialization of zlib tables
      2.14  (2017-03-03) remove deprecated STBI_JPEG_OLD; fixes for Imagenet JPGs
      2.13  (2016-11-29) add 16-bit API, only supported for PNG right now
      2.12  (2016-04-02) fix typo in 2.11 PSD fix that caused crashes
      2.11  (2016-04-02) allocate large structures on the stack
                         remove white matting for transparent PSD
                         fix reported channel count for PNG & BMP
                         re-enable SSE2 in non-gcc 64-bit
                         support RGB-formatted JPEG
                         read 16-bit PNGs (only as 8-bit)
      2.10  (2016-01-22) avoid warning introduced in 2.09 by STBI_REALLOC_SIZED
      2.09  (2016-01-16) allow comments in PNM files
                         16-bit-per-pixel TGA (not bit-per-component)
                         info() for TGA could break due to .hdr handling
                         info() for BMP to shares code instead of sloppy parse
                         can use STBI_REALLOC_SIZED if allocator doesn't support realloc
                         code cleanup
      2.08  (2015-09-13) fix to 2.07 cleanup, reading RGB PSD as RGBA
      2.07  (2015-09-13) fix compiler warnings
                         partial animated GIF support
                         limited 16-bpc PSD support
                         #ifdef unused functions
                         bug with < 92 byte PIC,PNM,HDR,TGA
      2.06  (2015-04-19) fix bug where PSD returns wrong '*comp' value
      2.05  (2015-04-19) fix bug in progressive JPEG handling, fix warning
      2.04  (2015-04-15) try to re-enable SIMD on MinGW 64-bit
      2.03  (2015-04-12) extra corruption checking (mmozeiko)
                         stbi_set_flip_vertically_on_load (nguillemot)
                         fix NEON support; fix mingw support
      2.02  (2015-01-19) fix incorrect assert, fix warning
      2.01  (2015-01-17) fix various warnings; suppress SIMD on gcc 32-bit without -msse2
      2.00b (2014-12-25) fix STBI_MALLOC in progressive JPEG
      2.00  (2014-12-25) optimize JPG, including x86 SSE2 & NEON SIMD (ryg)
                         progressive JPEG (stb)
                         PGM/PPM support (Ken Miller)
                         STBI_MALLOC,STBI_REALLOC,STBI_FREE
                         GIF bugfix -- seemingly never worked
                         STBI_NO_*, STBI_ONLY_*
      1.48  (2014-12-14) fix incorrectly-named assert()
      1.47  (2014-12-14) 1/2/4-bit PNG support, both direct and paletted (Omar Cornut & stb)
                         optimize PNG (ryg)
                         fix bug in interlaced PNG with user-specified channel count (stb)
      1.46  (2014-08-26)
              fix broken tRNS chunk (colorkey-style transparency) in non-paletted PNG
      1.45  (2014-08-16)
              fix MSVC-ARM internal compiler error by wrapping malloc
      1.44  (2014-08-07)
              various warning fixes from Ronny Chevalier
      1.43  (2014-07-15)
              fix MSVC-only compiler problem in code changed in 1.42
      1.42  (2014-07-09)
              don't define _CRT_SECURE_NO_WARNINGS (affects user code)
              fixes to stbi__cleanup_jpeg path
              added STBI_ASSERT to avoid requiring assert.h
      1.41  (2014-06-25)
              fix search&replace from 1.36 that messed up comments/error messages
      1.40  (2014-06-22)
              fix gcc struct-initialization warning
      1.39  (2014-06-15)
              fix to TGA optimization when req_comp != number of components in TGA;
              fix to GIF loading because BMP wasn't rewinding (whoops, no GIFs in my test suite)
              add support for BMP version 5 (more ignored fields)
      1.38  (2014-06-06)
              suppress MSVC warnings on integer casts truncating values
              fix accidental rename of 'skip' field of I/O
      1.37  (2014-06-04)
              remove duplicate typedef
      1.36  (2014-06-03)
              convert to header file single-file library
              if de-iphone isn't set, load iphone images color-swapped instead of returning NULL
      1.35  (2014-05-27)
              various warnings
              fix broken STBI_SIMD path
              fix bug where stbi_load_from_file no longer left file pointer in correct place
              fix broken non-easy path for 32-bit BMP (possibly never used)
              TGA optimization by Arseny Kapoulkine
      1.34  (unknown)
              use STBI_NOTUSED in stbi__resample_row_generic(), fix one more leak in tga failure case
      1.33  (2011-07-14)
              make stbi_is_hdr work in STBI_NO_HDR (as specified), minor compiler-friendly improvements
      1.32  (2011-07-13)
              support for "info" function for all supported filetypes (SpartanJ)
      1.31  (2011-06-20)
              a few more leak fixes, bug in PNG handling (SpartanJ)
      1.30  (2011-06-11)
              added ability to load files via callbacks to accomidate custom input streams (Ben Wenger)
              removed deprecated format-specific test/load functions
              removed support for installable file formats (stbi_loader) -- would have been broken for IO callbacks anyway
              error cases in bmp and tga give messages and don't leak (Raymond Barbiero, grisha)
              fix inefficiency in decoding 32-bit BMP (David Woo)
      1.29  (2010-08-16)
              various warning fixes from Aurelien Pocheville
      1.28  (2010-08-01)
              fix bug in GIF palette transparency (SpartanJ)
      1.27  (2010-08-01)
              cast-to-stbi_uc to fix warnings
      1.26  (2010-07-24)
              fix bug in file buffering for PNG reported by SpartanJ
      1.25  (2010-07-17)
              refix trans_data warning (Won Chun)
      1.24  (2010-07-12)
              perf improvements reading from files on platforms with lock-heavy fgetc()
              minor perf improvements for jpeg
              deprecated type-specific functions so we'll get feedback if they're needed
              attempt to fix trans_data warning (Won Chun)
      1.23    fixed bug in iPhone support
      1.22  (2010-07-10)
              removed image *writing* support
              stbi_info support from Jetro Lauha
              GIF support from Jean-Marc Lienher
              iPhone PNG-extensions from James Brown
              warning-fixes from Nicolas Schulz and Janez Zemva (i.stbi__err. Janez (U+017D)emva)
      1.21    fix use of 'stbi_uc' in header (reported by jon blow)
      1.20    added support for Softimage PIC, by Tom Seddon
      1.19    bug in interlaced PNG corruption check (found by ryg)
      1.18  (2008-08-02)
              fix a threading bug (local mutable static)
      1.17    support interlaced PNG
      1.16    major bugfix - stbi__convert_format converted one too many pixels
      1.15    initialize some fields for thread safety
      1.14    fix threadsafe conversion bug
              header-file-only version (#define STBI_HEADER_FILE_ONLY before including)
      1.13    threadsafe
      1.12    const qualifiers in the API
      1.11    Support installable IDCT, colorspace conversion routines
      1.10    Fixes for 64-bit (don't use "unsigned long")
              optimized upsampling by Fabian "ryg" Giesen
      1.09    Fix format-conversion for PSD code (bad global variables!)
      1.08    Thatcher Ulrich's PSD code integrated by Nicolas Schulz
      1.07    attempt to fix C++ warning/errors again
      1.06    attempt to fix C++ warning/errors again
      1.05    fix TGA loading to return correct *comp and use good luminance calc
      1.04    default float alpha is 1, not 255; use 'void *' for stbi_image_free
      1.03    bugfixes to STBI_NO_STDIO, STBI_NO_HDR
      1.02    support for (subset of) HDR files, float interface for preferred access to them
      1.01    fix bug: possible bug in handling right-side up bmps... not sure
              fix bug: the stbi__bmp_load() and stbi__tga_load() functions didn't work at all
      1.00    interface to zlib that skips zlib header
      0.99    correct handling of alpha in palette
      0.98    TGA loader by lonesock; dynamically add loaders (untested)
      0.97    jpeg errors on too large a file; also catch another malloc failure
      0.96    fix detection of invalid v value - particleman@mollyrocket forum
      0.95    during header scan, seek to markers in case of padding
      0.94    STBI_NO_STDIO to disable stdio usage; rename all #defines the same
      0.93    handle jpegtran output; verbose errors
      0.92    read 4,8,16,24,32-bit BMP files of several formats
      0.91    output 24-bit Windows 3.0 BMP files
      0.90    fix a few more warnings; bump version number to approach 1.0
      0.61    bugfixes due to Marc LeBlanc, Christopher Lloyd
      0.60    fix compiling as c++
      0.59    fix warnings: merge Dave Moore's -Wall fixes
      0.58    fix bug: zlib uncompressed mode len/nlen was wrong endian
      0.57    fix bug: jpg last huffman symbol before marker was >9 bits but less than 16 available
      0.56    fix bug: zlib uncompressed mode len vs. nlen
      0.55    fix bug: restart_interval not initialized to 0
      0.54    allow NULL for 'int *comp'
      0.53    fix bug in png 3->4; speedup png decoding
      0.52    png handles req_comp=3,4 directly; minor cleanup; jpeg comments
      0.51    obey req_comp requests, 1-component jpegs return as 1-component,
              on 'test' only check type, not whether we support this variant
      0.50  (2006-11-19)
              first released version
*/


/*
------------------------------------------------------------------------------
This software is available under 2 licenses -- choose whichever you prefer.
------------------------------------------------------------------------------
ALTERNATIVE A - MIT License
Copyright (c) 2017 Sean Barrett
Permission is hereby granted, free of charge, to any person obtaining a copy of
this software and associated documentation files (the "Software"), to deal in
the Software without restriction, including without limitation the rights to
use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies
of the Software, and to permit persons to whom the Software is furnished to do
so, subject to the following conditions:
The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.
THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
------------------------------------------------------------------------------
ALTERNATIVE B - Public Domain (www.unlicense.org)
This is free and unencumbered software released into the public domain.
Anyone is free to copy, modify, publish, use, compile, sell, or distribute this
software, either in source code form or as a compiled binary, for any purpose,
commercial or non-commercial, and by any means.
In jurisdictions that recognize copyright laws, the author or authors of this
software dedicate any and all copyright interest in the software to the public
domain. We make this dedication for the benefit of the public at large and to
the detriment of our heirs and successors. We intend this dedication to be an
overt act of relinquishment in perpetuity of all present and future rights to
this software under copyright law.
THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN
ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION
WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
------------------------------------------------------------------------------
*/
