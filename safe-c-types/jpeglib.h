/* libjpeg(-turbo)'s decompressor, up to the image header and dimensions.
   Line numbers are libjpeg-turbo 3's jpeglib.h. The jpeg_decompress_struct
   and its error manager are the caller's own storage. Left out, and why:
   - jpeg_read_scanlines, jpeg_read_raw_data and the compressor's
     jpeg_write_scanlines: each row pointer must reach output_width *
     output_components samples (fields of cinfo), a size the row-pointer array's
     element type cannot carry, so a buffer too small would be written past the
     end with nothing to catch it.
   - jpeg_stdio_src/dest: cinfo keeps the FILE* and reads it later.
   - jpeg_mem_dest: it keeps the address of the caller's pointer and size and
     reallocates *outbuffer later.
   - the error manager's callbacks (error_exit, output_message): user code.
   Setting cinfo.err = jpeg_std_error(&jerr) stores a pointer in libjpeg's own
   struct, which Safe C reads as handing over an owner, and restating the struct
   with 'err' as '_Unchecked' does not lift that, so a program does that one
   assignment in a small '__unsafe' function. */
#pragma once
#include_next <jpeglib.h>
#pragma clang safe_c types

/* :959 "Default error-management setup": fills err and returns it. */
struct jpeg_error_mgr *jpeg_std_error(struct jpeg_error_mgr *err);

/* :974-980 "you must set up the error-manager BEFORE calling jpeg_create_xxx".
   The struct is the caller's; destroy releases what create allocated for it,
   not the struct. */
/* jpeg_CreateDecompress is left out: it needs cinfo.err set first, which no
   contract here can require, and without it libjpeg follows a null pointer
   (memory round 13). The small '__unsafe' function that sets err calls it
   too, so one place promises both. */
/* Every call that takes the decompressor is left out too: each needs one
   jpeg_CreateDecompress made first, and libjpeg follows a null pointer in a
   struct that was never created (contract review 2026-11-30, a zeroed cinfo
   passed to jpeg_mem_src). The '__unsafe' function that creates it drives it:
   jpeg_mem_src, jpeg_read_header, jpeg_start_decompress,
   jpeg_finish_decompress and jpeg_destroy_decompress. */

/* No pointers, and any thread may call them. Computes from its argument alone. */
int jpeg_quality_scaling(int);
