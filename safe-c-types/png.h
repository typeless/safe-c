/* libpng, the part that is sound to describe. Line numbers are libpng 1.6's
   png.h. Left out, and why:
   - png_image_finish_read: the buffer must be PNG_IMAGE_BUFFER_SIZE(image,
     row_stride) bytes, a product of fields of the png_image (an anonymous
     struct a types file cannot restate) that the caller may change after
     png_image_begin_read, so it cannot be a __sized_by.
   - the classic API (png_create_read_struct, png_init_io, png_read_row ...):
     png_read_row's row size is png_get_rowbytes(), not a parameter, png_init_io
     and png_set_read_fn keep the FILE* / io pointer inside the png struct, and
     errors longjmp through png_jmpbuf. A program that needs it goes in a
     '__unsafe' function. */
#pragma once
#include_next <png.h>
#pragma clang safe_c types

/* :920 a number. */
png_uint_32 png_access_version_number(void);

/* :934 "Check sig[start] through sig[start + num_to_check - 1] to see if it's
   a PNG file. Returns zero if the supplied bytes match the 8-byte PNG
   signature". sig is the start of the file's bytes, so it must reach
   start + num_to_check (libpng clamps that to 8, so this is never looser). */
int png_sig_cmp(png_const_bytep __counted_by(start + num_to_check) sig,
                size_t start, size_t num_to_check);

/* :3238 "The PNG header is read from the given memory buffer." The png_image
   keeps this pointer and reads it again in png_image_finish_read, which a
   types file cannot say, so only storage that lasts the whole program
   (a global array, a string literal) is accepted. A program that only wants
   the dimensions calls this, reads image.width and image.height, and calls
   png_image_free. */
int png_image_begin_read_from_memory(png_imagep image,
                                     png_const_voidp _Static __sized_by(size) memory,
                                     size_t size);

/* :3278 "Free any data allocated by libpng in image->opaque, setting the
   pointer to NULL. May be called at any time after the structure is
   initialized." The png_image itself is the caller's. */
void png_image_free(png_imagep image);
