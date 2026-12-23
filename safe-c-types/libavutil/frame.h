/* FFmpeg's frames: made by av_frame_alloc, freed by av_frame_free(&f), which
   leaves f null. The data planes (data[i], linesize[i] bytes per row) are not
   annotated, so code that reads them goes in an '__unsafe' function. */
#pragma once
#include_next <libavutil/frame.h>
#pragma clang safe_c types

void av_frame_free(AVFrame *_Owned _Nullable *_Empties frame);
AVFrame *_Owned _Nullable av_frame_alloc(void)
    __attribute__((malloc(av_frame_free, 1)));

/* frame.h:886 "Unreference all the buffers referenced by frame and reset the
   frame fields." The frame itself stays the caller's. */
void av_frame_unref(AVFrame *frame);

/* av_frame_get_buffer is left out: frame.h:902 needs format, width and height
   set first, and :910 "if frame already has been allocated, calling this
   function will leak memory. In addition, undefined behavior can occur",
   neither of which a contract can require (contract review 2026-11-30). A
   small '__unsafe' function that sets the fields and calls it once does. */
