/* FFmpeg's demuxer contexts: avformat_open_input(&ic, ...) makes one in a
   null ic, and avformat_close_input(&ic) frees it with everything it holds
   and leaves ic null. Line numbers are FFmpeg 9.0's libavformat/avformat.h. */
/* The types files avformat.h reaches are included first, from here (see
   libavcodec/avcodec.h for why). */
#pragma once
#include <libavcodec/avcodec.h>
#include <libavcodec/packet.h>
#include <libavutil/frame.h>
#include_next <libavformat/avformat.h>
#pragma clang safe_c types

/* :2567 "Close an opened input AVFormatContext. Free it and all its contents
   and set *s to NULL." */
void avformat_close_input(AVFormatContext *_Owned _Nullable *_Empties s);

/* :2261 ps "May be a pointer to NULL, in which case an AVFormatContext is
   allocated by this function and written into ps. Note that a user-supplied
   AVFormatContext will be freed on failure and its pointer set to NULL."
   :2274 "on failure: frees ps, sets its pointer to NULL". So *ps is an owner
   in and out: taken, and on success a context the caller must close.
   :2269 options "May be NULL"; it is replaced with a new dictionary, which is
   not described here, so a program passes NULL (a non-null one is
   _Unchecked and can only be built in trusted code). */
int avformat_open_input(AVFormatContext *_Owned _Nullable *ps,
                        const char *__null_terminated url,
                        const AVInputFormat *_Nullable fmt,
                        AVDictionary *_Unchecked _Nullable *_Nullable options);

/* :2291 options "If non-NULL, an ic.nb_streams long array of pointers to
   dictionaries". That length is not a parameter, so it cannot be said here;
   options is _Unchecked and a program passes NULL. Frees nothing, keeps
   nothing of the caller's. */
int avformat_find_stream_info(AVFormatContext *ic,
                              AVDictionary *_Unchecked _Nullable *_Nullable options);

/* :2351 "the non-negative stream number in case of success" (< nb_streams),
   else a negative AVERROR. :2347 decoder_ret "if non-NULL, returns the decoder"
   (one of FFmpeg's static codec tables); _Unchecked, so a program passes NULL
   and calls avcodec_find_decoder itself. */
int av_find_best_stream(AVFormatContext *ic, enum AVMediaType type,
                        int wanted_stream_nb, int related_stream,
                        const struct AVCodec *_Unchecked _Nullable *_Nullable decoder_ret,
                        int flags);

/* :2374 "On success, the returned packet is reference-counted ... The packet
   must be freed with av_packet_unref() when it is no longer needed."
   :2390 "pkt ... must not contain data that needs to be freed." The packet
   is the caller's (made by av_packet_alloc); this fills it, keeps neither
   pointer. Forgetting av_packet_unref leaks the packet's buffer: that is
   inside FFmpeg's refcounts, which no annotation here reaches. */
int av_read_frame(AVFormatContext *s, AVPacket *pkt);
