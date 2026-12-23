/* FFmpeg's codec contexts: made by avcodec_alloc_context3, freed by
   avcodec_free_context(&c), which leaves c null. Codecs are FFmpeg's own
   static tables. */
/* Each types file avcodec.h reaches is included first, from here: FFmpeg's
   header would reach "packet.h" in its own directory, skipping the types
   file. */
#pragma once
#include <libavcodec/packet.h>
#include <libavutil/frame.h>
#include_next <libavcodec/avcodec.h>
#pragma clang safe_c types

const AVCodec *_Static _Nullable avcodec_find_decoder(enum AVCodecID id);
const AVCodec *_Static _Nullable avcodec_find_encoder(enum AVCodecID id);
void avcodec_free_context(AVCodecContext *_Owned _Nullable *_Empties avctx);
AVCodecContext *_Owned _Nullable avcodec_alloc_context3(const AVCodec *_Nullable codec)
    __attribute__((malloc(avcodec_free_context, 1)));
int avcodec_open2(AVCodecContext *avctx, const AVCodec *_Nullable codec,
                  AVDictionary *_Unchecked _Nullable *_Nullable options);
int avcodec_send_packet(AVCodecContext *avctx, const AVPacket *_Nullable avpkt);
int avcodec_receive_frame(AVCodecContext *avctx, AVFrame *frame);

/* avcodec.h:2161 "Fill the codec context based on the values from the
   supplied codec parameters. Any allocated fields in codec ... are freed and
   replaced with duplicates" of par's: it copies par, keeps no pointer to it. */
int avcodec_parameters_to_context(AVCodecContext *codec,
                                  const struct AVCodecParameters *par);
