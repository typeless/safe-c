/* FFmpeg's packets: made by av_packet_alloc, freed by av_packet_free(&p),
   which leaves p null. */
#pragma once
#include_next <libavcodec/packet.h>
#pragma clang safe_c types

void av_packet_free(AVPacket *_Owned _Nullable *_Empties pkt);
AVPacket *_Owned _Nullable av_packet_alloc(void)
    __attribute__((malloc(av_packet_free, 1)));

/* packet.h:869 "Unreference the buffer referenced by the packet and reset
   the remaining packet fields to their default values." The packet itself
   stays the caller's. */
void av_packet_unref(AVPacket *pkt);
