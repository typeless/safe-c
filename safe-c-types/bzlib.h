/* bzip2's one-shot buffer API. bz_stream is an anonymous struct in bzlib.h
   (typedef struct {...} bz_stream), which a types file cannot restate by name,
   so the streaming calls (BZ2_bzCompress, BZ2_bzDecompress) are left out:
   without a described next_in/avail_in they have no contract. */
#pragma once
#include_next <bzlib.h>
#pragma clang safe_c types

/* bzlib.c returns its BZ_VERSION literal. */
const char *_Static BZ2_bzlibVersion(void);

/* bzip2 manual, BZ2_bzBuffToBuffCompress: "dest ... *destLen is the size of
   the buffer, and on return the number of bytes written; source is sourceLen
   bytes"; a full destination gives BZ_OUTBUFF_FULL, nothing is written past
   it. Neither buffer is kept. Same shape as zlib's compress. */
int BZ2_bzBuffToBuffCompress(char *__counted_by(*destLen) dest,
                             unsigned int *destLen,
                             char *__counted_by(sourceLen) source,
                             unsigned int sourceLen,
                             int blockSize100k, int verbosity, int workFactor);

/* BZ2_bzBuffToBuffDecompress: same contract for dest and source; a full
   destination gives BZ_OUTBUFF_FULL. */
int BZ2_bzBuffToBuffDecompress(char *__counted_by(*destLen) dest,
                               unsigned int *destLen,
                               char *__counted_by(sourceLen) source,
                               unsigned int sourceLen,
                               int small, int verbosity);
