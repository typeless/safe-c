/* What Safe C is told about puff.c's own structs and static functions.
 * Passed with '-include' for puff.c only. */
#include "../safec.h"
#pragma clang safe_c types

struct _View state {
    unsigned char *_Nullable __counted_by_or_null(outlen) out;
    unsigned long outlen;
    unsigned long outcnt;
    const unsigned char *__counted_by(inlen) in;
    unsigned long inlen;
    unsigned long incnt;
    int bitbuf;
    int bitcnt;
    int eof;
} _Invariant(incnt <= inlen && 0 <= bitcnt && bitcnt <= 7);

static int bits(struct state *s, int need) _Pre(0 <= need && need <= 13) _Post(0 <= return && return <= 8191);
