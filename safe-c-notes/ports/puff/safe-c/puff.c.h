#include "../safec.h"
struct state;
static int bits(struct state *s, int need) _Pre(0 <= need && need <= 13) _Post(0 <= return && return <= 8191);
