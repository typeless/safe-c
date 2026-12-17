#include <pthread.h>
#include <stdlib.h>
#include "safec.h"

int pick(pthread_t t, int *__counted_by(8) a, long *_Owned _Nullable blk) {
  char *c = &t->__opaque[156];
  c[0] = 3;
  free(blk);
  return a[c[0]];
}

int checked_caller(int *__counted_by(8) a, long *_Owned _Nullable blk) {
  return pick(pthread_self(), a, blk);
}

__unsafe static struct _opaque_pthread_t *_Static self(void) {
  __unsafe { return pthread_self(); }
}

int unsafe_caller(int *__counted_by(8) a, long *_Owned _Nullable blk) {
  return pick(self(), a, blk);
}
