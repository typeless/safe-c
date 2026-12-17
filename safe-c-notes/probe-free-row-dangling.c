#include <stdlib.h>
#include "safec.h"

long read_after_free(void) {
  long *_Owned _Nullable p = malloc(sizeof(long));
  if (!p)
    return 0;
  long *q = p;
  *q = 3;
  free(p);
  return *q;
}

long free_owner(long *_Owned o, long *n) {
  *n = 3;
  free(o);
  return *n;
}

long pass_owner_and_alias(void) {
  long *_Owned _Nullable o = malloc(sizeof(long));
  if (!o)
    return 0;
  long *n = o;
  return free_owner(o, n);
}

struct longs {
  size_t cap;
  long *_Owned _Nullable __counted_by(cap) p;
};

long drop(struct longs *v, long *e) {
  *e = 3;
  free(_Take(v->p));
  return *e;
}

long pass_struct_and_element(struct longs *v) {
  if (!v->p || v->cap < 1)
    return 0;
  return drop(v, &v->p[0]);
}
