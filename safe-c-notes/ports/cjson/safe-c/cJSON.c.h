/* What Safe C is told about cJSON.c's own static functions. Passed with
 * '-include' for cJSON.c only. */
#include <stddef.h>
#include "../safec.h"
#pragma clang safe_c types

struct internal_hooks;

static void release(const struct internal_hooks * const hooks, void *_Owned _Nullable __sized_by_or_null(0) pointer);
