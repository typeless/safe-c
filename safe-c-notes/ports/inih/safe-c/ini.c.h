/* What Safe C is told about ini.c's own structs and static functions.
 * Passed with '-include' for ini.c only. */
#include <stddef.h>
#include <stdio.h>
#include "../safec.h"
#include "../ini.h"
#pragma clang safe_c types

struct _View ini_source {
    int kind;
    ini_reader _Nullable reader;
    void* _Nullable stream;
    FILE* _Nullable file;
    const char* _Nullable __counted_by_or_null(length) string;
    size_t length;
    size_t offset;
} _Invariant(offset <= length);

static char *__bidi_indexable ini_strncpy0(char *__counted_by(size) dest, const char *__bidi_indexable src, size_t size) _Pre(0 < size);
