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

static char *__bidi_indexable ini_rstrip(char *__bidi_indexable s, char *__bidi_indexable end)
    _Writes(end);
static char *__bidi_indexable ini_lskip(char *__bidi_indexable s)
    _Writes();
static char *__bidi_indexable ini_find_chars_or_comment(char *__bidi_indexable s, const char *_Nullable chars)
    _Writes();
static char *__bidi_indexable ini_strncpy0(char *__counted_by(size) dest, const char *__bidi_indexable src, size_t size)
    _Pre(0 < size) _Post(_Terminated(return)) _Writes(dest);
static int ini_read_line(struct ini_source *src, char *__counted_by(num) str _Noescape, int num)
    _Post(return == 0 || _Terminated(str));
