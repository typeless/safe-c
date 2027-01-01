/* What Safe C is told about cJSON.c's own structs and static functions.
 * Passed with '-include' for cJSON.c only. */
#include <stddef.h>
#include "../safec.h"
#include "../cJSON.h"
#pragma clang safe_c types

struct internal_hooks;

struct _View parse_buffer
{
    const unsigned char *__counted_by(length) content;
    size_t length;
    size_t offset;
    size_t depth;
} _Invariant(offset <= length);

static void release(const struct internal_hooks * const hooks, void *_Owned _Nullable __sized_by_or_null(0) pointer);
static cJSON *_Owned _Nullable cJSON_New_Item(const struct internal_hooks * const hooks) _Writes();
static unsigned char *_Owned _Nullable __counted_by_or_null(size) allocate_bytes(const struct internal_hooks * const hooks, size_t size) _Writes();
static unsigned char *_Owned _Nullable __counted_by_or_null(size) reallocate_bytes(const struct internal_hooks * const hooks, unsigned char *_Owned _Nullable __counted_by_or_null(0) pointer, size_t size);
static char *_Owned __null_terminated end_string(unsigned char *_Owned __counted_by(length + 1) bytes, size_t length) _Writes(bytes);
static unsigned char utf16_literal_to_utf8(const unsigned char *__counted_by(input_length) const input_pointer, const size_t input_length, unsigned char *__counted_by(4) const output, unsigned char *output_length) _Pre(6 <= input_length) _Writes(output, output_length);
static unsigned parse_hex4(const unsigned char *__counted_by(4) const input) _Writes();
static size_t skip_oneline_comment(const char *__bidi_indexable const json, size_t start) _Pre(_Terminated(json + start + 2)) _Post(start + 2 <= return && _Terminated(json + return)) _Writes();
static size_t skip_multiline_comment(const char *__bidi_indexable const json, size_t start) _Pre(_Terminated(json + start + 2)) _Post(start + 2 <= return && _Terminated(json + return)) _Writes();
static size_t minify_string(char *__bidi_indexable const json, size_t start, size_t output) _Pre(output <= start && _Terminated(json + start + 1)) _Post(start + 1 <= return && _Terminated(json + return)) _Writes(json);
