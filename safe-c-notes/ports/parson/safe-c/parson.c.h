/* What Safe C is told about parson.c's own structs and static functions,
 * which parson.c defines in plain C. Passed with '-include' for parson.c only. */
#include "../safec.h"
#include "../parson.h"
#pragma clang safe_c types

typedef struct json_name JSON_Name;
typedef struct json_slot JSON_Slot;
typedef struct json_reader JSON_Reader;

struct json_object_t {
    JSON_Value    * _Unchecked _Nullable wrapping_value;
    size_t        *_Owned _Nullable __counted_by_or_null(cell_capacity) cells;
    unsigned long *_Owned _Nullable __counted_by_or_null(item_capacity) hashes;
    JSON_Name     *_Owned _Nullable __counted_by_or_null(item_capacity) names;
    JSON_Slot     *_Owned _Nullable __counted_by_or_null(item_capacity) values;
    size_t        *_Owned _Nullable __counted_by_or_null(item_capacity) cell_ixs;
    size_t         count;
    size_t         item_capacity;
    size_t         cell_capacity;
} _Invariant(count <= item_capacity && cell_capacity >= 0);

struct json_array_t {
    JSON_Value  * _Unchecked _Nullable wrapping_value;
    JSON_Slot   *_Owned _Nullable __counted_by_or_null(capacity) items;
    size_t       count;
    size_t       capacity;
} _Invariant(count <= capacity);

static void parson_free(void *_Owned _Nullable __sized_by_or_null(0) bytes);
static void release_names(JSON_Name *_Owned _Nullable __sized_by_or_null(0) p) _Writes(p);
static void release_slots(JSON_Slot *_Owned _Nullable __sized_by_or_null(0) p) _Writes(p);

static JSON_Status parse_utf16(JSON_Reader *reader, char *__counted_by(output_size) output, size_t output_size, size_t *output_pos)
    _Pre(*output_pos + 4 <= output_size);

static int num_bytes_in_utf8_sequence(unsigned char c) _Post(return >= 0 && return <= 4);

static void *_Owned _Nullable parson_malloc(size_t size) _Writes();
static JSON_Name *_Owned _Nullable __counted_by_or_null(n) new_names(size_t n) _Writes();
static JSON_Slot *_Owned _Nullable __counted_by_or_null(n) new_slots(size_t n) _Writes();
static char *_Owned _Nullable __counted_by_or_null(n) new_bytes(size_t n) _Writes();
