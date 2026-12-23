// Safe C types for PCRE2's 8-bit API: patterns made by pcre2_compile and
// freed by pcre2_code_free, match data made by pcre2_match_data_create* and
// freed by pcre2_match_data_free. pcre2.h declares every width whatever
// PCRE2_CODE_UNIT_WIDTH is (the program defines it, 8, before including);
// these are the _8 names its macros map to. Citations are PCRE2 10.49's man
// pages (pcre2api.3 by line, the per-function pages by name).
#pragma once
#include_next <pcre2.h>
#pragma clang safe_c types

/* pcre2_code_free.3: "If code is NULL, this function does nothing." */
void pcre2_code_free_8(pcre2_code_8 *_Owned _Nullable code);

/* The pattern is read for 'length' code units, so PCRE2_ZERO_TERMINATED
   (the largest size_t) does not pass the count check: pass strlen.
   pcre2api.3:1510 a NULL errorcode or erroroffset makes it return NULL at
   once, so both are required here. ccontext is NULL: no maker of one is
   declared. */
pcre2_code_8 *_Owned _Nullable pcre2_compile_8(
    PCRE2_SPTR8 __counted_by(length) pattern, PCRE2_SIZE length,
    uint32_t options, int *errorcode, PCRE2_SIZE *erroroffset,
    pcre2_compile_context_8 *_Nullable ccontext)
    __attribute__((malloc(pcre2_code_free_8, 1)));
pcre2_code_8 *_Owned _Nullable pcre2_code_copy_8(const pcre2_code_8 *code)
    __attribute__((malloc(pcre2_code_free_8, 1)));

/* pcre2_jit_compile.3: "the first argument must be a pointer that was
   returned by a successful call to pcre2_compile()". */
int pcre2_jit_compile_8(pcre2_code_8 *code, uint32_t options);

/* pcre2_match_data_free.3: "If match_data is NULL, this function does
   nothing", and it frees the subject copy PCRE2_COPY_MATCHED_SUBJECT made. */
void pcre2_match_data_free_8(pcre2_match_data_8 *_Owned _Nullable match_data);
/* pcre2_match_data_create.3 "There is always one pair of offsets". */
pcre2_match_data_8 *_Owned _Nullable pcre2_match_data_create_8(
    uint32_t ovecsize, pcre2_general_context_8 *_Nullable gcontext)
    __attribute__((malloc(pcre2_match_data_free_8, 1)));
/* pcre2_match_data_create_from_pattern.3: copies what it needs from the
   pattern (its size and allocator) and keeps no pointer to it. */
pcre2_match_data_8 *_Owned _Nullable pcre2_match_data_create_from_pattern_8(
    const pcre2_code_8 *code, pcre2_general_context_8 *_Nullable gcontext)
    __attribute__((malloc(pcre2_match_data_free_8, 1)));

/* The subject is read for 'length' code units (so, as for the pattern, not
   PCRE2_ZERO_TERMINATED). pcre2api.3:2834 the match data keeps pointers to
   the pattern and the subject "so that they can be referenced by the
   extraction functions after a successful match". Those (pcre2_substring_*,
   pcre2_get_mark, pcre2_substitute with PCRE2_SUBSTITUTE_MATCHED) are left
   out, so nothing declared here follows the pointers it keeps, and the
   subject is a plain borrow for the call. */
int pcre2_match_8(const pcre2_code_8 *code,
                  PCRE2_SPTR8 __counted_by(length) subject, PCRE2_SIZE length,
                  PCRE2_SIZE startoffset, uint32_t options,
                  pcre2_match_data_8 *match_data,
                  pcre2_match_context_8 *_Nullable mcontext);

/* pcre2api.3:2794 "A minimum of at least 1 pair is imposed", so the vector
   holds at least two offsets, the whole match; it lives in the match data.
   The rest are reached by pcre2_get_ovector_count, which no annotation on
   this result can name. */
PCRE2_SIZE *__counted_by(2) pcre2_get_ovector_pointer_8(
    pcre2_match_data_8 *match_data);
uint32_t pcre2_get_ovector_count_8(pcre2_match_data_8 *match_data);
PCRE2_SIZE pcre2_get_startchar_8(pcre2_match_data_8 *match_data);

/* pcre2_get_error_message.3: writes at most bufflen code units, the
   message "truncated (but still with a trailing zero)" if too long. */
int pcre2_get_error_message_8(int errorcode,
                              PCRE2_UCHAR8 *__counted_by(bufflen) buffer,
                              PCRE2_SIZE bufflen);
