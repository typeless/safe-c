/* libyaml's parser, events and documents. Line numbers are libyaml 0.2.5's
   yaml.h. The parser, event and document structs are the caller's own
   storage (stack or heap), initialized and cleaned up by the functions below.
   Left out, and why:
   - yaml_parser_set_input_file, yaml_parser_set_input: the parser keeps the
     FILE* / handler data and reads it on later calls, and there is no way to
     say a call keeps a borrow of its argument.
   - the emitter and the scanner (yaml_parser_scan): not in the subset. */
/* The parser, event and document hold buffers libyaml allocates and the
   _delete functions free: a copy would be freed twice (memory round 13). Declared before
   libyaml's header: an attribute must precede the definition. */
struct __attribute__((annotate("safec_nocopy"))) yaml_parser_s;
struct __attribute__((annotate("safec_nocopy"))) yaml_event_s;
struct __attribute__((annotate("safec_nocopy"))) yaml_document_s;
struct __attribute__((annotate("safec_nocopy"))) yaml_token_s;
#pragma once
#include_next <yaml.h>
#pragma clang safe_c types

/* :56 "the pointer to a static string of the form X.Y.Z". */
const char *_Static yaml_get_version_string(void);
void yaml_get_version(int *major, int *minor, int *patch);

/* :1323 "An application is responsible for destroying the object using the
   yaml_parser_delete() function." The struct is the caller's; delete frees
   what it holds, not the struct. */
int yaml_parser_initialize(yaml_parser_t *parser);
void yaml_parser_delete(yaml_parser_t *parser);

/* :1347 "the input pointer must be valid while the parser object exists." The
   parser keeps the pointer in its own fields past this call, so the input must
   outlive every borrow the caller can make of the parser: only storage that
   lasts the whole program qualifies (a global array or a string literal,
   cast to unsigned char). */
void yaml_parser_set_input_string(yaml_parser_t *parser,
                                  const unsigned char *_Static __counted_by(size) input,
                                  size_t size);

/* :1432 "An application is responsible for freeing any buffers associated
   with the produced event object using the yaml_event_delete() function."
   Returns 1 or 0. Keeps nothing of the caller's pointers. */
int yaml_parser_parse(yaml_parser_t *parser, yaml_event_t *event);

/* :657 "Free any memory allocated for an event object." */
void yaml_event_delete(yaml_event_t *event);

/* :1457 "produce the next YAML document ... An application is responsible
   for freeing any data associated with the produced document object using
   the yaml_document_delete() function." */
int yaml_parser_load(yaml_parser_t *parser, yaml_document_t *document);

/* :847 "Delete a YAML document and all its nodes." */
void yaml_document_delete(yaml_document_t *document);

/* :862 :881 nodes belong to the document ("valid until any of the functions
   modifying the documents are called"), and yaml_document_delete frees them
   through a plain pointer, so a borrow of the document outlived it (contract
   review 2026-11-30): a result lasts until the next call. NULL "if node_id is
   out of range" / "if the document is empty". */
yaml_node_t *_Until_next_call _Nullable yaml_document_get_node(yaml_document_t *document, int index);
yaml_node_t *_Until_next_call _Nullable yaml_document_get_root_node(yaml_document_t *document);
