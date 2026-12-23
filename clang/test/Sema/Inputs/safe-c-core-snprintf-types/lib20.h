#pragma once
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wgnu-include-next"
#include_next <lib20.h>
#pragma clang diagnostic pop
#pragma clang safe_c types
struct view { char *__counted_by(n) p; size_t n; };
struct view (lib_fill)(char *__counted_by(n) buf, size_t n) _Writes(buf);
struct node { char *__counted_by(n) p; size_t n; };
struct node *(lib_node)(char *__counted_by(n) buf, size_t n) _Writes(buf);
int (lib_scribble)(char *__counted_by(n) buf, size_t n) _Writes(buf);
void (lib_attach)(struct sink *s, char *__counted_by(n) buf, size_t n)
    _Writes(s, buf);
void (lib_push)(struct sink *s, const char *__counted_by(n) data, size_t n)
    _Writes(s);
struct token *_Nullable (lib_first)(const char *__null_terminated text)
    _Writes();
void (lib_chop)(struct token *t) _Writes(t);
