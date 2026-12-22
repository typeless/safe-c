#pragma once
#include <stddef.h>
struct view { char *p; size_t n; };
struct view lib_fill(char *buf, size_t n);
struct node { char *p; size_t n; };
struct node *lib_node(char *buf, size_t n);
int lib_scribble(char *buf, size_t n);
struct sink;
struct token;
struct token *lib_first(const char *text);
void lib_chop(struct token *t);
void lib_attach(struct sink *s, char *buf, size_t n);
void lib_push(struct sink *s, const char *data, size_t n);
