#pragma once
#include <stddef.h>
struct view { char *p; size_t n; };
struct view lib_fill(char *buf, size_t n);
struct node { char *p; size_t n; };
struct node *lib_node(char *buf, size_t n);
int lib_scribble(char *buf, size_t n);
