typedef __SIZE_TYPE__ size_t;
typedef struct FILE {
  unsigned char *p;
  int n;
} FILE;
typedef long fpos_t;
extern FILE *stdin;
extern FILE *stdout;
extern FILE *stderr;
