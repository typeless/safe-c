// glibc-style: no bounds annotations, FILE is struct _IO_FILE.
typedef __SIZE_TYPE__ size_t;
typedef struct _IO_FILE FILE;
typedef struct _G_fpos_t { long __pos; } fpos_t;
int printf(const char *, ...);
int snprintf(char *, size_t, const char *, ...);
char *fgets(char *, int, FILE *);
size_t fread(void *, size_t, size_t, FILE *);
FILE *tmpfile(void);
int fclose(FILE *);
