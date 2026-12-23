// A C library function, as a system header declares it.
void *__sized_by(n) libc_fill(void *__sized_by(n) dst, int c, __SIZE_TYPE__ n);
int printf(const char *__restrict f, ...);
void *__sized_by_or_null(n * size) calloc(__SIZE_TYPE__ n, __SIZE_TYPE__ size)
    __attribute__((alloc_size(1, 2))) _Writes();
void free(void *p) _Writes();
void *__sized_by(n) memcpy(void *__sized_by(n) dst, const void *__sized_by(n) src, __SIZE_TYPE__ n)
    _Writes(dst);
void *__sized_by(n) memmove(void *__sized_by(n) dst, const void *__sized_by(n) src, __SIZE_TYPE__ n)
    _Writes(dst);
__SIZE_TYPE__ strlen(const char *__null_terminated _Nonnull s) _Writes();
void *__sized_by(n) memset(void *__sized_by(n) dst, int c, __SIZE_TYPE__ n)
    _Writes(dst);
typedef struct FILE { unsigned char *buf; } FILE;
int getc(FILE *f);
int isspace(int c) _Writes();
int snprintf(char *__counted_by(n) buf, __SIZE_TYPE__ n, const char *__null_terminated f, ...)
    _Writes(buf);
int remove(const char *__null_terminated path) _Writes();
int fclose(FILE *f) _Writes(f);
