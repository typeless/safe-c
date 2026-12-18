void *__sized_by_or_null(n * size) calloc(__SIZE_TYPE__ n, __SIZE_TYPE__ size)
    __attribute__((alloc_size(1, 2)));
void free(void *_Nullable p);
int *__error(void);
int abs(int x);
void *__sized_by(n) memcpy(void *__sized_by(n) dst, const void *__sized_by(n) src,
                            __SIZE_TYPE__ n);
void *__sized_by(n) memmove(void *__sized_by(n) dst, const void *__sized_by(n) src,
                             __SIZE_TYPE__ n);
void *__sized_by(n) memset(void *__sized_by(n) dst, int c, __SIZE_TYPE__ n);
