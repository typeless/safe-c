void *__sized_by_or_null(n * size) calloc(__SIZE_TYPE__ n, __SIZE_TYPE__ size)
    __attribute__((alloc_size(1, 2))) _Writes();
void free(void *_Nullable p) _Writes();
int *__error(void) _Writes();
int abs(int x) _Writes();
void *__sized_by(n) memcpy(void *__sized_by(n) dst, const void *__sized_by(n) src,
                            __SIZE_TYPE__ n)
    _Writes(dst);
void *__sized_by(n) memmove(void *__sized_by(n) dst, const void *__sized_by(n) src,
                             __SIZE_TYPE__ n)
    _Writes(dst);
void *__sized_by(n) memset(void *__sized_by(n) dst, int c, __SIZE_TYPE__ n)
    _Writes(dst);
void fill_text(char *__counted_by(n) d, __SIZE_TYPE__ n, int *_Nullable seen);
void clear_tail(int *_Nullable seen, char *__counted_by(n) d, __SIZE_TYPE__ n);
