#pragma clang safe_c types
#include <safe-c-static-bounds-libc.h>
void *__sized_by(n) libc_fill(void *__sized_by(n) dst, int c, __SIZE_TYPE__ n);
int getc(FILE *f);
int remove(const char *__null_terminated path);
int fclose(FILE *f) _Writes(f);
