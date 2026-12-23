#pragma clang safe_c types
#include <safe-c-core-call-row-libc.h>
int *_Nonnull __error(void) _Thread_variable;
void fill_text(char *__counted_by(n) d, __SIZE_TYPE__ n, int *_Nullable seen)
    _Writes(d);
void clear_tail(int *_Nullable seen, char *__counted_by(n) d, __SIZE_TYPE__ n)
    _WritesZero(d);
