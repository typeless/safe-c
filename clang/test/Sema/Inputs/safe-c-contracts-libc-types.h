#pragma clang safe_c types
#include <safe-c-contracts-libc.h>
ssize_t read(int fd, void *__sized_by(n) buf, __SIZE_TYPE__ n);
__SIZE_TYPE__ strnlen(const char *__counted_by(n) s, __SIZE_TYPE__ n);
