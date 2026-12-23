// C library functions whose results Safe C knows, as a system header declares
// them.
typedef long ssize_t;
typedef struct __file FILE;
ssize_t read(int fd, void *__sized_by(n) buf, __SIZE_TYPE__ n);
ssize_t recv(int fd, void *__sized_by(n) buf, __SIZE_TYPE__ n, int flags);
__SIZE_TYPE__ fread(void *__sized_by(size * n) p, __SIZE_TYPE__ size,
                    __SIZE_TYPE__ n, FILE *f);
__SIZE_TYPE__ strnlen(const char *__counted_by(n) s, __SIZE_TYPE__ n) _Writes();
int snprintf(char *__counted_by(n) buf, __SIZE_TYPE__ n, const char *f, ...)
    _Writes(buf);
void *__sized_by_or_null(n *size) calloc(__SIZE_TYPE__ n, __SIZE_TYPE__ size)
    _Writes();
void *__sized_by(n) memset(void *__sized_by(n) p, int c, __SIZE_TYPE__ n)
    _Writes(p);
