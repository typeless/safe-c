/* The C library's <stdio.h> on every libc, with the annotations Apple's SDK
   writes in _stdio.h and _printf.h. Apple declares ctermid in <_ctermid.h>,
   which its <unistd.h> also includes, so _ctermid.h restates it there; here it
   is restated for a libc that defines L_ctermid, which glibc and musl define
   exactly where their <stdio.h> declares ctermid. cuserid is keyed on
   L_cuserid, which they define wherever their <stdio.h> declares cuserid
   (glibc also in a few modes where it does not, and there the restatement
   declares nothing). picolibc's fsetpos takes its position without const,
   so it is restated per libc, and so is fmemopen, whose buffer may be null
   (POSIX) everywhere but in Apple's declaration. asprintf and vasprintf
   store a string into a pointer that may be null before the call. Apple's
   header defines __sputc, which its putc macros call, with
   __header_always_inline; restated without it, the definition would be
   external in every file that includes <stdio.h>, so it is restated with
   Apple's macro, where Apple defines that. A function Safe C rejects by name
   (setbuf, setvbuf, setlinebuf, sprintf, vsprintf, tmpnam, gets, freopen,
   getline, getdelim) is left out, since its own error comes first, and so is
   a function no gate program calls (fdopen, fileno, vfprintf and the rest).
   On a libc without a <stdio.h> this file declares nothing. */
#pragma once
#if __has_include_next(<stdio.h>)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wgnu-include-next"
#include_next <stdio.h>
#pragma clang diagnostic pop
#pragma clang safe_c types
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wnullability-extension"

FILE *(fopen)(const char *__null_terminated path,
              const char *__null_terminated mode);
FILE *(popen)(const char *__null_terminated command,
              const char *__null_terminated mode);
#if __has_include_next(<_stdio.h>)
FILE *(fmemopen)(void *__sized_by(size) buf, size_t size,
                 const char *__null_terminated mode);
#else
FILE *(fmemopen)(void *__sized_by_or_null(size) buf, size_t size,
                 const char *__null_terminated mode);
#endif
FILE *(tmpfile)(void);
int (fclose)(FILE *f);
int (pclose)(FILE *f);
int (fflush)(FILE *f);
int (fpurge)(FILE *f);
void (clearerr)(FILE *f);
void (clearerr_unlocked)(FILE *f);
int (feof)(FILE *f);
int (feof_unlocked)(FILE *f);
int (ferror)(FILE *f);
int (ferror_unlocked)(FILE *f);
int (fseek)(FILE *f, long offset, int whence);
long (ftell)(FILE *f);
void (rewind)(FILE *f);
int (fgetpos)(FILE *f, fpos_t *pos);
#ifdef __PICOLIBC__
int (fsetpos)(FILE *f, fpos_t *pos);
#else
int (fsetpos)(FILE *f, const fpos_t *pos);
#endif

int (fgetc)(FILE *f);
int (getc)(FILE *f);
int (getc_unlocked)(FILE *f);
int (getchar)(void);
int (getchar_unlocked)(void);
int (ungetc)(int c, FILE *f);
char *__null_terminated (fgets)(char *__counted_by(n) s, int n, FILE *f);
char *__counted_by(*len) (fgetln)(FILE *f, size_t *len);
size_t (fread)(void *__sized_by(size *nitems) p, size_t size, size_t nitems,
               FILE *f);
int (fputc)(int c, FILE *f);
int (putc)(int c, FILE *f);
int (putc_unlocked)(int c, FILE *f);
int (putchar)(int c);
int (putchar_unlocked)(int c);
int (fputs)(const char *__null_terminated s, FILE *f);
int (puts)(const char *__null_terminated s);
size_t (fwrite)(const void *__sized_by(size *nitems) p, size_t size,
                size_t nitems, FILE *f);

int (printf)(const char *__null_terminated format, ...);
int (fprintf)(FILE *f, const char *__null_terminated format, ...);
int (dprintf)(int fd, const char *__null_terminated format, ...);
int (snprintf)(char *__counted_by(n) s, size_t n,
               const char *__null_terminated format, ...);
int (asprintf)(char *__null_terminated _Nullable *s,
               const char *__null_terminated format, ...);
int (vprintf)(const char *__null_terminated format, __builtin_va_list ap);
int (vsnprintf)(char *__counted_by(n) s, size_t n,
                const char *__null_terminated format, __builtin_va_list ap);
int (vasprintf)(char *__null_terminated _Nullable *s,
                const char *__null_terminated format, __builtin_va_list ap);
int (scanf)(const char *__null_terminated format, ...);
int (fscanf)(FILE *f, const char *__null_terminated format, ...);
int (sscanf)(const char *__null_terminated s,
             const char *__null_terminated format, ...);

void (perror)(const char *__null_terminated s);
int (remove)(const char *__null_terminated path);
int (rename)(const char *__null_terminated from,
             const char *__null_terminated to);

#if defined(L_ctermid) && !__has_include_next(<_ctermid.h>)
char *__null_terminated (ctermid)(char *__counted_by_or_null(L_ctermid) s);
#endif
#ifdef L_cuserid
char *__null_terminated (cuserid)(char *__counted_by_or_null(L_cuserid) s);
#endif

int (__srget)(FILE *f);
#ifdef __header_always_inline
__header_always_inline int (__sputc)(int c, FILE *f);
#endif
#pragma clang diagnostic pop
#endif
