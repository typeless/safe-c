/* The C library's <stdio.h> on every libc, with the annotations Apple's SDK
   writes in _stdio.h and _printf.h. Apple declares ctermid in <_ctermid.h>,
   which its <unistd.h> also includes, so _ctermid.h restates it there; here
   it is restated for a libc that defines L_ctermid, which glibc and musl
   define exactly where their <stdio.h> declares ctermid. cuserid is keyed
   on L_cuserid, which they define wherever their <stdio.h> declares cuserid
   (glibc also in a few modes where it does not, and there the restatement
   declares nothing). picolibc's fsetpos takes its position without const,
   so it is restated per libc, and so is fmemopen, whose buffer may be null
   (POSIX) everywhere but in Apple's declaration. asprintf and vasprintf
   store a string into a pointer that may be null before the call. A pointer
   parameter is _Nonnull, as C and POSIX require, except fflush's stream,
   perror's prefix and ctermid's, cuserid's and fmemopen's buffers, which
   may be null, and snprintf's and vsnprintf's buffer, which may be null
   when its size is 0 and so carries no nullability, as does fmemopen's on
   Apple, which Apple's declaration bounds by its size, since a _Nullable
   one would conflict with that bound; a result that is null on failure or
   at the end of the file (fopen, popen, fmemopen, tmpfile, fgets, cuserid)
   is _Nullable, and so is fgetln's except on Apple, for the same conflict.
   Apple's header defines __sputc, which its putc macros call, with
   __header_always_inline; restated without it, the definition would be
   external in every file that includes <stdio.h>, so it is restated with
   Apple's macro, where Apple defines that. A function Safe C rejects by
   name (setbuf, setvbuf, setlinebuf, sprintf, vsprintf, tmpnam, gets,
   freopen, getline, getdelim) is left out, since its own error comes first,
   and so is a function no gate program calls (fdopen, fileno, vfprintf and
   the rest). fclose, fflush, fread, fputc, putc, fputs, fwrite, fprintf and
   snprintf write only the stream and the buffer they name, and printf,
   vprintf, puts and putchar only stdout, perror only stderr (_Writes, which
   names stdout and stderr as the globals glibc, musl, picolibc and Apple's
   libc declare), which the provers read as the call's row; a handler the
   library runs inside one (a printf handler, a funopen stream) is trusted to
   keep the program's invariants. fgets ends what it stores with a 0
   wherever its result is not null, and its result is null for a size that is
   not positive, so its _Post says so of its buffer. On a libc without a
   <stdio.h> this file declares nothing. */
#pragma once
#if __has_include_next(<stdio.h>)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wgnu-include-next"
#include_next <stdio.h>
#pragma clang diagnostic pop
#pragma clang safe_c types
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wnullability-extension"

FILE *_Nullable (fopen)(const char *__null_terminated _Nonnull path,
                        const char *__null_terminated _Nonnull mode) _Writes();
FILE *_Nullable (popen)(const char *__null_terminated _Nonnull command,
                        const char *__null_terminated _Nonnull mode);
#if __has_include_next(<_stdio.h>)
FILE *_Nullable (fmemopen)(void *__sized_by(size) buf, size_t size,
                           const char *__null_terminated _Nonnull mode);
#else
FILE *_Nullable (fmemopen)(void *__sized_by_or_null(size) _Nullable buf,
                           size_t size,
                           const char *__null_terminated _Nonnull mode);
#endif
FILE *_Nullable (tmpfile)(void);
int (fclose)(FILE *_Nonnull f) _Writes(f);
int (pclose)(FILE *_Nonnull f);
int (fflush)(FILE *_Nullable f) _Writes(f);
int (fpurge)(FILE *_Nonnull f);
void (clearerr)(FILE *_Nonnull f);
void (clearerr_unlocked)(FILE *_Nonnull f);
int (feof)(FILE *_Nonnull f);
int (feof_unlocked)(FILE *_Nonnull f);
int (ferror)(FILE *_Nonnull f);
int (ferror_unlocked)(FILE *_Nonnull f);
int (fseek)(FILE *_Nonnull f, long offset, int whence);
long (ftell)(FILE *_Nonnull f);
void (rewind)(FILE *_Nonnull f);
int (fgetpos)(FILE *_Nonnull f, fpos_t *_Nonnull pos);
#ifdef __PICOLIBC__
int (fsetpos)(FILE *_Nonnull f, fpos_t *_Nonnull pos);
#else
int (fsetpos)(FILE *_Nonnull f, const fpos_t *_Nonnull pos);
#endif

int (fgetc)(FILE *_Nonnull f);
int (getc)(FILE *_Nonnull f);
int (getc_unlocked)(FILE *_Nonnull f);
int (getchar)(void);
int (getchar_unlocked)(void);
int (ungetc)(int c, FILE *_Nonnull f);
char *__null_terminated _Nullable (fgets)(char *__counted_by(n) _Nonnull s,
                                          int n, FILE *_Nonnull f)
    _Post(return == 0 || _Terminated(s));
#if __has_include_next(<_stdio.h>)
char *__counted_by(*len) (fgetln)(FILE *_Nonnull f, size_t *_Nonnull len);
#else
char *__counted_by(*len) _Nullable (fgetln)(FILE *_Nonnull f,
                                            size_t *_Nonnull len);
#endif
size_t (fread)(void *__sized_by(size *nitems) _Nonnull p, size_t size,
               size_t nitems, FILE *_Nonnull f) _Writes(p, f);
int (fputc)(int c, FILE *_Nonnull f) _Writes(f);
int (putc)(int c, FILE *_Nonnull f) _Writes(f);
int (putc_unlocked)(int c, FILE *_Nonnull f);
int (putchar)(int c) _Writes(stdout);
int (putchar_unlocked)(int c);
int (fputs)(const char *__null_terminated _Nonnull s, FILE *_Nonnull f)
    _Writes(f);
int (puts)(const char *__null_terminated _Nonnull s) _Writes(stdout);
size_t (fwrite)(const void *__sized_by(size *nitems) _Nonnull p, size_t size,
                size_t nitems, FILE *_Nonnull f) _Writes(f);

int (printf)(const char *__null_terminated _Nonnull format, ...)
    _Writes(stdout);
int (fprintf)(FILE *_Nonnull f, const char *__null_terminated _Nonnull format,
              ...) _Writes(f);
int (dprintf)(int fd, const char *__null_terminated _Nonnull format, ...);
int (snprintf)(char *__counted_by(n) s, size_t n,
               const char *__null_terminated _Nonnull format, ...)
    _Writes(s);
int (asprintf)(char *__null_terminated _Nullable *_Nonnull s,
               const char *__null_terminated _Nonnull format, ...);
int (vprintf)(const char *__null_terminated _Nonnull format,
              __builtin_va_list ap) _Writes(stdout);
int (vsnprintf)(char *__counted_by(n) s, size_t n,
                const char *__null_terminated _Nonnull format,
                __builtin_va_list ap);
int (vasprintf)(char *__null_terminated _Nullable *_Nonnull s,
                const char *__null_terminated _Nonnull format,
                __builtin_va_list ap);
int (scanf)(const char *__null_terminated _Nonnull format, ...);
int (fscanf)(FILE *_Nonnull f, const char *__null_terminated _Nonnull format,
             ...);
int (sscanf)(const char *__null_terminated _Nonnull s,
             const char *__null_terminated _Nonnull format, ...);

void (perror)(const char *__null_terminated _Nullable s) _Writes(stderr);
int (remove)(const char *__null_terminated _Nonnull path) _Writes();
int (rename)(const char *__null_terminated _Nonnull from,
             const char *__null_terminated _Nonnull to) _Writes();

#if defined(L_ctermid) && !__has_include_next(<_ctermid.h>)
char *__null_terminated (ctermid)(
    char *__counted_by_or_null(L_ctermid) _Nullable s);
#endif
#ifdef L_cuserid
char *__null_terminated _Nullable (cuserid)(
    char *__counted_by_or_null(L_cuserid) _Nullable s);
#endif

int (__srget)(FILE *_Nonnull f);
#ifdef __header_always_inline
__header_always_inline int (__sputc)(int c, FILE *_Nonnull f);
#endif
#pragma clang diagnostic pop
#endif
