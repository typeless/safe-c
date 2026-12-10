// The compiler's types files for <stdio.h> and Apple's <_ctermid.h> describe
// the C library's stdio functions: a buffer is as long as its count, a format
// or a path is terminated, and a returned line is as long as the length it
// stores. ctermid is restated where the libc declares it: on Apple's, in
// <_ctermid.h> with the bound Apple's own macro gives, whichever of <stdio.h>
// and <unistd.h> comes first; elsewhere, in <stdio.h> where the libc defines
// L_ctermid. A libc may define a function as a macro (getc), and picolibc's
// fsetpos takes its position without const. Apple's __sputc is restated as
// inline as Apple's header defines it, so no program defines it externally.
// asprintf stores a new owner into a pointer that may be null before the call.
// fmemopen's, ctermid's and snprintf's buffers may be null, except
// fmemopen's on Apple, whose declaration says it may not.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c --target=aarch64-linux-gnu -nostdlibinc -isystem %t/plain -fsyntax-only -Xclang -verify -Xclang -verify-ignore-unexpected=note %t/t.c
// RUN: %clang -fsafe-c --target=aarch64-linux-gnu -nostdlibinc -isystem %t/plain -fsyntax-only -Xclang -ast-dump -Xclang -ast-dump-filter=fgetln %t/line.c | FileCheck %s --check-prefix=LINE
// RUN: %clang -fsafe-c --target=aarch64-linux-gnu -nostdlibinc -isystem %t/plain -fsyntax-only -Xclang -ast-dump -Xclang -ast-dump-filter=ctermid %t/term.c | FileCheck %s --check-prefix=PLAIN-TERM
// RUN: %clang -fsafe-c --target=aarch64-linux-gnu -nostdlibinc -isystem %t/strict -fsyntax-only -Xclang -ast-dump -Xclang -ast-dump-filter=ctermid %t/term-decl.c | FileCheck %s --check-prefix=STRICT-TERM --implicit-check-not=safe-c-libc
// RUN: %clang -fsafe-c --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -fsyntax-only -Xclang -ast-dump -Xclang -ast-dump-filter=ctermid %t/term.c | FileCheck %s --check-prefix=APPLE-TERM
// RUN: %clang -fsafe-c --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -fsyntax-only -Xclang -ast-dump -Xclang -ast-dump-filter=ctermid %t/term-decl.c | FileCheck %s --check-prefix=APPLE-UTERM
// RUN: %clang -fsafe-c --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -fsyntax-only -Xclang -verify -Xclang -verify-ignore-unexpected=note %t/term-unistd.c
// RUN: %clang -fsafe-c --target=aarch64-linux-gnu -nostdlibinc -isystem %t/full -fsyntax-only -Xclang -verify %t/out.c
// RUN: %clang -fsafe-c -mllvm -safe-c-ownership=false --target=aarch64-linux-gnu -nostdlibinc -isystem %t/full -fsyntax-only -Xclang -verify %t/mem.c
// RUN: %clang -fsafe-c -mllvm -safe-c-ownership=false --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -fsyntax-only -Xclang -verify %t/mem-apple.c
// RUN: %clang -fsafe-c --target=aarch64-linux-gnu -nostdlibinc -isystem %t/empty -fsyntax-only -Xclang -verify %t/absent.c
// RUN: %clang -fsafe-c --target=aarch64-linux-gnu -nostdlibinc -isystem %t/pico -fsyntax-only -Xclang -verify %t/pos.c
// RUN: %clang -fsafe-c --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -pedantic -Werror -fsyntax-only -Xclang -verify %t/pedantic.c
// RUN: %clang -fsafe-c --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -S -emit-llvm -o - %t/sputc.c | FileCheck %s --check-prefix=SPUTC
// SPUTC-NOT: define {{.*}}@__sputc(
// SPUTC: define {{.*}}@put(
// SPUTC-NOT: define {{.*}}@__sputc(
// RUN: %clang -fsafe-c --target=aarch64-linux-gnu -nostdlibinc -isystem %t/full -fsyntax-only -Xclang -ast-dump %t/all.c | FileCheck %s --check-prefix=FULL
// RUN: %clang -fsafe-c --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -fsyntax-only -Xclang -ast-dump -Xclang -ast-dump-filter=__sputc %t/sputc.c | FileCheck %s --check-prefix=SPUTC-DECL
// SPUTC-DECL: FunctionDecl {{.*}}safe-c-libc{{/|\\}}stdio.h{{.*}} __sputc 'int (int, FILE *__single)' inline
// FULL: FunctionDecl {{.*}} prev {{.*}}safe-c-libc{{/|\\}}stdio.h{{.*}} fopen 'FILE *__single(const char *__single __terminated_by(0), const char *__single __terminated_by(0))'
// FULL: FunctionDecl {{.*}} prev {{.*}} popen 'FILE *__single(const char *__single __terminated_by(0), const char *__single __terminated_by(0))'
// FULL: FunctionDecl {{.*}} prev {{.*}} fmemopen 'FILE *__single(void *__single __sized_by_or_null(size), size_t, const char *__single __terminated_by(0))'
// FULL: FunctionDecl {{.*}} prev {{.*}} tmpfile 'FILE *__single(void)'
// FULL: FunctionDecl {{.*}} prev {{.*}} fclose 'int (FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} pclose 'int (FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} fflush 'int (FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} fpurge 'int (FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} clearerr 'void (FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} clearerr_unlocked 'void (FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} feof 'int (FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} feof_unlocked 'int (FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} ferror 'int (FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} ferror_unlocked 'int (FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} fseek 'int (FILE *__single, long, int)'
// FULL: FunctionDecl {{.*}} prev {{.*}} ftell 'long (FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} rewind 'void (FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} fgetpos 'int (FILE *__single, fpos_t *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} fsetpos 'int (FILE *__single, const fpos_t *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} fgetc 'int (FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} getc 'int (FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} getc_unlocked 'int (FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} getchar 'int (void)'
// FULL: FunctionDecl {{.*}} prev {{.*}} getchar_unlocked 'int (void)'
// FULL: FunctionDecl {{.*}} prev {{.*}} ungetc 'int (int, FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} fgets 'char *__single __terminated_by(0)(char *__single __counted_by(n), int, FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} fgetln 'char *__single __counted_by(*len)(FILE *__single, size_t *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} fread 'size_t (void *__single __sized_by(size * nitems), size_t, size_t, FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} fputc 'int (int, FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} putc 'int (int, FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} putc_unlocked 'int (int, FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} putchar 'int (int)'
// FULL: FunctionDecl {{.*}} prev {{.*}} putchar_unlocked 'int (int)'
// FULL: FunctionDecl {{.*}} prev {{.*}} fputs 'int (const char *__single __terminated_by(0), FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} puts 'int (const char *__single __terminated_by(0))'
// FULL: FunctionDecl {{.*}} prev {{.*}} fwrite 'size_t (const void *__single __sized_by(size * nitems), size_t, size_t, FILE *__single)'
// FULL: FunctionDecl {{.*}} prev {{.*}} printf 'int (const char *__single __terminated_by(0), ...)'
// FULL: FunctionDecl {{.*}} prev {{.*}} fprintf 'int (FILE *__single, const char *__single __terminated_by(0), ...)'
// FULL: FunctionDecl {{.*}} prev {{.*}} dprintf 'int (int, const char *__single __terminated_by(0), ...)'
// FULL: FunctionDecl {{.*}} prev {{.*}} snprintf 'int (char *__single __counted_by(n), size_t, const char *__single __terminated_by(0), ...)'
// FULL: FunctionDecl {{.*}} prev {{.*}} asprintf 'int (char *__single __terminated_by(0) _Nullable *__single, const char *__single __terminated_by(0), ...)'
// FULL: FunctionDecl {{.*}} prev {{.*}} vprintf 'int (const char *__single __terminated_by(0), __builtin_va_list)'
// FULL: FunctionDecl {{.*}} prev {{.*}} vsnprintf 'int (char *__single __counted_by(n), size_t, const char *__single __terminated_by(0), __builtin_va_list)'
// FULL: FunctionDecl {{.*}} prev {{.*}} vasprintf 'int (char *__single __terminated_by(0) _Nullable *__single, const char *__single __terminated_by(0), __builtin_va_list)'
// FULL: FunctionDecl {{.*}} prev {{.*}} scanf 'int (const char *__single __terminated_by(0), ...)'
// FULL: FunctionDecl {{.*}} prev {{.*}} fscanf 'int (FILE *__single, const char *__single __terminated_by(0), ...)'
// FULL: FunctionDecl {{.*}} prev {{.*}} sscanf 'int (const char *__single __terminated_by(0), const char *__single __terminated_by(0), ...)'
// FULL: FunctionDecl {{.*}} prev {{.*}} perror 'void (const char *__single __terminated_by(0))'
// FULL: FunctionDecl {{.*}} prev {{.*}} remove 'int (const char *__single __terminated_by(0))'
// FULL: FunctionDecl {{.*}} prev {{.*}} rename 'int (const char *__single __terminated_by(0), const char *__single __terminated_by(0))'
// FULL: FunctionDecl {{.*}} prev {{.*}} ctermid 'char *__single __terminated_by(0)(char *__single __counted_by_or_null(9))'
// FULL: FunctionDecl {{.*}} prev {{.*}} cuserid 'char *__single __terminated_by(0)(char *__single __counted_by_or_null(9))'
// FULL: FunctionDecl {{.*}} prev {{.*}} __srget 'int (FILE *__single)'
// LINE: FunctionDecl {{.*}}safe-c-libc{{/|\\}}stdio.h{{.*}} fgetln 'char *__single __counted_by(*len)(FILE *__single, size_t *__single)'
// LINE: AnnotateAttr {{.*}} "safec_types"
// PLAIN-TERM: FunctionDecl {{.*}}safe-c-libc{{/|\\}}stdio.h{{.*}} ctermid
// PLAIN-TERM: AnnotateAttr {{.*}} "safec_types"
// STRICT-TERM: FunctionDecl {{.*}}strict{{/|\\}}unistd.h{{.*}} ctermid
// APPLE-TERM: FunctionDecl {{.*}}safe-c-libc{{/|\\}}_ctermid.h{{.*}} ctermid 'char *__single __terminated_by(0)(char *__single __counted_by_or_null(1024))'
// APPLE-TERM: AnnotateAttr {{.*}} "safec_types"
// APPLE-UTERM: FunctionDecl {{.*}}safe-c-libc{{/|\\}}_ctermid.h{{.*}} ctermid 'char *__single __terminated_by(0)(char *__unsafe_indexable)'
// APPLE-UTERM: AnnotateAttr {{.*}} "safec_types"

//--- plain/stdio.h
typedef __SIZE_TYPE__ size_t;
typedef struct F FILE;
typedef long fpos_t;
FILE *fopen(const char *, const char *);
int fclose(FILE *);
char *fgets(char *, int, FILE *);
char *fgetln(FILE *, size_t *);
size_t fread(void *, size_t, size_t, FILE *);
int snprintf(char *, size_t, const char *, ...);
int fputs(const char *, FILE *);
int fgetc(FILE *);
int getc(FILE *);
#define getc(f) (fgetc(f) + 0)
#define L_ctermid 9
char *ctermid(char *);

//--- strict/unistd.h
char *ctermid(char *);

//--- strict/stdio.h
typedef __SIZE_TYPE__ size_t;
typedef struct F FILE;
typedef long fpos_t;
int fclose(FILE *);

//--- apple/_ctermid.h
#include <ptrcheck.h>
#ifndef _LIBC_COUNT__L_CTERMID
#define _LIBC_COUNT__L_CTERMID __unsafe_indexable
#endif
char *__null_terminated ctermid(char *_LIBC_COUNT__L_CTERMID);

//--- apple/stdio.h
#include <ptrcheck.h>
typedef __SIZE_TYPE__ size_t;
typedef struct F FILE;
typedef long fpos_t;
int fclose(FILE *);
#include <_stdio.h>
#define L_ctermid 1024
#undef _LIBC_COUNT__L_CTERMID
#define _LIBC_COUNT__L_CTERMID __counted_by_or_null(L_ctermid)
#include <_ctermid.h>

int __swbuf(int, FILE *);
#define __header_always_inline inline __attribute__((__always_inline__))
__header_always_inline int __sputc(int _c, FILE *_p) { return __swbuf(_c, _p); }

//--- apple/_stdio.h
FILE *fmemopen(void *, size_t, const char *);

//--- apple/unistd.h
#include <_ctermid.h>

//--- t.c
#include <stdio.h>
int f(FILE *s, const char *__null_terminated p) {
  char b[4];
  const char *__null_terminated g = fgets(b, 4, s); // expected-error {{a string inside a buffer that can still be changed}}
  fgets(b, 8, s); // expected-error {{always fails}}
  snprintf(b, 8, "%d", 1); // expected-error {{always fails}}
  return (g != 0) + (int)fread(b, 1, 8, s) + // expected-error {{always fails}}
         fputs(p, s);
}

//--- out.c
// expected-no-diagnostics
#include <stdio.h>
void keep(char *_Owned __null_terminated _Nullable s);
int g(void) {
  char *_Owned __null_terminated _Nullable out = 0;
  int n = asprintf(&out, "%d", 1);
  keep(out);
  return n;
}

//--- mem.c
// expected-no-diagnostics
#include <stdio.h>
FILE *_Nullable open_own(void) { return fmemopen(0, 16, "w+"); }
char *__null_terminated term(void) { return ctermid(0); }
int measure(void) { return snprintf(0, 0, "%d", 1); }

//--- mem-apple.c
#include <stdio.h>
FILE *_Nullable open_own(void) { return fmemopen(0, 16, "w+"); } // expected-error {{passing null to parameter 'buf'}}

//--- line.c
#include <stdio.h>
int l(FILE *s) { size_t n = 0; return fgetln(s, &n) != 0; }

//--- sputc.c
#include <stdio.h>
__unsafe int put(FILE *f) { return __sputc('a', f); }

//--- term.c
#include <stdio.h>
char t[1024];
int c(void) { return ctermid(t) != 0; }

//--- term-unistd.c
#include <unistd.h>
#include <stdio.h>
char t[1024];
int c(void) { return ctermid(t) != 0; } // expected-error {{drops its bounds}}

//--- term-decl.c
#include <unistd.h>
#include <stdio.h>

//--- pico/stdio.h
#define __PICOLIBC__ 1
typedef __SIZE_TYPE__ size_t;
typedef struct F FILE;
typedef long fpos_t;
int fgetpos(FILE *, fpos_t *);
int fsetpos(FILE *, fpos_t *);

//--- pos.c
// expected-no-diagnostics
#include <stdio.h>
int p(FILE *s, fpos_t *q) { return fgetpos(s, q) + fsetpos(s, q); }

//--- full/stdio.h
typedef __SIZE_TYPE__ size_t;
typedef struct F FILE;
typedef long fpos_t;
FILE *fopen(const char *, const char *);
FILE *popen(const char *, const char *);
FILE *fmemopen(void *, size_t, const char *);
FILE *tmpfile(void);
int fclose(FILE *);
int pclose(FILE *);
int fflush(FILE *);
int fpurge(FILE *);
void clearerr(FILE *);
void clearerr_unlocked(FILE *);
int feof(FILE *);
int feof_unlocked(FILE *);
int ferror(FILE *);
int ferror_unlocked(FILE *);
int fseek(FILE *, long, int);
long ftell(FILE *);
void rewind(FILE *);
int fgetpos(FILE *, fpos_t *);
int fsetpos(FILE *, const fpos_t *);
int fgetc(FILE *);
int getc(FILE *);
int getc_unlocked(FILE *);
int getchar(void);
int getchar_unlocked(void);
int ungetc(int, FILE *);
char *fgets(char *, int, FILE *);
char *fgetln(FILE *, size_t *);
size_t fread(void *, size_t, size_t, FILE *);
int fputc(int, FILE *);
int putc(int, FILE *);
int putc_unlocked(int, FILE *);
int putchar(int);
int putchar_unlocked(int);
int fputs(const char *, FILE *);
int puts(const char *);
size_t fwrite(const void *, size_t, size_t, FILE *);
int printf(const char *, ...);
int fprintf(FILE *, const char *, ...);
int dprintf(int, const char *, ...);
int snprintf(char *, size_t, const char *, ...);
int asprintf(char **, const char *, ...);
int vprintf(const char *, __builtin_va_list);
int vsnprintf(char *, size_t, const char *, __builtin_va_list);
int vasprintf(char **, const char *, __builtin_va_list);
int scanf(const char *, ...);
int fscanf(FILE *, const char *, ...);
int sscanf(const char *, const char *, ...);
void perror(const char *);
int remove(const char *);
int rename(const char *, const char *);
#define L_ctermid 9
char *ctermid(char *);
#define L_cuserid 9
char *cuserid(char *);
int __srget(FILE *);

//--- all.c
#include <stdio.h>

//--- empty/libc.txt
//--- absent.c
// expected-no-diagnostics
#if __has_include(<stdio.h>)
#include <stdio.h>
#endif
#if __has_include(<_ctermid.h>)
#include <_ctermid.h>
#endif
int none(void) { return 0; }

//--- pedantic.c
// expected-no-diagnostics
#include <_ctermid.h>
#include <stdio.h>
int one(void) { return 1; }
