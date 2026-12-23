// The compiler's types files for <ctype.h> and <errno.h> give each
// classification and case function, and the function 'errno' expands to, a
// _Writes(), and make errno a '_Thread_variable', through every header that
// declares it: Apple's <_ctype.h> and <sys/errno.h> as well as <ctype.h> and
// <errno.h>. Apple's ctype functions are inline definitions, and their
// restatements keep them so, under C99 and GNU inline alike, as glibc's GNU
// inline tolower and toupper stay, so no translation unit defines them.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -S -emit-llvm -o - %t/link.c | FileCheck %s --check-prefix=LINK
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -fgnu89-inline -S -emit-llvm -o - %t/link.c | FileCheck %s --check-prefix=LINK
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/gnu -S -emit-llvm -o - %t/link.c | FileCheck %s --check-prefix=LINK
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -fsyntax-only -Xclang -verify %t/ctype.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -fsyntax-only -Xclang -verify %t/under-ctype.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -fsyntax-only -Xclang -verify %t/errno.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -fsyntax-only -Xclang -verify %t/sys-errno.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/plain -fsyntax-only -Xclang -verify %t/ctype.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/plain -fsyntax-only -Xclang -verify %t/errno.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/plain -fsyntax-only -Xclang -verify %t/sys-errno.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-none-elf -nostdlibinc -isystem %t/pico -fsyntax-only -Xclang -verify %t/errno.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-none-elf -nostdlibinc -isystem %t/pico -fsyntax-only -Xclang -verify %t/sys-errno.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-none-elf -nostdlibinc -isystem %t/pico-function -fsyntax-only -Xclang -verify %t/errno.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-none-elf -nostdlibinc -isystem %t/pico-function -fsyntax-only -Xclang -verify %t/sys-errno.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macos -nostdlibinc -isystem %t/apple -fsyntax-only -Xclang -verify %t/errno-address.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-linux-gnu -nostdlibinc -isystem %t/plain -fsyntax-only -Xclang -verify %t/errno-address.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-none-elf -nostdlibinc -isystem %t/pico -fsyntax-only -Xclang -verify %t/errno-address.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-none-elf -nostdlibinc -isystem %t/pico-function -fsyntax-only -Xclang -verify %t/errno-address.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=x86_64-unknown-freebsd14 -nostdlibinc -isystem %t/freebsd -fsyntax-only -Xclang -verify %t/errno.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=x86_64-unknown-freebsd14 -nostdlibinc -isystem %t/freebsd -fsyntax-only -Xclang -verify %t/errno-address.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=x86_64-pc-solaris2.11 -nostdlibinc -isystem %t/solaris -fsyntax-only -Xclang -verify %t/errno.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=x86_64-pc-solaris2.11 -nostdlibinc -isystem %t/solaris -fsyntax-only -Xclang -verify %t/errno-address.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=x86_64-unknown-freebsd14 -nostdlibinc -isystem %t/freebsd -fsyntax-only -Xclang -verify %t/sys-errno.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-none-elf -nostdlibinc -isystem %t/pico-newer -fsyntax-only -Xclang -verify %t/errno.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=aarch64-none-elf -nostdlibinc -isystem %t/pico-newer -fsyntax-only -Xclang -verify %t/errno-address.c
// LINK-NOT: define {{.*}} @isalpha(
// LINK-NOT: define {{.*}} @toupper(
// LINK: declare {{.*}} @isalpha(
// LINK: declare {{.*}} @toupper(

//--- apple/_ctype.h
#if __STDC_VERSION__ >= 199901L && !defined(__GNUC_GNU_INLINE__)
#define __DARWIN_CTYPE_TOP_inline inline
#else
#define __DARWIN_CTYPE_TOP_inline extern __inline __attribute__((__gnu_inline__))
#endif
#if !defined(_DONT_USE_CTYPE_INLINE_) && \
    (defined(_USE_CTYPE_INLINE_) || defined(__GNUC__) || defined(__cplusplus))
#ifndef _EXTERNALIZE_CTYPE_INLINES_
__DARWIN_CTYPE_TOP_inline int isalnum(int c) { return c; }
__DARWIN_CTYPE_TOP_inline int isalpha(int c) { return c; }
__DARWIN_CTYPE_TOP_inline int isblank(int c) { return c; }
__DARWIN_CTYPE_TOP_inline int iscntrl(int c) { return c; }
__DARWIN_CTYPE_TOP_inline int isdigit(int c) { return c; }
__DARWIN_CTYPE_TOP_inline int isgraph(int c) { return c; }
__DARWIN_CTYPE_TOP_inline int islower(int c) { return c; }
__DARWIN_CTYPE_TOP_inline int isprint(int c) { return c; }
__DARWIN_CTYPE_TOP_inline int ispunct(int c) { return c; }
__DARWIN_CTYPE_TOP_inline int isspace(int c) { return c; }
__DARWIN_CTYPE_TOP_inline int isupper(int c) { return c; }
__DARWIN_CTYPE_TOP_inline int isxdigit(int c) { return c; }
__DARWIN_CTYPE_TOP_inline int tolower(int c) { return c; }
__DARWIN_CTYPE_TOP_inline int toupper(int c) { return c; }
#endif
#else
int isalnum(int);
int isalpha(int);
int isblank(int);
int iscntrl(int);
int isdigit(int);
int isgraph(int);
int islower(int);
int isprint(int);
int ispunct(int);
int isspace(int);
int isupper(int);
int isxdigit(int);
int tolower(int);
int toupper(int);
#endif

//--- apple/ctype.h
#include <_ctype.h>

//--- apple/sys/errno.h
extern int *__error(void);
#define errno (*__error())

//--- apple/errno.h
#include <sys/errno.h>

//--- plain/ctype.h
int isalnum(int);
int isalpha(int);
int isblank(int);
int iscntrl(int);
int isdigit(int);
int isgraph(int);
int islower(int);
int isprint(int);
int ispunct(int);
int isspace(int);
int isupper(int);
int isxdigit(int);
int tolower(int);
int toupper(int);

//--- gnu/ctype.h
int isalnum(int);
int isalpha(int);
int isblank(int);
int iscntrl(int);
int isdigit(int);
int isgraph(int);
int islower(int);
int isprint(int);
int ispunct(int);
int isspace(int);
int isupper(int);
int isxdigit(int);
extern __inline __attribute__((__gnu_inline__)) int tolower(int c) { return c; }
extern __inline __attribute__((__gnu_inline__)) int toupper(int c) { return c; }

//--- plain/errno.h
extern int *__errno_location(void);
#define errno (*__errno_location())

//--- plain/sys/errno.h
#include <errno.h>

//--- freebsd/errno.h
#ifndef _SYS_ERRNO_H_
#define _SYS_ERRNO_H_
extern int *__error(void);
#define errno (*__error())
#endif

//--- freebsd/sys/errno.h
#ifndef _SYS_ERRNO_H_
#define _SYS_ERRNO_H_
extern int *__error(void);
#define errno (*__error())
#endif

//--- solaris/errno.h
extern int *___errno();
#define errno (*(___errno()))

//--- pico/errno.h
#include <sys/errno.h>

//--- pico/sys/errno.h
#define __PICOLIBC__ 1
#define NEWLIB_THREAD_LOCAL_ERRNO __thread
extern NEWLIB_THREAD_LOCAL_ERRNO int errno;
#define errno errno

//--- pico-function/errno.h
#include <sys/errno.h>

//--- pico-function/sys/errno.h
#define __PICOLIBC__ 1
#define __PICOLIBC_ERRNO_FUNCTION my_errno
int *__PICOLIBC_ERRNO_FUNCTION(void);
#define errno (*__PICOLIBC_ERRNO_FUNCTION())

//--- pico-newer/errno.h
#include <sys/errno.h>

//--- pico-newer/sys/errno.h
#define __PICOLIBC__ 1
#define __THREAD_LOCAL_ERRNO __thread
extern __THREAD_LOCAL_ERRNO int errno;
#define errno errno

//--- link.c
#include <ctype.h>
int f(int c) { return isalpha((unsigned char)c) + toupper((unsigned char)c); }

//--- ctype.c
// expected-no-diagnostics
#include <ctype.h>
struct pair { int a; };
int use(int *__counted_by(4) a, struct pair *p, int c) {
  if (p->a < 0 || p->a >= 4)
    return 0;
  int k = isalpha((unsigned char)c);
  return a[p->a] + k;
}

//--- under-ctype.c
// expected-no-diagnostics
#include <_ctype.h>
struct pair { int a; };
int use(int *__counted_by(4) a, struct pair *p, int c) {
  if (p->a < 0 || p->a >= 4)
    return 0;
  int k = isalpha((unsigned char)c);
  return a[p->a] + k;
}

//--- errno.c
// expected-no-diagnostics
#include <errno.h>
struct pair { int a; };
int use(int *__counted_by(4) a, struct pair *p) {
  if (p->a < 0 || p->a >= 4)
    return 0;
  int e = errno;
  return a[p->a] + e;
}

//--- sys-errno.c
// expected-no-diagnostics
#include <sys/errno.h>
struct pair { int a; };
int use(int *__counted_by(4) a, struct pair *p) {
  if (p->a < 0 || p->a >= 4)
    return 0;
  int e = errno;
  return a[p->a] + e;
}

//--- errno-address.c
#include <errno.h>
int use(int *p);
int address(void) { return use(&errno); } // expected-error {{a '_Thread_variable', used only by name}}
void clear(void) _Writes() { errno = 0; }
// expected-note@* {{above stopped the ownership check}}
