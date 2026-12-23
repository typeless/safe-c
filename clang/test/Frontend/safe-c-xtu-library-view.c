// A Safe C file that uses a function or a variable through a library
// declaration does not link with a Safe C file that defines it without
// seeing that declaration: the user's facts came from the library, and the
// definition was never checked against them (a _Pre the call skips, a range
// the libc gives by name, an array size).
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -c %t/def.c -o %t/def.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -c %t/plain_def.c -o %t/plain_def.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -c %t/use.c -o %t/use.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -c %t/use2.c -o %t/use2.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -c %t/plain_use.c -o %t/plain_use.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -c %t/var_def.c -o %t/var_def.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -c %t/var_use.c -o %t/var_use.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -c %t/label_def.c -o %t/label_def.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -c %t/label_use.c -o %t/label_use.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -fcommon -isystem %t/sys -c %t/common_def.c -o %t/common_def.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -c %t/common_use.c -o %t/common_use.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -c %t/inline_def.c -o %t/inline_def.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -O2 -fno-inline -c %t/inline_use.c -o %t/inline_use.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -ffreestanding -isystem %t/sys -c %t/memcpy_def.c -o %t/memcpy_def.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -c %t/memcpy_use.c -o %t/memcpy_use.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -c %t/weak_def.c -o %t/weak_def.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -c %t/weak_use.c -o %t/weak_use.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -mcmodel=large -isystem %t/sys -c %t/use.c -o %t/use_large.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -mcmodel=large -isystem %t/sys -c %t/use2.c -o %t/use2_large.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -flto=thin -isystem %t/sys -c %t/def.c -o %t/def_thin.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -flto -isystem %t/sys -c %t/use.c -o %t/use.bc
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -flto -isystem %t/sys -c %t/use2.c -o %t/use2.bc
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -flto -isystem %t/sys -c %t/def.c -o %t/def.bc
// RUN: llvm-link %t/use.bc %t/use2.bc -o %t/users.bc
// RUN: llc -filetype=obj %t/users.bc -o %t/users_lto.o
// RUN: llvm-link %t/use.bc %t/def.bc -o %t/use_def.bc
// RUN: not llc -filetype=obj %t/use_def.bc -o %t/use_def_lto.o 2>&1 | FileCheck %s --check-prefix=PRE
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -c %t/odd_use.c -o %t/odd_use.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -S %t/odd_use.c -o - | FileCheck %s --check-prefix=ODD
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -I %t/api -c %t/api.c -o %t/api.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -I %t/api -c %t/app.c -o %t/app.o
// RUN: %clang %t/app.o %t/api.o -o %t/app
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -I %t/plain_api -c %t/plain_api.c -o %t/plain_api.o
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/plain_api -c %t/plain_app.c -o %t/plain_app.o
// RUN: not %clang %t/plain_app.o %t/plain_api.o -o %t/f 2>&1 | FileCheck %s --check-prefix=UNMARKED
// RUN: %clang %t/use.o %t/use2.o -o %t/callers
// RUN: %clang %t/use.o %t/use2.o %t/inline_def.o -o %t/callers
// RUN: not %clang %t/use.o %t/use2.o %t/def.o -o %t/f 2>&1 | FileCheck %s --check-prefix=PRE
// RUN: not %clang %t/def.o %t/use.o %t/use2.o -o %t/f 2>&1 | FileCheck %s --check-prefix=PRE
// RUN: rm -f %t/def.a && llvm-ar rcs %t/def.a %t/def.o
// RUN: not %clang %t/use.o %t/use2.o %t/def.a -o %t/f 2>&1 | FileCheck %s --check-prefix=PRE
// RUN: %clang -r %t/use.o %t/use2.o -o %t/users_r.o
// RUN: not %clang %t/users_r.o %t/def.o -o %t/f 2>&1 | FileCheck %s --check-prefix=PRE
// RUN: %clang -r %t/def.o -o %t/def_r.o
// RUN: not %clang %t/use.o %t/use2.o %t/def_r.o -o %t/f 2>&1 | FileCheck %s --check-prefix=PRE
// RUN: not %clang %t/use_large.o %t/use2_large.o %t/def.o -o %t/f 2>&1 | FileCheck %s --check-prefix=PRE
// RUN: not %clang %t/plain_use.o %t/plain_def.o -o %t/f 2>&1 | FileCheck %s --check-prefix=PLAIN
// RUN: not %clang %t/var_use.o %t/var_def.o -o %t/f 2>&1 | FileCheck %s --check-prefix=VAR
// RUN: not %clang %t/label_use.o %t/label_def.o -o %t/f 2>&1 | FileCheck %s --check-prefix=LABEL
// RUN: not %clang %t/common_use.o %t/common_def.o -o %t/f 2>&1 | FileCheck %s --check-prefix=COMMON
// RUN: not %clang %t/inline_use.o %t/inline_def.o -o %t/f 2>&1 | FileCheck %s --check-prefix=INLINE
// RUN: not %clang %t/memcpy_use.o %t/memcpy_def.o -o %t/f 2>&1 | FileCheck %s --check-prefix=MEMCPY
// RUN: not %clang %t/weak_use.o %t/weak_def.o -o %t/f 2>&1 | FileCheck %s --check-prefix=WEAK
// RUN: not %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -c %t/same.c -o %t/same.o 2>&1 | FileCheck %s --check-prefix=SAME
// PRE: __safec_defined_in_safe_c_and_used_as_library.{{_?}}nice
// PLAIN: __safec_defined_in_safe_c_and_used_as_library.{{_?}}lib_get
// VAR: __safec_defined_in_safe_c_and_used_as_library.{{_?}}lib_table
// LABEL: __safec_defined_in_safe_c_and_used_as_library.{{_?}}labelled
// COMMON: __safec_defined_in_safe_c_and_used_as_library.{{_?}}lib_common
// INLINE: __safec_defined_in_safe_c_and_used_as_library.{{_?}}lib_inline
// MEMCPY: __safec_defined_in_safe_c_and_used_as_library.{{_?}}memcpy
// WEAK: __safec_defined_in_safe_c_and_used_as_library.{{_?}}lib_weak
// ODD: __safec_defined_in_safe_c_and_used_as_library_hex.{{(5f)?}}6c6962206f64640a2e676c6f626c20696e6a6563746564
// ODD-NOT: {{^}}.globl injected
// UNMARKED: __safec_defined_in_safe_c_and_used_as_library.{{_?}}plain_api_get
// SAME: error: 'lib_impl' is defined in this file and used through a library declaration

// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=x86_64-unknown-linux-gnu -isystem %t/sys -S -emit-llvm %t/use.c -o - | FileCheck %s --check-prefix=ELF-USE
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=x86_64-unknown-linux-gnu -isystem %t/sys -S -emit-llvm %t/def.c -o - | FileCheck %s --check-prefix=ELF-DEF
// ELF-USE: @__safec_defined_in_safe_c_and_used_as_library.nice = hidden constant i8 0, comdat
// ELF-DEF: @__safec_defined_in_safe_c_and_used_as_library.nice = hidden constant i8 1{{$}}

//--- sys/lib.h
int nice(int c);
int lib_get(void);
extern const int lib_table[1000];
extern const int lib_common[1000];
#define LABEL_OF(P, N) LABEL_STR(P) #N
#define LABEL_STR(P) #P
int labelled(int c) __asm__(LABEL_OF(__USER_LABEL_PREFIX__, labelled));
int lib_alias(int c) __asm__(LABEL_OF(__USER_LABEL_PREFIX__, lib_impl));
inline int lib_inline(int c) { return c + 1; }
int lib_weak(int c);
int lib_odd(int c) __asm__("lib odd\n.globl injected");

//--- lib_types.h
#pragma clang safe_c types
#include <lib.h>
int nice(int c);
int lib_get(void);
int labelled(int c);
int lib_alias(int c);
inline int lib_inline(int c);
int lib_weak(int c);
int lib_odd(int c);

//--- sys/weak.h
#define LIB_WEAK __attribute__((weak))

//--- def.c
static const char table[4] = {1, 2, 3, 4};
int nice(int c) _Pre(c >= 1 && c <= 4) { return table[c - 1]; }

//--- plain_def.c
int lib_get(void) { return 100000000; }

//--- var_def.c
const int lib_table[1] = {5};

//--- use.c
#include "lib_types.h"
int other(void);
int main(int argc, char **argv) { return nice(argc) + other(); }

//--- use2.c
#include "lib_types.h"
int other(void) { return nice(0); }

//--- plain_use.c
#include "lib_types.h"
static const char table[257] = {1};
int main(void) {
  int c = lib_get();
  if (c < -1 || c > 255)
    return 0;
  return table[c + 1];
}

//--- label_def.c
int labelled(int c) _Pre(c >= 1) { return c; }

//--- label_use.c
#include "lib_types.h"
int main(void) { return labelled(0); }

//--- common_def.c
const int lib_common[1];

//--- common_use.c
#include "lib_types.h"
int main(void) { return lib_common[999]; }

//--- inline_def.c
int lib_inline(int c) _Pre(c >= 1) { return c; }

//--- inline_use.c
#include "lib_types.h"
int main(int argc, char **argv) { return lib_inline(argc - 1); }

//--- memcpy_def.c
void *memcpy(void *d, const void *s, unsigned long n) _Pre(n <= 4) { return d; }

//--- memcpy_use.c
#include <string.h>
int main(void) {
  char a[300] = {0};
  char b[300] = {0};
  memcpy(a, b, 300);
  return a[7];
}

//--- weak_def.c
#include <weak.h>
LIB_WEAK int lib_weak(int c) _Pre(c >= 1) { return c; }

//--- weak_use.c
#include "lib_types.h"
int main(void) { return lib_weak(0); }

//--- odd_use.c
#include "lib_types.h"
int main(void) { return lib_odd(0); }

//--- api/api.h
int api_get(int c) _Pre(c >= 1 && c <= 4);

//--- api.c
#include "api.h"
int api_get(int c) _Pre(c >= 1 && c <= 4) { return c; }

//--- app.c
#include <api.h>
int main(void) { return api_get(2); }

//--- plain_api/plain_api.h
int plain_api_get(int c) _Pre(c >= 1 && c <= 4);

//--- plain_api.c
#include "plain_api.h"
int plain_api_get(int c) _Pre(c >= 1 && c <= 4) { return c; }

//--- plain_api_types.h
#pragma clang safe_c types
#include <plain_api.h>
int plain_api_get(int c) _Pre(c >= 1 && c <= 4);

//--- plain_app.c
#include "plain_api_types.h"
int main(void) { return plain_api_get(2); }

//--- same.c
#include "lib_types.h"
int main(void) { return lib_alias(0); }
int lib_impl(int c) _Pre(c >= 1) { return c; }

//--- var_use.c
#include "lib_types.h"
int main(void) { return lib_table[999]; }
