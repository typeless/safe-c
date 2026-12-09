// A Safe C file that uses a function or a variable through a library
// declaration does not link with a Safe C file that defines it without
// seeing that declaration: the user's facts came from the library, and the
// definition was never checked against them (a _Pre the call skips, a range
// the libc gives by name, an array size).
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -isystem %t/sys -c %t/def.c -o %t/def.o
// RUN: %clang -fsafe-c -isystem %t/sys -c %t/plain_def.c -o %t/plain_def.o
// RUN: %clang -fsafe-c -isystem %t/sys -c %t/use.c -o %t/use.o
// RUN: %clang -fsafe-c -isystem %t/sys -c %t/use2.c -o %t/use2.o
// RUN: %clang -fsafe-c -isystem %t/sys -c %t/plain_use.c -o %t/plain_use.o
// RUN: %clang -fsafe-c -isystem %t/sys -c %t/var_def.c -o %t/var_def.o
// RUN: %clang -fsafe-c -isystem %t/sys -c %t/var_use.c -o %t/var_use.o
// RUN: %clang -fsafe-c -isystem %t/sys -c %t/label_def.c -o %t/label_def.o
// RUN: %clang -fsafe-c -fcommon -isystem %t/sys -c %t/common_def.c -o %t/common_def.o
// RUN: %clang -fsafe-c -isystem %t/sys -c %t/common_use.c -o %t/common_use.o
// RUN: %clang -fsafe-c -isystem %t/sys -c %t/label_use.c -o %t/label_use.o
// RUN: %clang %t/use.o %t/use2.o -o %t/callers
// RUN: not %clang %t/use.o %t/use2.o %t/def.o -o %t/f 2>&1 | FileCheck %s --check-prefix=PRE
// RUN: not %clang %t/def.o %t/use.o %t/use2.o -o %t/f 2>&1 | FileCheck %s --check-prefix=PRE
// RUN: rm -f %t/def.a && llvm-ar rcs %t/def.a %t/def.o
// RUN: not %clang %t/use.o %t/use2.o %t/def.a -o %t/f 2>&1 | FileCheck %s --check-prefix=PRE
// RUN: not %clang %t/plain_use.o %t/plain_def.o -o %t/f 2>&1 | FileCheck %s --check-prefix=PLAIN
// RUN: not %clang %t/var_use.o %t/var_def.o -o %t/f 2>&1 | FileCheck %s --check-prefix=VAR
// RUN: not %clang %t/label_use.o %t/label_def.o -o %t/f 2>&1 | FileCheck %s --check-prefix=LABEL
// RUN: not %clang %t/common_use.o %t/common_def.o -o %t/f 2>&1 | FileCheck %s --check-prefix=COMMON
// PRE: __safec_defined_in_safe_c_and_used_as_library.nice
// PLAIN: __safec_defined_in_safe_c_and_used_as_library.lib_get
// VAR: __safec_defined_in_safe_c_and_used_as_library.lib_table
// LABEL: __safec_defined_in_safe_c_and_used_as_library.labelled
// COMMON: __safec_defined_in_safe_c_and_used_as_library.lib_common

// RUN: %clang -fsafe-c --target=x86_64-unknown-linux-gnu -isystem %t/sys -S -emit-llvm %t/use.c -o - | FileCheck %s --check-prefix=ELF-USE
// RUN: %clang -fsafe-c --target=x86_64-unknown-linux-gnu -isystem %t/sys -S -emit-llvm %t/def.c -o - | FileCheck %s --check-prefix=ELF-DEF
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

//--- def.c
static const char table[4] = {1, 2, 3, 4};
int nice(int c) _Pre(c >= 1 && c <= 4) { return table[c - 1]; }

//--- plain_def.c
int lib_get(void) { return 100000000; }

//--- var_def.c
const int lib_table[1] = {5};

//--- use.c
#include <lib.h>
int other(void);
int main(int argc, char **argv) { return nice(argc) + other(); }

//--- use2.c
#include <lib.h>
int other(void) { return nice(0); }

//--- plain_use.c
#include <lib.h>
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
#include <lib.h>
int main(void) { return labelled(0); }

//--- common_def.c
const int lib_common[1];

//--- common_use.c
#include <lib.h>
int main(void) { return lib_common[999]; }

//--- var_use.c
#include <lib.h>
int main(void) { return lib_table[999]; }
