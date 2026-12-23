// The core language's library facts hold only for a C library function with
// no contract of its own (safe-c-notes/core-language.md): a types file that
// gives one a _Post makes the lowering assume that post and no library fact.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %t/sys \
// RUN:   -I %t/types -verify -mllvm -safe-c-print-core %t/use.c 2>&1 \
// RUN:   | FileCheck %s

//--- sys/own-stdio.h
int getchar(void);
int getchar_unlocked(void);

//--- types/own-stdio-types.h
#pragma clang safe_c types
#include <own-stdio.h>
int getchar(void) _Post(return <= 9);
int getchar_unlocked(void);

//--- use.c
// expected-no-diagnostics
#include "own-stdio-types.h"

// CHECK-LABEL: core with_post
// CHECK: = call getchar()
// CHECK-NOT: library-fact
// CHECK: post-after-call
// CHECK-NOT: library-fact
// CHECK: ret
int with_post(void) { return getchar(); }

// CHECK-LABEL: core without_post
// CHECK: [[R:%[0-9]+]] = call getchar_unlocked()
// CHECK-NEXT: assume ge int [[R]], -2147483648 type-range
// CHECK-NEXT: assume le int [[R]], 2147483647 type-range
// CHECK-NEXT: assume ge int [[R]], -1 library-fact
// CHECK-NEXT: assume le int [[R]], 255 library-fact
int without_post(void) { return getchar_unlocked(); }
