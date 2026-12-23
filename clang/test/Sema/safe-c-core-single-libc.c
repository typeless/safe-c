// A C library function NullabilitySafety holds to return null on failure
// gives its result '__single' bounds only off null (c9), even where a types
// file restates it unannotated under the nonnull default.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %t/sys \
// RUN:   -I %t/types -verify -mllvm -safe-c-print-core %t/use.c 2>&1 \
// RUN:   | FileCheck %s

//--- sys/own-stdlib.h
char *getenv(const char *name);
struct record { int id; };
struct record *next_record(void);

//--- types/own-stdlib-types.h
#pragma clang safe_c types
#include <own-stdlib.h>
char *getenv(const char *name);
struct record *next_record(void);

//--- use.c
// expected-no-diagnostics
#include "own-stdlib-types.h"

// CHECK-LABEL: core libc_result
// CHECK: [[G:%[0-9]+]] = call getenv(
// CHECK-NEXT: assume when nonnull([[G]]): bounds([[G]], 1) single
// CHECK: ret
int libc_result(void) {
  return getenv("X") != 0;
}

// CHECK-LABEL: core other_result
// CHECK: [[R:%[0-9]+]] = call next_record()
// CHECK-NEXT: assume bounds([[R]], 4) single
int other_result(void) {
  struct record *r = next_record();
  return r != 0;
}
