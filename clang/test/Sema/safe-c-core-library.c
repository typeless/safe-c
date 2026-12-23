// The core language's library facts (safe-c-notes/core-language.md): after a
// call of a C library function whose result Safe C knows, the
// lowering assumes that result with the source library-fact.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify \
// RUN:   -DBYTE -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s --check-prefix=BYTE
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s --check-prefix=COUNT
// expected-no-diagnostics

#ifdef BYTE
#include "Inputs/safe-c-static-bounds-libc-types.h"

// BYTE-LABEL: core byte
// BYTE: [[R:%[0-9]+]] = call getc(
// BYTE-NEXT: assume ge int [[R]], -2147483648 type-range
// BYTE-NEXT: assume le int [[R]], 2147483647 type-range
// BYTE-NEXT: assume ge int [[R]], -1 library-fact
// BYTE-NEXT: assume le int [[R]], 255 library-fact
int byte(FILE *f) { return getc(f); }
#else
#include "Inputs/safe-c-contracts-libc-types.h"

// COUNT-LABEL: core count
// COUNT: [[R:%[0-9]+]] = call read(
// COUNT-NEXT: assume ge ssize_t [[R]], -9223372036854775808 type-range
// COUNT-NEXT: assume le ssize_t [[R]], 9223372036854775807 type-range
// COUNT-NEXT: [[RW:%[0-9]+]] = add __int128 [[R]], 0
// COUNT-NEXT: assume le __int128 [[RW]], 8 library-fact
// COUNT-NEXT: assume ge __int128 [[RW]], -1 library-fact
long count(void) {
  char buf[8] = "";
  return read(0, buf, sizeof buf);
}
#endif
