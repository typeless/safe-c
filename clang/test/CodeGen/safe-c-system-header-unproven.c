// A failed check in a system header is not reported, so it is not assumed
// after it either: an access that relies on it keeps its run-time check.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven --target=arm64-apple-macosx -nostdlibinc -isystem %t/sys \
// RUN:   -Wsystem-headers -S -emit-llvm -O0 -o - %t/a.c | FileCheck %s

// CHECK-LABEL: define internal i32 @pick(
// CHECK: call void @need(
// CHECK: call void @__safec_panic_at(
// CHECK: }

//--- sys/pick.h
#pragma once
static void need(int n) _Pre(n >= 0 && n < 4) { (void)n; }
static int pick(int i) {
  int a[4] = {0, 1, 2, 3};
  need(i);
  return a[i];
}

//--- types.h
#pragma clang safe_c types
#include <pick.h>
static int pick(int i);

//--- a.c
#include "types.h"
int main(int argc, char **argv) { return pick(argc); }
