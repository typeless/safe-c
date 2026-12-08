// Two files that disagree about a function's contract, or a callback's, do
// not link; parameter names do not count.
// RUN: split-file %s %t
// RUN: %clang_cc1 -fsafe-c -fbounds-safety -include safec.h -triple arm64-apple-macosx13 -emit-llvm %t/def.c -o - | grep -o 'type_differs[^" ]*\.[fg]\.[0-9A-F]*' | sort -u > %t/def
// RUN: %clang_cc1 -fsafe-c -fbounds-safety -include safec.h -triple arm64-apple-macosx13 -emit-llvm %t/same.c -o - | grep -o 'type_differs[^" ]*\.[fg]\.[0-9A-F]*' | sort -u > %t/same
// RUN: %clang_cc1 -fsafe-c -fbounds-safety -include safec.h -triple arm64-apple-macosx13 -emit-llvm %t/plain.c -o - | grep -o 'type_differs[^" ]*\.[fg]\.[0-9A-F]*' | sort -u > %t/plain
// RUN: diff %t/def %t/same
// RUN: not diff %t/def %t/plain > %t/d
// RUN: FileCheck %s < %t/d
// CHECK-DAG: {{.*}}_safe_c.f.
// CHECK-DAG: {{.*}}_safe_c.g.
//--- def.c
int f(int n) _Pre(n >= 1) { return n; }
int g(int (*cb)(int n) _Pre(n >= 1)) { return 0; }
//--- same.c
int f(int m) _Pre(m >= 1);
int g(int (*cb)(int k) _Pre(k >= 1));
int use(void) { return f(1) + g(0); }
//--- plain.c
int f(int n);
int g(int (*cb)(int n));
int use(void) { return f(1) + g(0); }
