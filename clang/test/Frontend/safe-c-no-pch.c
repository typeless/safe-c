// A precompiled header or module does not keep Safe C contracts, so Safe C
// rejects them rather than lose a _Pre.
// RUN: rm -rf %t && mkdir %t
// RUN: not %clang_cc1 -fsafe-c -fsafe-c-bounds=proven -emit-pch -o %t/h.pch %s 2>&1 | FileCheck %s --check-prefix=EMIT
// RUN: %clang_cc1 -emit-pch -o %t/plain.pch %s
// RUN: not %clang_cc1 -fsafe-c -fsafe-c-bounds=proven -fsyntax-only -include-pch %t/plain.pch %s 2>&1 | FileCheck %s --check-prefix=INCLUDE
// RUN: not %clang_cc1 -fsafe-c -fsafe-c-bounds=proven -fsyntax-only -fmodules %s 2>&1 | FileCheck %s --check-prefix=MODULES
// EMIT: error: invalid argument '-emit-pch' not allowed with '-fsafe-c'
// INCLUDE: error: invalid argument '-include-pch' not allowed with '-fsafe-c'
// MODULES: error: invalid argument '-fmodules' not allowed with '-fsafe-c'
int f(int n);
