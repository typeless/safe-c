// -fsafe-c includes safec.h before a user's -include, so a header named
// there (a types file) can use Safe C's annotations.
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -include user.h -### -c %s 2>&1 | FileCheck %s
// CHECK: "-include" "{{[^"]+}}safec.h"
// CHECK-SAME: "-include" "user.h"
int main(void) { return 0; }
