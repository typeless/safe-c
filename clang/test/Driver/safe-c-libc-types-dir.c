// -fsafe-c searches the compiler's own types files for the C library's headers
// after the user's -I directories and before the system ones, so a project's
// types file for a libc header comes first, and the compiler's comes before
// the libc header it includes with #include_next.
// RUN: env CPATH=cpath %clang -fsafe-c -fsafe-c-bounds=proven -I user -isystem sys -Xpreprocessor -Ixpre -### -c %s 2>&1 | FileCheck %s
// CHECK: "-isystem" "sys"
// CHECK-SAME: "-I" "user"
// CHECK-SAME: "-Ixpre"
// CHECK-SAME: "-I{{/?}}cpath"
// CHECK-SAME: "-I" "{{[^"]+}}include{{/|\\\\}}safe-c-libc"
// CHECK-SAME: "-internal-isystem"
// RUN: %clang -I user -### -c %s 2>&1 | FileCheck %s --check-prefix=OFF
// OFF-NOT: "-I" "{{[^"]+}}include{{/|\\\\}}safe-c-libc"
int main(void) { return 0; }
