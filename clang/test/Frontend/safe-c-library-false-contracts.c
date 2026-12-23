// setkey reads 64 characters, not a string, and strnstr's result is terminated
// only where the string it searches is. The headers say otherwise, so a call
// is an error, also without the ownership check, except in __unsafe code.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -mllvm -safe-c-ownership=false --target=aarch64-linux-gnu -nostdlibinc -isystem %t/inc -fsyntax-only -Xclang -verify -Xclang -verify-ignore-unexpected=note %t/t.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false --target=aarch64-linux-gnu -nostdlibinc -isystem %t/inc -fsyntax-only -Xclang -verify -Xclang -verify-ignore-unexpected=note %t/t.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false --target=arm64-apple-macos -nostdlibinc -isystem %t/inc -fsyntax-only -Xclang -verify -Xclang -verify-ignore-unexpected=note %t/t.c

//--- inc/string.h
typedef __SIZE_TYPE__ size_t;
char *strnstr(const char *__counted_by(n), const char *, size_t n);

//--- inc/unistd.h
void setkey(const char *);

//--- t.c
#include <string.h>
#include <unistd.h>

void key(void) {
  setkey("a"); // expected-error {{nothing says how much memory 'setkey' accesses}}
}

int search(void) {
  char b[4] = {'a', 'b', 'c', 'd'};
  char *_Nullable r = strnstr(b, "b", 4); // expected-error {{nothing says how much memory 'strnstr' accesses}}
  return r != 0;
}

void checked_elsewhere(void) {
  __unsafe { setkey("0101010101010101010101010101010101010101010101010101010101010101"); }
}
