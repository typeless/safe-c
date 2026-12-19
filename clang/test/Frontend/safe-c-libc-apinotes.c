// Off Apple, the sizes of libc functions' parameters come from
// safec-libc.apinotes, by function name and parameter position, so they fit
// any libc: here one that leaves parameters unnamed (as musl does) and names
// its FILE struct its own way (as picolibc does).
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -target aarch64-linux-gnu -fsafe-c -fsyntax-only -nostdlibinc \
// RUN:   -isystem %t/include -Xclang -verify -Xclang -verify-ignore-unexpected=note %t/t.c

//--- include/stdio.h
typedef struct __file FILE;
extern FILE *stdout;
extern FILE *stderr;
typedef unsigned long size_t;
typedef long fpos_t;
char *fgets(char *, int, FILE *);
size_t fread(void *, size_t, size_t, FILE *);
int fgetpos(FILE *, fpos_t *);

//--- t.c
#include <stdio.h>
void f(FILE *_Nonnull in) {
  char b[4];
  long pos;
  (void)fgets(b, 4, in);
  (void)fgets(b, 10, in);   // expected-error {{always fails}}
  (void)fread(b, 2, 2, in);
  (void)fread(b, 1, 8, in); // expected-error {{always fails}}
  (void)fgetpos(in, &pos);
}
