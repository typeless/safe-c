// A types file restates a function its library header already declares: the
// restatement inherits every bound the header gives, on the result and on each
// parameter, so restating a function with bare types never drops a bound, and
// a bound it states must equal the inherited one. A restatement that inherits
// a bound also inherits the header's attributes.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/use.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/stated.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/differs.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false -isystem %t/sys -I %t/types -fsyntax-only -Xclang -ast-dump %t/dump.c | FileCheck %s
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/builtin.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -mllvm -safe-c-ownership=false -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/attrs.c

//--- sys/lib.h
int fmt(char *__counted_by(n) s, unsigned long n,
        const char *__null_terminated f, ...);
char *__null_terminated last(const char *__null_terminated s, int c);
int peek_buf(const char *__counted_by(n) p, int n);
char *__null_terminated line(char *__counted_by(n) s, int n, void *f);
int put(char *__counted_by(n) s, int n);
int name(const char *s);
int g(char *__counted_by(n) buf, int n, const char **names);
int rd(char *__counted_by(*len) *out, int *len, const char *__counted_by(m) key, int m);
int cmp(char *__counted_by(*len) dest, int *len);
char *__counted_by(*len) grab(int *len);
int argv_n(char *__null_terminated *__counted_by(n) argv, int n);
int argv_t(char *__null_terminated *__counted_by(n) argv, int n);
char *__null_terminated r1(const char *__null_terminated s);
int nl(const char *__terminated_by(10) s);
extern const int glen;
int gl(char *__counted_by(glen) p);
char *__null_terminated k1();
char *__counted_by(n) mk(int n);
int sz(char *__sized_by(n) p, unsigned long n);

//--- sys/print.h
int snprintf(char *restrict __counted_by(n) s, __SIZE_TYPE__ n,
             const char *restrict f, ...);

//--- sys/attrs.h
__attribute__((warn_unused_result)) char *__counted_by(n) mk_must(int n);
__attribute__((warn_unused_result)) int fill_must(char *__counted_by(n) p, int n);
__attribute__((warn_unused_result)) char *__null_terminated name_must(void);

//--- types/attrs_types.h
#pragma clang safe_c types
#include <attrs.h>
char *mk_must(int n);
int fill_must(char *p, int n);
char *name_must(void);

//--- types/print_types.h
#pragma clang safe_c types
#include <print.h>
int snprintf(char *restrict s, __SIZE_TYPE__ n, const char *restrict f, ...);

//--- types/lib_types.h
#pragma clang safe_c types
#include <lib.h>
int fmt(char *s, unsigned long n, const char *f, ...);
char *last(const char *s, int c);
int peek_buf(const char *p, int n);
char *line(char *s, int n, void *f);
int put(char *s, int n);
int name(const char *s);
int g(char *buf, int n, const char **names);
int rd(char *__counted_by(*len) *out, int *len, const char *key, int m);
int sz(char *__counted_by(n) p, unsigned long n);
int nl(const char *s);
int gl(char *__counted_by(glen) p);

// CHECK: FunctionDecl {{.*}} prev {{.*}} fmt 'int (char *__single __counted_by(n), unsigned long, const char *__single __terminated_by(0), ...)'
// CHECK: FunctionDecl {{.*}} prev {{.*}} last 'char *__single __terminated_by(0)(const char *__single __terminated_by(0), int)'
// CHECK: FunctionDecl {{.*}} prev {{.*}} peek_buf 'int (const char *__single __counted_by(n), int)'
// CHECK: FunctionDecl {{.*}} prev {{.*}} line 'char *__single __terminated_by(0)(char *__single __counted_by(n), int, void *__single)'
// CHECK: FunctionDecl {{.*}} prev {{.*}} put 'int (char *__single __counted_by(n), int)'
// CHECK: FunctionDecl {{.*}} prev {{.*}} name 'int (const char *__single __terminated_by(0))'
// CHECK: FunctionDecl {{.*}} prev {{.*}} g 'int (char *__single __counted_by(n), int, const char *__single __terminated_by(0)*__single)'
// CHECK: FunctionDecl {{.*}} prev {{.*}} rd 'int (char *__single __counted_by(*len)*__single, int *__single, const char *__single __counted_by(m), int)'
// CHECK: FunctionDecl {{.*}} prev {{.*}} nl 'int (const char *__single __terminated_by(10))'

//--- types/lib_stated.h
#pragma clang safe_c types
#include <lib.h>
int fmt(char *__counted_by(n) s, unsigned long n,
        const char *__null_terminated f, ...);
char *__null_terminated last(const char *__null_terminated s, int c);
int put(char *__counted_by(n) s, int n);
int cmp(char *__counted_by(*len) dest, int *len);
char *__counted_by(*len) grab(int *len);
int rd(char *__counted_by(*len) *out, int *len, const char *__counted_by(m) key, int m);

//--- types/lib_differs.h
#pragma clang safe_c types
#include <lib.h>
int put(char *__counted_by(n - 1) s, int n); // expected-error {{conflicting '__counted_by' attribute with the previous function declaration}}
// expected-note@lib.h:6 {{previous declaration is here}}
int argv_n(char **argv, int n); // expected-error {{conflicting '__terminated_by' attribute with the previous function declaration}}
// expected-note@lib.h:12 {{previous declaration is here}}
int argv_t(char *__terminated_by(1) *__counted_by(n) argv, int n); // expected-error {{conflicting '__terminated_by' attribute with the previous function declaration}}
// expected-note@lib.h:13 {{previous declaration is here}}
char *__unsafe_indexable r1(const char *__unsafe_indexable s); // expected-error 2 {{conflicting '__terminated_by' attribute with the previous function declaration}} expected-error {{conflicting types for 'r1'}}
// expected-note@lib.h:14 3 {{previous declaration is here}}
char *k1(int a); // expected-error {{conflicting '__terminated_by' attribute with the previous function declaration}}
// expected-note@lib.h:18 {{previous declaration is here}}
char *__counted_by_or_null(n) mk(int n); // expected-error {{conflicting '__counted_by' attribute with the previous function declaration}}
// expected-note@lib.h:19 {{previous declaration is here}}

//--- use.c
#include <lib_types.h>
int main(void) {
  char d[8]; // expected-note 4 {{'d' declared here}}
  const char *nm[1] = {"a"};
  g(d, 9, nm); // expected-error {{passing array 'd' (which has 8 elements) to parameter 'buf' of type 'char *__single __counted_by(n)' (aka 'char *__single') with count value of 9 always fails}}
  fmt(d, sizeof d, "x");
  fmt(d, 9, "x"); // expected-error {{passing array 'd' (which has 8 elements) to parameter 's' of type 'char *__single __counted_by(n)' (aka 'char *__single') with count value of 9 always fails}}
  put(d, 9); // expected-error {{passing array 'd' (which has 8 elements) to parameter 's' of type 'char *__single __counted_by(n)' (aka 'char *__single') with count value of 9 always fails}}
  return peek_buf(d, 9) + name("x"); // expected-error {{passing array 'd' (which has 8 elements) to parameter 'p' of type 'const char *__single __counted_by(n)' (aka 'const char *__single') with count value of 9 always fails}}
}

//--- stated.c
// expected-no-diagnostics
#include <lib_stated.h>
int main(void) {
  char d[8];
  return fmt(d, sizeof d, "x") + put(d, 8);
}

//--- differs.c
#include <lib_differs.h>
int main(void) { return 0; }

//--- dump.c
#include <lib_types.h>

//--- builtin.c
// expected-no-diagnostics
#include <print_types.h>
int main(void) {
  char d[8];
  return snprintf(d, sizeof d, "x");
}

//--- attrs.c
#include <attrs_types.h>
void f(void) {
  char d[8];
  mk_must(4); // expected-error {{ignoring return value of function declared with 'warn_unused_result' attribute}}
  fill_must(d, 8); // expected-error {{ignoring return value of function declared with 'warn_unused_result' attribute}}
  name_must(); // expected-error {{ignoring return value of function declared with 'warn_unused_result' attribute}}
}
