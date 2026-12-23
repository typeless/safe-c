// Types the lowering cannot size. A function Sema reported an error in keeps
// expressions and declarations whose type error recovery left without a size
// (a '<dependent type>' expression, an undeduced '__auto_type'): their slots
// get no bytes. A pointer to a variably modified row whose length the
// prototype does not name ('int (*)[*]') gets a row size of unknown count.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s

int atoi(const char *__null_terminated s); // expected-error {{this declaration of 'atoi' here is believed as the library's contract}}

// CHECK-LABEL: core recovered_conditional
// CHECK: slot {{[0-9]+}} {{.*}}: <dependent type> 0 bytes
int recovered_conditional(void) {
  char b[4] = "abc";
  return atoi(b) ? 1 : 2; // expected-error {{'atoi' is undefined for a number too big; use 'strtol'}}
}

// CHECK-LABEL: core undeduced_auto
// CHECK: slot {{[0-9]+}} q : __auto_type 0 bytes
int undeduced_auto(const char *__counted_by(n) p, int n) {
  __auto_type q = p; // expected-error {{passing '__counted_by' pointer as '__auto_type' initializer is not yet supported}} expected-error {{Safe C has no rules for this kind of type ('Auto')}}
  (void)q;
  return 0;
}

int rows(int n, int p[n][n]);

// CHECK-LABEL: core unnamed_row_length
// CHECK: [[N:%[0-9]+]] = havoc __size_t
// CHECK: = mul __size_t [[N]], 4
int unnamed_row_length(void) {
  int vl[2][2] = {{0}};
  return rows(2, vl); // expected-error {{the length in this pointer's type}} expected-error {{Safe C cannot prove the buffer passed to 'rows'}} expected-note {{compare the size or count with the buffer's before the call}}
}
