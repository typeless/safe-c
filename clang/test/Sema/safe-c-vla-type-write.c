// A write in an expression that a variably modified type makes the compiler
// evaluate, outside the sizes the CFG holds, is seen by no checker.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety \
// RUN:   -fnullability-safety -fnullability-default=nonnull -include safec.h %s 2>&1 | \
// RUN:   FileCheck %s --check-prefix=RUNTIME
// RUNTIME-COUNT-11: error: a write or a jump in an expression
// RUNTIME-NOT: error: a write or a jump in an expression

int touch(int *p);

unsigned long local_write_in_operand(int n) {
  int i = 0;
  int vl[n][n];
  return sizeof(*(i = 9, vl)) + (unsigned long)i; // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
}

int local_write_in_typeof(int n) {
  int i = 0;
  int vl[n][n];
  typeof(*(i = 9, vl)) row; // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
  (void)row;
  return i;
}

int escape_in_typeof(int n) {
  int t[2] = {1, 1};
  int s0 = 0;
  int *__single r = &s0;
  int vl[n][n];
  typeof(vl[(r = &t[0], 0)]) row; // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
  (void)row;
  return *r;
}

int escape_in_typedef(int n) {
  int t[2] = {1, 1};
  int s0 = 0;
  int *__single r = &s0;
  typedef int (*PT)[(r = &t[0], n)]; // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}}
  return *r + (int)sizeof(PT);
}

unsigned long decay_in_countof(int n) {
  int t[2] = {1, 1};
  int s0 = 0;
  int *__single r = &s0;
  return _Countof(int[(r = t, n)]) + (unsigned long)*r; // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}}
}

unsigned long write_in_sizeof_of_typeof(int n) {
  int i = 0;
  return sizeof(__typeof__(int[(i = 9, n)])) + (unsigned long)i; // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}}
}

int write_in_unsafe_block(int n) {
  int i = 0;
  int vl[n][n];
  __unsafe {
    typeof(*(i = 9, vl)) row; // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}}
    (void)row;
  }
  return i;
}

int write_in_nested_declaration(int n) {
  int i = 0;
  int vl[n][n];
  typeof(*({ int w[(i = 9, n)]; (void)w; vl; })) row; // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
  (void)row;
  return i;
}

unsigned long call_in_operand(int n) {
  int i = 0;
  int vl[n][n];
  return sizeof(vl[touch(&i)]) + (unsigned long)i; // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
}

int held_sizes(int n, volatile int *v) {
  int i = 0;
  int w[(i = 2, n)];
  unsigned long z = sizeof(int[(i = 3, n)]);
  int vl[n][n];
  typeof(vl[*v % n]) row; // expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
  (void)w;
  (void)z;
  (void)row;
  return i;
}

int jump_out_of_operand(int n, int k) {
  int a[4] = {0, 0, 0, 0};
  int i = 9;
  if (n < 1 || n > 4)
    return 0;
  int vl[n][n];
  unsigned long z = sizeof(*({ if (k) goto out; vl; })); // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
  (void)z;
  i = 0;
out:
  return a[i];
}

__attribute__((pure)) int peek(int *p);

int pure_call_in_typeof(int n) {
  int i = 0;
  int vl[n][n];
  typeof(vl[peek(&i)]) row; // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
  (void)row;
  return i;
}
