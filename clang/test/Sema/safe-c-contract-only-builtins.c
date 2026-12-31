// The conditions _Terminated, _Writes and _WritesZero stand for are written in
// a contract only: in a body they have no value, and compiled code would crash.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s
// RUN: %clang_cc1 -fsyntax-only -verify=expected %s -DPLAIN

int writes(int n) {
  int m = 0;
  return __builtin_safec_writes(&m, n); // expected-error {{'__builtin_safec_writes' is a condition of a contract; use it in a '_Pre', '_Post' or '_Invariant'}}
}
int writes_zero(int n) {
  int m = 0;
  return __builtin_safec_writes_zero(n, n, &m); // expected-error {{'__builtin_safec_writes_zero' is a condition of a contract}}
}
int terminated(const char *p) {
  return __builtin_safec_terminated(p); // expected-error {{'__builtin_safec_terminated' is a condition of a contract}}
}
int range(int n) {
  return __builtin_safec_range(0, n); // expected-error {{'__builtin_safec_range' is a condition of a contract}}
}
#ifndef PLAIN
void in_a_contract(int *p) _Writes(p);
__unsafe int in_unsafe_code(int n) {
  int m = 0;
  return __builtin_safec_writes(&m, n); // expected-error {{'__builtin_safec_writes' is a condition of a contract}}
}
#endif
