// An element of a const table lies in the range of the table's initializer,
// zero-filled elements included; a table that can be written, is volatile, or
// has no initializer here gives no range.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not=compare --implicit-check-not=error:

static const unsigned char order[4] = {3, 2, 1, 0};
static const short extra[3] = {0, 5, 13};
static const int filled[4] = {[1] = 3, [2] = 2};
static const signed char low[2] = {-1, 1};
extern const int elsewhere[2];
static const volatile int changing[2] = {0, 1};
static _Thread_local int writable[2] = {0, 1};

int bits(int need) _Pre(need >= 0 && need <= 13);

int index_through(int *__counted_by(4) p, unsigned i) {
  return i < 4 ? p[order[i]] : 0;
}

int index_plus(int *__counted_by(n) p, unsigned long n, unsigned i) {
  return i < 4 && n >= 8 ? p[order[i] + 4] : 0;
}

int argument(unsigned i) { return i < 3 ? bits(extra[i]) : 0; }

int zero_filled(int *__counted_by(4) p, unsigned i) {
  return i < 4 ? p[filled[i]] : 0;
}

int in_function(int *__counted_by(3) p, unsigned i) {
  static const int inner[2] = {2, 1};
  return i < 2 ? p[inner[i]] : 0;
}

int one_past(int *__counted_by(3) p, unsigned i) {
  return i < 4 ? p[order[i]] : 0;
}
// CHECK: [[@LINE-2]]:18: error: Safe C cannot prove

int zero_filled_low(int *__counted_by(4) p, unsigned i) {
  return i < 4 ? p[filled[i] - 1] : 0;
}
// CHECK: [[@LINE-2]]:18: error: Safe C cannot prove

int negative(int *__counted_by(2) p, unsigned i) {
  return i < 2 ? p[low[i]] : 0;
}
// CHECK: [[@LINE-2]]:18: error: Safe C cannot prove

int no_initializer(int *__counted_by(2) p, unsigned i) {
  return i < 2 ? p[elsewhere[i]] : 0;
}
// CHECK: [[@LINE-2]]:18: error: Safe C cannot prove

int volatile_table(int *__counted_by(2) p, unsigned i) {
  return i < 2 ? p[changing[i]] : 0;
}
// CHECK: [[@LINE-2]]:18: error: Safe C cannot prove

int writable_table(int *__counted_by(2) p, unsigned i) {
  return i < 2 ? p[writable[i]] : 0;
}
// CHECK: [[@LINE-2]]:18: error: Safe C cannot prove
