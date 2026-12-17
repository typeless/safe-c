// An indexable pointer converted to a terminated one: the core checks that a
// terminator lies in the pointer's bounds, and a string literal, from its
// start, holds its terminator (safe-c-notes/core-language.md).
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s

int printf(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
void take(const char *__null_terminated s);
void take_ints(const int *__null_terminated s);
void take_minus_one(const char *__terminated_by(-1) s);

// CHECK-LABEL: core literal
// CHECK: [[G:%[0-9]+]] = global '"abc"'
// CHECK-NEXT: assume terminated([[G]]) string-literal
// CHECK-NEXT: [[P:%[0-9]+]] = narrow [[G]], 4
// CHECK: check terminated([[P]]) term-from-indexable '"abc"'
// CHECK-NEXT: = call unknown<TerminatedByFromIndexableExpr>([[P]])
void literal(void) { printf("%s\n", "abc"); }

// CHECK-LABEL: core window
// CHECK: check terminated({{%[0-9]+}}) term-from-indexable 'w'
void window(void) {
  const char *__counted_by(2) w = "abc";
  printf("%s\n", w);
}

void past_start(void) { printf("%s\n", "abc" + 1); }

void buffer(void) {
  char b[4] = "abc";
  // COMPARE: compare lost term-from-indexable {{.*}}safe-c-core-terminated.c:[[@LINE+1]]:18 'b'
  printf("%s\n", b);
}

// CHECK-LABEL: core via_store
// CHECK: check terminated({{%[0-9]+}}) term-from-indexable 's'
void via_store(void) {
  const char *s = "abc";
  take(s);
}

// COMPARE: compare gained term-from-indexable {{.*}}safe-c-core-terminated.c:[[@LINE+1]]:36 '('
void comma(int c) { printf("%s\n", (c, "abc")); }

// CHECK-LABEL: core ints
// CHECK: [[H:%[0-9]+]] = havoc int
// CHECK: check ne int [[H]], 0 term-from-indexable 'a'
void ints(void) {
  int a[3] = {1, 2, 0};
  take_ints(a);
}

// CHECK-LABEL: core to_terminator
// CHECK: [[T:%[0-9]+]] = havoc int
// CHECK: check ne int [[T]], 0 term-from-indexable '__unsafe_null_terminated_from_indexable("abc", &"abc"[3])'
void to_terminator(void) {
  __unsafe { printf("%s\n", __unsafe_null_terminated_from_indexable("abc", &"abc"[3])); }
}

// CHECK-LABEL: core minus_one
// CHECK: [[M:%[0-9]+]] = havoc int
// CHECK: check ne int [[M]], 0 term-from-indexable 'b'
void minus_one(void) {
  char b[4] = {'a', 'b', 'c', -1};
  take_minus_one(b);
}
