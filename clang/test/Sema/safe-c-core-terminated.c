// An indexable pointer converted to a terminated one: the core checks that a
// terminator lies in the pointer's bounds, and a string literal, from its
// start, holds its terminator (safe-c-notes/core-language.md).
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h %s 2>&1 | FileCheck %s \
// RUN:   --check-prefix=ERROR --implicit-check-not=error:
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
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
  // ERROR: :[[@LINE+2]]:{{[0-9]+}}: error: '%s' reads until a zero byte, and nothing says this pointer
  // ERROR: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds
  printf("%s\n", w);
}

// ERROR: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds
void past_start(void) { printf("%s\n", "abc" + 1); }

void buffer(void) {
  char b[4] = "abc";
  printf("%s\n", b);
}

// CHECK-LABEL: core via_store
// CHECK: check terminated({{%[0-9]+}}) term-from-indexable 's'
void via_store(void) {
  const char *s = "abc";
  // ERROR: :[[@LINE+1]]:{{[0-9]+}}: error: a buffer passed as a terminated string is checked for its te
  take(s);
}

void comma(int c) { printf("%s\n", (c, "abc")); }

// CHECK-LABEL: core ints
// CHECK: [[H:%[0-9]+]] = havoc int
// CHECK: check ne int [[H]], 0 term-from-indexable 'a'
void ints(void) {
  int a[3] = {1, 2, 0};
  // ERROR: :[[@LINE+2]]:{{[0-9]+}}: error: a buffer passed as a terminated string is checked for its te
  // ERROR: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds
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
  // ERROR: :[[@LINE+2]]:{{[0-9]+}}: error: a buffer passed as a terminated string is checked for its te
  // ERROR: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds
  take_minus_one(b);
}
