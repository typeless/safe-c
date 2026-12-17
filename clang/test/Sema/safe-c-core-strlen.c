// The length of a null-terminated string (the old prover's strlen of a local
// string): '__null_terminated_to_indexable(p)' points at offset 0 of bounds of
// p's length, and 'strlen(p)' reads the same length, until a store that may
// write the string (any store but one to a cell of a slot that does not
// escape), a call, or a new value of p. The conversion first checks that p is
// not null.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained --implicit-check-not=unproven
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s --check-prefix=CORE

#include "Inputs/safe-c-static-bounds-libc-types.h"

typedef __SIZE_TYPE__ size_t;
void touch(void);

int convert_first(const char *__null_terminated s) {
  const unsigned char *input = (const unsigned char *)__null_terminated_to_indexable(s);
  size_t n = strlen(s), i, k = 0;
  for (i = 0; i < n; i++)
    if (input[i] == '"')
      k++;
  return (int)k;
}

int length_first(const char *__null_terminated s) {
  size_t n = strlen(s), i, k = 0;
  const char *input = __null_terminated_to_indexable(s);
  for (i = 0; i < n; i++)
    if (input[i] == '"')
      k++;
  return (int)k;
}

int convert_twice(const char *__null_terminated s, const char *__null_terminated t) {
  const char *a = __null_terminated_to_indexable(s);
  const char *b = __null_terminated_to_indexable(t);
  size_t n = strlen(s);
  if (n > 0)
    return a[n - 1] + (int)strlen(t) + (b == a);
  return 0;
}

int call_between(const char *__null_terminated s) {
  const char *input = __null_terminated_to_indexable(s);
  touch();
  size_t n = strlen(s);
  // COMPARE: safe-c-core-strlen.c:[[@LINE+1]]:18: error: Safe C cannot prove 'input[n - 1]'
  return n > 0 ? input[n - 1] : 0;
}

int store_between(const char *__null_terminated s, char *other) {
  const char *input = __null_terminated_to_indexable(s);
  *other = 0;
  size_t n = strlen(s);
  // COMPARE: safe-c-core-strlen.c:[[@LINE+1]]:18: error: Safe C cannot prove 'input[n - 1]'
  return n > 0 ? input[n - 1] : 0;
}

int pointer_replaced(const char *__null_terminated s, const char *__null_terminated t) {
  const char *input = __null_terminated_to_indexable(s);
  s = t;
  size_t n = strlen(s);
  // COMPARE: safe-c-core-strlen.c:[[@LINE+1]]:18: error: Safe C cannot prove 'input[n - 1]'
  return n > 0 ? input[n - 1] : 0;
}

int slot_derived(void) {
  char text[8] = "abc";
  const char *__null_terminated p = "";
  __unsafe { p = __unsafe_null_terminated_from_indexable(text); }
  const char *input = __null_terminated_to_indexable(p);
  text[0] = 0;
  size_t n = strlen(p);
  // COMPARE: safe-c-core-strlen.c:[[@LINE+1]]:18: error: Safe C cannot prove 'input[n - 1]'
  return n > 0 ? input[n - 1] : 0;
  // COMPARE: compare lost term-from-indexable {{.*}}safe-c-core-strlen.c:[[@LINE-6]]:18 '__unsafe_null_terminated_from_indexable(text)'
  // COMPARE: compare one-sided-new-unproven term-to-indexable {{.*}}safe-c-core-strlen.c:[[@LINE-6]]:23 '__null_terminated_to_indexable(p)'
}

void take_none(const char *_Nullable __counted_by(n) p, size_t n);

void nullable_operand(const char *__null_terminated _Nullable s) {
  // COMPARE: compare gained bounds-check {{.*}}safe-c-core-strlen.c:[[@LINE+3]]:3 'take_none(q, 0)'
  // COMPARE: compare one-sided-new-unproven term-to-indexable {{.*}}safe-c-core-strlen.c:[[@LINE+1]]:41 '__null_terminated_to_indexable(s)'
  const char *__indexable _Nullable q = __null_terminated_to_indexable(s);
  take_none(q, 0);
}

void nullable_const_operand(const char *__null_terminated _Nullable const s) {
  // COMPARE: compare gained bounds-check {{.*}}safe-c-core-strlen.c:[[@LINE+3]]:3 'take_none(q, 0)'
  // COMPARE: compare one-sided-new-unproven term-to-indexable {{.*}}safe-c-core-strlen.c:[[@LINE+1]]:41 '__null_terminated_to_indexable(s)'
  const char *__indexable _Nullable q = __null_terminated_to_indexable(s);
  take_none(q, 0);
}

const char *__null_terminated _Nullable maybe_string(void);

void nullable_local_operand(void) {
  const char *__null_terminated s = maybe_string();
  // COMPARE: compare one-sided-new-unproven term-to-indexable {{.*}}safe-c-core-strlen.c:[[@LINE+1]]:31 '__null_terminated_to_indexable(s)'
  const char *__indexable q = __null_terminated_to_indexable(s);
  take_none(q, 0);
}

// CORE-LABEL: core reassigned_parameter
// CORE: [[P:%[0-9]+]] = load const char *__single __terminated_by(0)
// CORE-NEXT: check bounds([[P]], 0) term-to-indexable '__null_terminated_to_indexable(s)'
// CORE-NEXT: [[L:%[0-9]+]] = length [[P]]
void reassigned_parameter(const char *__null_terminated s) {
  s = maybe_string();
  // COMPARE: compare one-sided-new-unproven term-to-indexable {{.*}}safe-c-core-strlen.c:[[@LINE+1]]:31 '__null_terminated_to_indexable(s)'
  const char *__indexable q = __null_terminated_to_indexable(s);
  take_none(q, 0);
}

static const char *__null_terminated const table[2] = {"a", "bc"};

// CORE-LABEL: core element_length
// CORE: [[E:%[0-9]+]] = load const char *__single __terminated_by(0)
// CORE-NEXT: assume bounds_or_null([[E]], 1) single
// CORE-NEXT: assume bounds([[E]], 0) string-length
// CORE-NEXT: {{%[0-9]+}} = length [[E]]
size_t element_length(unsigned i) {
  return i < 2 ? strlen(table[i]) : 0;
}

void element_length_then_convert(unsigned i) {
  if (i >= 2)
    return;
  const char *__null_terminated s = table[i];
  size_t n = strlen(s);
  touch();
  const char *__indexable q = __null_terminated_to_indexable(s);
  take_none(q, n);
}
