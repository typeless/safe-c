// The length of a null-terminated string (a local string's strlen): '__null_terminated_to_indexable(p)' points at offset 0 of bounds of
// p's length, and 'strlen(p)' reads the same length, until a store that may
// write the string (any store but one to a cell of a slot that does not
// escape), a call, or a new value of p. Its operand, as strlen's argument, is
// not null: the nullability error at a conversion of a pointer that may be null
// keeps null out.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs %s 2>&1 | \
// RUN:   FileCheck %s --check-prefix=COMPARE --implicit-check-not=error:
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s --check-prefix=CORE
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -include safec.h \
// RUN:   -isystem %S/Inputs -mllvm -safe-c-print-core %s 2>&1 \
// RUN:   | FileCheck %s --check-prefix=NO-NULLABILITY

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
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'input[n - 1]' is in bounds
  return n > 0 ? input[n - 1] : 0;
}

int store_between(const char *__null_terminated s, char *other) {
  const char *input = __null_terminated_to_indexable(s);
  *other = 0;
  size_t n = strlen(s);
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'input[n - 1]' is in bounds
  return n > 0 ? input[n - 1] : 0;
}

int pointer_replaced(const char *__null_terminated s, const char *__null_terminated t) {
  const char *input = __null_terminated_to_indexable(s);
  s = t;
  size_t n = strlen(s);
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'input[n - 1]' is in bounds
  return n > 0 ? input[n - 1] : 0;
}

int slot_derived(void) {
  char text[8] = "abc";
  const char *__null_terminated p = "";
  __unsafe { p = __unsafe_null_terminated_from_indexable(text); }
  const char *input = __null_terminated_to_indexable(p);
  text[0] = 0;
  size_t n = strlen(p);
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'input[n - 1]' is in bounds
  return n > 0 ? input[n - 1] : 0;
}

void take_none(const char *_Nullable __counted_by(n) p, size_t n);

void nullable_operand(const char *__null_terminated _Nullable s) {
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: dereference of nullable pointer 'const char *__single __term
  const char *__indexable _Nullable q = __null_terminated_to_indexable(s);
  take_none(q, 0);
}

void nullable_const_operand(const char *__null_terminated _Nullable const s) {
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: dereference of nullable pointer 'const char *__single __term
  const char *__indexable _Nullable q = __null_terminated_to_indexable(s);
  take_none(q, 0);
}

const char *__null_terminated _Nullable maybe_string(void);

void nullable_local_operand(void) {
  const char *__null_terminated s = maybe_string();
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: dereference of nullable pointer 'const char *__single __term
  const char *__indexable q = __null_terminated_to_indexable(s);
  take_none(q, 0);
}

// CORE-LABEL: core reassigned_parameter
// CORE: [[P:%[0-9]+]] = load const char *__single __terminated_by(0)
// CORE-NEXT: assume bounds([[P]], 0) string-length
// CORE-NEXT: [[L:%[0-9]+]] = length [[P]]
// NO-NULLABILITY-LABEL: core reassigned_parameter
// NO-NULLABILITY-NOT: string-length
// NO-NULLABILITY-LABEL: core element_length
void reassigned_parameter(const char *__null_terminated s) {
  s = maybe_string();
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: dereference of nullable pointer 'const char *__single __term
  const char *__indexable q = __null_terminated_to_indexable(s);
  take_none(q, 0);
}

static const char *__null_terminated const table[2] = {"a", "bc"};

// CORE-LABEL: core element_length
// CORE: [[E:%[0-9]+]] = load const char *__single __terminated_by(0)
// CORE-NEXT: assume when nonnull([[E]]): bounds([[E]], 1) single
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
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove the buffer passed to 'take_none' holds as much as the size or count passed with it
  take_none(q, n);
}
