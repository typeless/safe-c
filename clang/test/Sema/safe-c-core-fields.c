// A field read through a pointer (F5's memory part, field places): a load
// through a pointer derived from no slot records its value under the
// pointer's term, its constant offset and its type, and a second load of the
// same place reads the same value, until a store that may write it (any store
// but one to a cell of a slot that does not escape), a call, or a new value of
// the pointer.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained

#include "Inputs/safe-c-static-bounds-libc-types.h"

typedef struct {
  const unsigned char *__counted_by(length) content;
  unsigned long length;
  unsigned long offset;
} buf;

void touch(void);
int table[4];

int peek(buf *buffer) {
  if (buffer->offset < buffer->length)
    return buffer->content[buffer->offset];
  return 0;
}

int peek_at_offset(buf *buffer) {
  if ((buffer->offset + 0) < buffer->length)
    return (buffer->content + buffer->offset)[0];
  return 0;
}

int skip(buf *buffer) {
  while (buffer->offset < buffer->length &&
         (buffer->content + buffer->offset)[0] <= 32)
    buffer->offset++;
  return 0;
}

int local_store_between(buf *buffer) {
  int k = 0;
  if (buffer->offset < buffer->length) {
    k = 1;
    return buffer->content[buffer->offset] + k;
  }
  return 0;
}

int call_between(buf *buffer) {
  if (buffer->offset < buffer->length) {
    touch();
    return buffer->content[buffer->offset];
  }
  return 0;
}

int store_between(buf *buffer, unsigned long *other) {
  if (buffer->offset < buffer->length) {
    *other = 7;
    return buffer->content[buffer->offset];
  }
  return 0;
}

int base_replaced(buf *buffer, buf *next) {
  if (buffer->offset < buffer->length) {
    buffer = next;
    return buffer->content[buffer->offset];
  }
  return 0;
}

int slot_derived(unsigned long i) {
  unsigned long arr[4] = {0, 0, 0, 0};
  unsigned long *q = &arr[i & 3];
// COMPARE: compare lost deref {{.*}}safe-c-core-fields.c:[[@LINE+1]]:7 '*q'
  if (*q < 4) {
    arr[0] = 100;
// COMPARE: compare lost deref {{.*}}safe-c-core-fields.c:[[@LINE+1]]:18 '*q'
    return table[*q];
  }
  return 0;
}

typedef struct {
  const unsigned char *__counted_by(length) content;
  unsigned long length;
  unsigned long offset;
  unsigned flag : 3;
} flagged;

int aggregate_between(buf *buffer, buf *next) {
  if (buffer->offset < buffer->length) {
    *buffer = *next;
    return buffer->content[buffer->offset];
  }
  return 0;
}

int bitfield_between(flagged *f) {
  if (f->offset < f->length) {
    f->flag = 2;
// COMPARE: compare lost subscript {{.*}}safe-c-core-fields.c:[[@LINE+1]]:12 'f->content[f->offset]'
    return f->content[f->offset];
  }
  return 0;
}

int volatile_between(buf *buffer, volatile unsigned long *v) {
  if (buffer->offset < buffer->length) {
    *v = 5;
    return buffer->content[buffer->offset];
  }
  return 0;
}

int atomic_between(buf *buffer, _Atomic int *a) {
  if (buffer->offset < buffer->length) {
    *a = 5;
    return buffer->content[buffer->offset];
  }
  return 0;
}

typedef union {
  double d;
  unsigned long n;
} number;

typedef struct {
  const unsigned char *__counted_by(length) content;
  unsigned long length;
  number at;
} by_union;

int float_store_between(by_union *b) {
  if (b->at.n < b->length) {
    b->at.d = 1.0e300;
    return b->content[b->at.n];
  }
  return 0;
}

int float_increment_between(by_union *b) {
  if (b->at.n < b->length) {
    b->at.d++;
    return b->content[b->at.n];
  }
  return 0;
}
