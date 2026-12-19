// A struct invariant's constant bound on a field reaches the field's value,
// also when the invariant compares a converted copy of the field.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=unproven --implicit-check-not=error:

typedef unsigned short uint16_t;
typedef unsigned char uint8_t;

typedef struct {
  uint16_t size;
  uint8_t buffer[512];
} _Invariant(size <= 256) window;

uint8_t at_size(window *w) { return w->buffer[w->size]; }

uint8_t past_the_offset(window *w) { return w->buffer[255 + w->size]; }

uint8_t copied_first(window *w) {
  int n = w->size;
  return w->buffer[n];
}

uint8_t sum_to_end(window *w) {
  const uint16_t end = 256 + w->size;
  uint8_t s = 0;
  for (uint16_t i = 0; i < end; i++)
    s += w->buffer[i];
  return s;
}

uint8_t past_the_buffer(window *w) {
  // COMPARE: safe-c-core-invariant-bound.c:[[@LINE+1]]:10: error: Safe C cannot prove
  return w->buffer[256 + w->size];
}
