// A bitwise and with an operand of at least 0 lies between 0 and that
// operand.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=unproven --implicit-check-not=error:

typedef unsigned short uint16_t;
typedef unsigned char uint8_t;

uint8_t window[256];

uint8_t constant_mask(uint16_t h) { return window[h & 255]; }

uint8_t mask_first(int h) { return window[255 & h]; }

uint8_t computed_mask(uint16_t h) {
  uint16_t mask = (1 << 8) - 1;
  return window[h & mask];
}

struct ring {
  uint16_t head;
};

void put(struct ring *r, uint8_t c) {
  uint16_t mask = 255;
  window[r->head++ & mask] = c;
}

uint8_t mask_may_be_negative(int h, int m) {
  if (m > 255)
    return 0;
  // COMPARE: safe-c-core-and.c:[[@LINE+1]]:10: error: Safe C cannot prove
  return window[h & m];
}

uint8_t mask_too_large(int h) {
  // COMPARE: safe-c-core-and.c:[[@LINE+1]]:10: error: Safe C cannot prove
  return window[h & 256];
}
