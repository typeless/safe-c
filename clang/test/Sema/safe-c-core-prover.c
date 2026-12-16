// The core prover's integer rules: a value is exact only where its type holds
// it, a conversion to a narrower or other-signed type gives the type's range,
// and a product or a difference is bounded by its operands' intervals. A key
// only the core proves prints 'gained'; a key neither side proves prints
// nothing.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --implicit-check-not=gained

int a256[256];
int a128[128];
int a2[2];
int big[70000];

int unsigned_char_index(unsigned char c) { return a256[c]; }
int signed_char_index(signed char c) { return a256[c]; }
int signed_char_as_unsigned(signed char c) { return a256[(unsigned char)c]; }
int unsigned_char_past_end(unsigned char c) { return a128[c]; }
// CHECK: compare gained subscript {{.*}}safe-c-core-prover.c:[[@LINE+1]]:56 'big[c * d]'
int product(unsigned char c, unsigned char d) { return big[c * d]; }
int difference(unsigned char c, unsigned char d) { return a256[c - d]; }
int wrapped_sum(unsigned char c) { return a256[(unsigned char)(c + 1)]; }
int unsigned_as_signed(unsigned char c) { return a256[(signed char)c]; }
int bool_index(_Bool b) { return a2[b]; }
int bool_past_end(_Bool b) { return a2[b + 1]; }
int negated(signed char c) { return a128[-c]; }
int square_past_end(signed char c) { return a256[c * c]; }
int square(signed char c) { return big[c * c]; }
int truncated_unsigned_long(unsigned long u) { return a256[(unsigned char)u]; }
int plain_char(char c) { return a256[c]; }
// CHECK: compare gained subscript {{.*}}safe-c-core-prover.c:[[@LINE+1]]:51 'a256[-c + 255]'
int reflected(unsigned char c) { return a256[c] + a256[-c + 255]; }
