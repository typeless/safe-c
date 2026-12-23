// The prover keeps no fact about a '_Thread_variable', since any call may
// change one, and a call whose '_Writes' names nothing ends no other fact.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/facts.c

//--- sys/codec.h
extern int *codec_error_address(void);
#define codec_error (*codec_error_address())
extern _Thread_local int codec_state;
int codec_open(int kind);

//--- types/codec_types.h
#include <codec.h>
#pragma clang safe_c types
int *codec_error_address(void) _Writes() _Thread_variable;
extern _Thread_local int codec_state _Thread_variable;
int codec_open(int kind) _Writes();

//--- facts.c
// expected-note@* {{above stopped the ownership check}}
// expected-note@* 2{{check it first}}
#include "codec_types.h"
struct at {
  int pos;
};
int kept(const int *__counted_by(4) a, struct at *at) {
  if (at->pos < 0 || at->pos >= 4)
    return 0;
  (void)codec_open(1);
  return a[at->pos];
}
int changed_variable(const int *__counted_by(4) a) {
  if (codec_state < 0 || codec_state >= 4)
    return 0;
  (void)codec_open(1);
  return a[codec_state]; // expected-error {{cannot prove}}
}
int changed_result(const int *__counted_by(4) a) {
  if (codec_error < 0 || codec_error >= 4)
    return 0;
  (void)codec_open(1);
  return a[codec_error]; // expected-error {{cannot prove}}
}
int copied(const int *__counted_by(4) a) {
  int state = codec_state;
  if (state < 0 || state >= 4)
    return 0;
  (void)codec_open(1);
  return a[state];
}
