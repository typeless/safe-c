// The prover keeps no fact about a '_Thread_variable', since any call may
// change one, and a call whose '_Writes' names nothing, or a store to one,
// ends no other fact. The nullability check drops a test of one at each call.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t/types -fsyntax-only -Xclang -verify %t/facts.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -fsyntax-only -Xclang -verify %t/own.c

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
int stored(const int *__counted_by(4) a, struct at *at) {
  if (at->pos < 0 || at->pos >= 4)
    return 0;
  codec_error = 1;
  codec_state = 1;
  return a[at->pos];
}

//--- own.c
// expected-note@* {{above stopped the ownership check}}
// expected-note@* 1+{{check it before the access}}
// expected-note@* 1+{{add a null check before dereferencing}}
struct failure {
  const char *_Static _Nullable reason;
  int at;
};
struct at {
  int pos;
};
static _Thread_local struct failure last _Thread_variable;
int quiet(void) _Writes();
int kept(const int *__counted_by(4) a, struct at *at) {
  if (at->pos < 0 || at->pos >= 4)
    return 0;
  last.reason = "bad";
  last.at = 7;
  last = (struct failure){0};
  (void)quiet();
  return a[at->pos];
}
int changed_field(const int *__counted_by(4) a) {
  if (last.at < 0 || last.at >= 4)
    return 0;
  (void)quiet();
  return a[last.at]; // expected-error {{cannot prove}}
}
int changed_stored(const int *__counted_by(4) a) {
  last.at = 0;
  (void)quiet();
  return a[last.at]; // expected-error {{cannot prove}}
}
int changed_pointer(void) {
  if (!last.reason)
    return 0;
  (void)quiet();
  return last.reason[0]; // expected-error {{dereference of nullable pointer}}
}
int changed_in_condition(void) {
  if (last.reason && quiet())
    return last.reason[0]; // expected-error {{dereference of nullable pointer}}
  return 0;
}
int tested_pointer(void) {
  if (!last.reason)
    return 0;
  return last.reason[0];
}
void done(int *p) _Writes();
int changed_by_cleanup(void) {
  if (!last.reason)
    return 0;
  {
    __attribute__((cleanup(done))) int i = 0;
  }
  return last.reason[0]; // expected-error {{dereference of nullable pointer}}
}
int copied(const int *__counted_by(4) a) {
  const struct failure now = last;
  if (now.at < 0 || now.at >= 4 || !now.reason)
    return 0;
  (void)quiet();
  return a[now.at] + now.reason[0];
}
