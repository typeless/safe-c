// A library whose objects are freed by its own function through the owner's
// address, 'void frame_free(struct frame **f)' (FFmpeg's av_frame_free): the
// program's redeclaration says 'T *_Owned _Nullable *_Empties f', and to the
// caller 'frame_free(&f)' is 'free(f); f = NULL;'. The maker names it with
// 'malloc(frame_free, 1)', so no other free may take what it made. After
// 'frame_free(&f)', 'f' may be null: the nullability analysis rejects a use
// (null.c) before the ownership check runs.
// REQUIRES: system-darwin
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -isystem %t/sys -fsyntax-only -ferror-limit=0 -Xclang -verify %t/a.c
// RUN: %clang -fsafe-c -isystem %t/sys -fsyntax-only -Xclang -verify %t/body.c
// RUN: %clang -fsafe-c -isystem %t/sys -fsyntax-only -Xclang -verify %t/wide.c
// RUN: %clang -fsafe-c -isystem %t/sys -fsyntax-only -Xclang -verify %t/bare.c
// RUN: %clang -fsafe-c -isystem %t/sys -fsyntax-only -Xclang -verify %t/null.c

//--- sys/frame.h
struct frame { int width; };
struct frame *frame_alloc(void);
void frame_free(struct frame **f);

//--- contract.h
#include <frame.h>
#pragma clang safe_c types
void frame_free(struct frame *_Owned _Nullable *_Empties f);
struct frame *_Owned _Nullable frame_alloc(void) __attribute__((malloc(frame_free, 1)));

//--- a.c
#include "contract.h"
#include <stdlib.h>
int ok(void) {
  struct frame *__single _Owned _Nullable f = frame_alloc();
  if (!f)
    return 0;
  int w = f->width;
  frame_free(&f);
  return w;
}
// The second call is given null, which frees nothing.
void twice(void) {
  struct frame *__single _Owned _Nullable f = frame_alloc();
  frame_free(&f);
  frame_free(&f);
}
int leaked(void) {
  struct frame *__single _Owned _Nullable f = frame_alloc();
  return f ? 1 : 0; // expected-error {{'f' still owns memory when the function returns}}
}
void wrong_free(void) {
  struct frame *__single _Owned _Nullable f = frame_alloc();
  free(f); // expected-error {{this was made by 'frame_alloc', so 'frame_free' must free it, not 'free'}}
}
void wrong_maker(void) {
  struct frame *__single _Owned _Nullable f = calloc(1, sizeof(struct frame));
  frame_free(&f); // expected-error {{this was made by 'calloc', so 'free' must free it, not 'frame_free'}}
}

//--- body.c
#include <frame.h>
// The checker does not yet prove a body leaves '*p' null.
void mine(struct frame *_Owned _Nullable *_Empties p) {} // expected-error {{an '_Empties' owner out parameter is not yet checked in a function body}}

//--- wide.c
#include "contract.h"
// A local pointer carries bounds unless it is '__single'; a cast would let it
// hold the wrong ones.
void f(void) {
  struct frame *_Owned _Nullable f = frame_alloc();
  // expected-note@contract.h:3 {{passing argument to parameter 'f' here}}
  frame_free(&f); // expected-error {{the address of 'f' is passed where a pointer to one element is stored, so 'f' must be one too; declare it '__single'}}
}

//--- bare_types.h
#include <frame.h>
#pragma clang safe_c types
struct frame *frame_alloc(void);

//--- bare.c
#include "bare_types.h"
// Without the contract: the one error, not also "called only by name".
void f(void) {
  struct frame *f = frame_alloc(); // expected-note {{declare it as 'struct frame *__single f;'}}
  // expected-note@frame.h:3 {{passing argument to parameter 'f' here}}
  frame_free(&f); // expected-error {{incompatible nested pointer type}}
}

//--- null.c
#include "contract.h"
int used_after(void) {
  struct frame *__single _Owned _Nullable f = frame_alloc();
  if (!f)
    return 0;
  frame_free(&f);
  return f->width; // expected-error {{dereference of nullable pointer}} expected-note {{add a null check}}
}
