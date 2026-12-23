// Direct calls and the function's own body read its contract from its type:
// one added by a later declaration, one kept from an earlier declaration, and
// one that __typeof__ gives.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s

#include <safe-c-static-bounds-libc.h>

static int post_fn(char *__counted_by(n) s, int n) _Post(return >= 0) { return 0; }

int added(int n);
int added(int n) _Pre(n >= 1);
int calls_added(int m) { return added(m); } // expected-error {{Safe C cannot prove 'm >= 1', which 'added' requires of every caller}} \
    // expected-note@-1 {{the '_Pre' is here}} expected-note {{check it before the call, for example: if (m < 1) return -1;}}

int inherited(int n) _Pre(n >= 1);
int inherited(int n);
int calls_inherited(int m) { return inherited(m); } // expected-error {{Safe C cannot prove 'm >= 1', which 'inherited' requires of every caller}} \
    // expected-note@-2 {{the '_Pre' is here}} expected-note {{check it before the call, for example: if (m < 1) return -1;}}

__typeof__(post_fn) liar;
int liar(char *__counted_by(n) s, int n) { return -5; } // expected-error {{Safe C cannot prove '(-5) >= 0' at this return from 'liar'}} \
    // expected-note@9 {{the function promises it here}} expected-note {{return here only after a check that rules out '(-5) < 0'}}
