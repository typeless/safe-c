// '#pragma clang safe_c legacy' marks a header as code Safe C does not check:
// its declarations are trusted like a system header's. It is the allowed,
// searchable form of '#pragma clang system_header', which Safe C rejects, and
// it cannot apply to the file being compiled.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -I %t -Rsafe-c-unsafe -verify %t/main.c
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -I %t -verify=self %t/self.c
// '#pragma clang safe_c header' is the inverse: the rest of the header is
// Safe C code even when a system include directory (-isystem) finds it.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -isystem %t/sys -verify=header %t/marked.c
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -isystem %t/sys -I %t -verify=nested %t/nested.c
// Control: the same headers without -fsafe-c are plain C.
// RUN: %clang_cc1 -fsyntax-only -I %t -verify=plain %t/main.c

//--- legacy.h
#pragma clang safe_c legacy
static inline int third(int *p) { return p[2]; }

//--- checked.h
static inline int third_checked(int *p) { return p[2]; }

//--- main.c
// expected-remark@legacy.h:1 {{legacy header: Safe C trusts its declarations and does not check its code}}
// expected-error@checked.h:1 {{array subscript on single pointer 'p' must use a constant index of 0}}
// expected-note@checked.h:1 {{__counted_by}}
// plain-no-diagnostics
#include "legacy.h"
#include "checked.h"
int use(int *p) { return third(p) + third_checked(p); } // expected-error {{nothing says how much memory 'third' accesses}}

//--- sys/marked.h
#pragma clang safe_c header
static inline int third_marked(int *p) { return p[2]; }

//--- sys/unmarked.h
static inline int third_unmarked(int *p) { return p[2]; }

//--- sys/nested.h
#pragma clang safe_c header
static inline int third_nested(int *p) { return p[2]; }

//--- sys/umbrella.h
#include <nested.h>

//--- sys/nested_legacy.h
#pragma clang safe_c header
static inline int third_nested_legacy(int *p) { return p[2]; }

//--- legacy_umbrella.h
#pragma clang safe_c legacy
#include <nested_legacy.h>

//--- sys/marked_then_system.h
#pragma clang safe_c header
#pragma clang system_header

//--- nested.c
// nested-error@sys/nested.h:2 {{array subscript on single pointer 'p' must use a constant index of 0}}
// nested-note@sys/nested.h:2 {{__counted_by}}
// nested-error@sys/nested_legacy.h:2 {{array subscript on single pointer 'p' must use a constant index of 0}}
// nested-note@sys/nested_legacy.h:2 {{__counted_by}}
// nested-error@sys/marked_then_system.h:2 {{'#pragma clang system_header' is not allowed under -fsafe-c}}
#include <umbrella.h>
#include "legacy_umbrella.h"
#include <marked_then_system.h>
int use(int *p) { return third_nested(p) + third_nested_legacy(p); }

//--- marked.c
// header-error@sys/marked.h:2 {{array subscript on single pointer 'p' must use a constant index of 0}}
// header-note@sys/marked.h:2 {{__counted_by}}
#include <marked.h>
#include <unmarked.h>
int use(int *p) { return third_marked(p) + third_unmarked(p); } // header-error {{nothing says how much memory 'third_unmarked' accesses}}

//--- self.c
#pragma clang safe_c legacy // self-error {{the file being compiled is always checked}}
#pragma clang safe_c header // self-error {{the file being compiled is always checked as Safe C}}
#pragma clang safe_c other  // self-error {{expected 'legacy', 'types' or 'header' after '#pragma clang safe_c'}}
