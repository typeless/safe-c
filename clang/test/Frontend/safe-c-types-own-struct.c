// A types file restates a struct of the program, as one of a library: the
// definition keeps its layout and takes every annotation the types file gives,
// on its fields, on a struct or union written inside it, and on itself.
// Checked code keeps the counts and the invariant. It comes before the first
// use, and a field annotated in its definition is annotated only there.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -I %t/types -I %t/own -fsyntax-only -Xclang -verify %t/use.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -std=c23 -I %t/types -I %t/own -fsyntax-only -Xclang -verify %t/use.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -I %t/types -isystem %t/own -fsyntax-only -Xclang -verify %t/use.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -I %t/types -I %t/own -fsyntax-only -Xclang -verify %t/misuse.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -I %t/types -isystem %t/own -fsyntax-only -Xclang -verify %t/misuse.c
// RUN: %clang -fsafe-c -I %t/types -I %t/own -fsyntax-only -Xclang -verify %t/late.c
// RUN: %clang -fsafe-c -I %t/types -I %t/own -fsyntax-only -Xclang -verify %t/marked.c
// RUN: %clang -fsafe-c -I %t/types -I %t/own -fsyntax-only -Xclang -verify %t/differs.c
// RUN: %clang -fsafe-c -I %t/types -I %t/own -fsyntax-only -Xclang -verify %t/held.c
// RUN: %clang -fsafe-c -isystem %t/system -fsyntax-only -Xclang -verify %t/system.c
// RUN: %clang -fsafe-c -I %t/types -fsyntax-only -Xclang -verify %t/inside.c
// RUN: %clang -fsafe-c -I %t/own -fsyntax-only -Xclang -verify %t/not_types.c

//--- own/buf.h
#pragma once
struct buf {
  int len;
  int cap;
  int *p;
};
struct pair {
  struct buf a, b;
};
typedef struct {
  int n;
  int *q;
} vec;
struct lock {
  int state;
};
struct counter {
  struct lock m;
  int hits;
};
struct shape {
  int kind;
  union {
    double radius;
    double side;
  } u;
  union {
    int corners;
    int edges;
  };
};
struct parts {
  int kind;
  struct lock m;
  union {
    struct {
      int a;
    } s;
    struct {
      double d;
    } t;
  } u;
  struct {
    int g;
  } locked;
};

//--- types/buf.h
#pragma once
#include_next <buf.h>
#pragma clang safe_c types
struct buf {
  int len;
  int cap;
  int *__counted_by(cap) _Owned _Nullable p;
} _Invariant(0 <= len && len <= cap);
typedef struct {
  int n;
  int *__counted_by(n) _Owned _Nullable q;
} vec;
struct _Capability("mutex") lock {
  int state;
};
struct counter {
  struct lock m;
  int hits _Guarded_by(m);
};
struct shape {
  int kind;
  union _Tagged_by(kind) {
    double radius _When(0);
    double side _When(1);
  } u;
  union _Tagged_by(kind) {
    int corners _When(0);
    int edges _When(1);
  };
};
struct parts {
  int kind;
  struct lock m;
  union _Tagged_by(kind) {
    struct {
      int a;
    } s _When(0);
    struct {
      double d;
    } t _When(1);
  } u;
  struct {
    int g;
  } locked _Guarded_by(m);
};

//--- use.c
// expected-no-diagnostics
#include <buf.h>
int get(struct buf *b, int i) {
  return b->p && i >= 0 && i < b->len ? b->p[i] : 0;
}
int get_inner(struct pair *p, int i) {
  return p->a.p && i >= 0 && i < p->a.len ? p->a.p[i] : 0;
}
int get_unnamed(vec *v, int i) {
  return v->q && i >= 0 && i < v->n ? v->q[i] : 0;
}
void shrink(struct buf *b) {
  if (b->len > 0)
    b->len--;
}
double radius(struct shape *s) { return s->kind == 0 ? s->u.radius : 0; }
int corners(struct shape *s) { return s->kind == 0 ? s->corners : 0; }
_Static_assert(sizeof(struct buf) == 2 * sizeof(int) + sizeof(int *), "");

//--- misuse.c
// expected-note@* 0+{{}}
#include <buf.h>
int past(vec *v) {
  return v->q ? v->q[v->n] : 0; // expected-error {{cannot prove}}
}
void grow(struct buf *b) {
  b->len = b->cap + 1; // expected-error {{as the invariant of 'struct buf' requires}}
}
void recount(struct buf *b) {
  b->cap = 100; // expected-error {{requires corresponding assignment}} \
                // expected-error {{as the invariant of 'struct buf' requires}}
}
int unlocked(struct counter *c) {
  return c->hits; // expected-error {{requires holding mutex}}
}
double untested(struct shape *s) {
  return s->u.radius; // expected-error {{needs the tag 'kind'}}
}
int untested_struct(struct parts *p) {
  return p->u.s.a; // expected-error {{needs the tag 'kind'}}
}
int unlocked_struct(struct parts *p) {
  return p->locked.g; // expected-error {{requires holding mutex}}
}
int untested_unnamed(struct shape *s) {
  return s->corners; // expected-error {{needs the tag 'kind'}}
}

//--- types/late.h
#pragma clang safe_c types
struct seen { int n; int *__counted_by(n) _Owned _Nullable p; }; // expected-error {{a types file restates 'seen' after the program uses it}}
struct held { int n; int *__counted_by(n) _Owned _Nullable p; }; // expected-error {{a types file restates 'held' after the program uses it}}
struct idle { int n; int *__counted_by(n) _Owned _Nullable p; };
struct zeroed { int n; } _Invariant(n >= 1); // expected-error {{a types file restates 'zeroed' after the program uses it}}

//--- late.c
// expected-note@* 0+{{above stopped}}
struct seen { int n; int *_Static p; };
struct held { int n; int *_Static p; };
struct holder { struct held h; };
struct idle { int n; int *p; };
int early(struct seen *s) { return s->n; } // expected-note {{'seen' is used here}}
void copied(struct holder *a, struct holder *b) { *a = *b; } // expected-note {{'held' is used here}}
struct zeroed { int n; };
struct zeroed none; // expected-note {{'zeroed' is used here}}
extern struct idle elsewhere;
int pointer_only(struct idle *s);
#include "types/late.h"

//--- types/marked.h
#pragma clang safe_c types
struct marked {
  int n;
  int *p; // expected-error {{'p' is annotated where the program defines it}}
  int *__counted_by(n) _Owned _Nullable q;
  const char *_Static  name;
  const char *_Owned text; // expected-error {{'text' is annotated where}}
  int *_Owned_by(q) _Nullable in; // expected-error {{'in' is annotated where}}
  void (*done)(int *p); // expected-error {{'done' is annotated where}}
  int *after; // expected-error {{'after' is annotated where}}
  int *same __counted_by(n), *plain;
};
struct once { int n; int *__counted_by(n) p; };
struct once { int n; int *p; }; // expected-error {{'p' is annotated where}}

//--- marked.c
// expected-note@* 0+{{above stopped}}
void drop(int *_Owned _Nullable p);
struct marked {
  int n;
  int *__counted_by(n) _Owned _Nullable p; // expected-note {{'p' is defined here}}
  int *q;
  const char *_Static name;
  const char *_Static text; // expected-note {{'text' is defined here}}
  int *_Owned_by(drop) _Nullable in; // expected-note {{'in' is defined here}}
  void (*done)(int *_Owned p); // expected-note {{'done' is defined here}}
  int *after __counted_by(n); // expected-note {{'after' is defined here}}
  int *same /* as there */ __counted_by(n), *plain;
};
struct once { int n; int *p; }; // expected-note {{'p' is defined here}}
#include "types/marked.h"

//--- types/differs.h
#pragma clang safe_c types
struct differs { int n; long k; }; // expected-error {{type 'struct differs' has incompatible definitions}}
struct alike { struct { int k; } *_Nullable in; int *_Owned _Nullable p; }; // expected-error {{a types file restates 'alike' with other fields, types or layout}}

struct constant { int *p; }; // expected-error {{type 'struct constant' has incompatible definitions}}

struct changed { const int *p; }; // expected-error {{type 'struct changed' has incompatible definitions}}

//--- differs.c
// expected-note@* 0+{{}}
struct constant { const int *_Static p; };
struct changed { int *_Static p; };
struct differs { int n; int k; };
struct alike { struct { int k; } *in; int *_Static p; };
#include "types/differs.h"

//--- types/held.h
#pragma clang safe_c types
struct owner { int *_Owned _Nullable p; };

//--- held.c
// expected-note@* 0+{{above stopped}}
struct owner { int *p; };
union overlaid { struct owner o; long bits; }; // expected-error {{'o' is an '_Owned' member of a union}}
struct outer {
  union {
    struct owner o; // expected-error {{'o' is an '_Owned' member of a union}}
    long bits;
  } u;
};
#include "types/held.h"

//--- system/found.h
#pragma clang safe_c types
struct found { int n; int *__counted_by(n) _Owned _Nullable p; };

union either { int *_Owned _Nullable o; long bits; };
struct alike { struct { int k; } *_Nullable in; int *_Owned _Nullable p; }; // expected-error {{a types file restates 'alike' with other fields, types or layout}}

//--- types/inside.h
#pragma clang safe_c types
struct inside { int n; int *__counted_by(n) _Owned _Nullable p; }; // expected-error {{a types file restates 'inside' after the program uses it}}

//--- inside.c
// expected-note@* 0+{{above stopped}}
int inside(void) {
  struct inside { int n; int *p; } a = {1}; // expected-note {{'inside' is used here}}
#include "types/inside.h"
  return a.n;
}

//--- system.c
// expected-note@* 0+{{above stopped}}
struct found { int n; int *p; };
union either { int *o; long bits; }; // expected-error {{'o' is an '_Owned' member of a union}}
struct alike { struct { int k; } *in; int *_Static p; };
#include <found.h>
void recount(struct found *f) {
  f->n = 100; // expected-error {{requires corresponding assignment}}
}

//--- not_types.c
// expected-note@* 0+{{above stopped}}
struct twice { int n; int *p; }; // expected-note {{previous definition is here}}
struct twice { int n; int *_Owned _Nullable p; }; // expected-error {{redefinition of 'twice'}}
