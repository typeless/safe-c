// What 'p->f[lo ... hi]' may be: the array field of a struct a parameter
// points to, which that struct's _Invariant bounds, against a sum.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s
// expected-note@* 0+ {{function body with errors was not checked}}

struct heap {
  int len;
  int a[10];
  int free[10];
  int *p;
} _Invariant(0 <= len && len <= 9 && 0 <= a[] && a[] <= 9);

void ok(struct heap *s, int n) _Pre(s->a[1 ... s->len] < n && s->a[0 ... 2 * n + 1] >= 1 - n);
void ok_equal(struct heap *s, int n) _Pre(s->a[1 ... s->len] == n && s->a[0 ... 1] != n);
void not_bounded(struct heap *s, int n) _Pre(s->free[1 ... 3] < n); // expected-error {{'s->free[1 ... 3]'}}
void array_param(int a[3], int n) _Pre(a[0 ... 2] < n); // expected-error {{'a[0 ... 2]'}}
void pointer_field(struct heap *s, int n) _Pre(s->p[0 ... 2] < n); // expected-error {{'s->p[0 ... 2]'}} \
    // expected-error {{must use a constant index of 0}} expected-note {{declare its length}}
void nullable(struct heap *_Nullable s, int n) _Pre(s->a[0 ... 2] < n); // expected-error {{its pointer may be null}}
void two(struct heap *s) _Pre(s->a[0 ... 2] < s->a[3 ... 4]); // expected-error {{'s->a[3 ... 4]' is one side of a comparison by itself}}
void in_sum(struct heap *s, int n) _Pre(s->a[0 ... 2] + 1 < n); // expected-error {{'s->a[0 ... 2]' is one side of a comparison by itself}}
void nested(struct heap *s, int n) _Pre(s->a[0 ... s->a[1 ... 2]] < n); // expected-error {{'s->a[1 ... 2]' is one side of a comparison by itself}}
void end_reads(struct heap *s, int n) _Pre(s->a[0 ... s->a[1]] < n); // expected-error {{'s->a[1]' cannot be in a '_Pre'}}
void alone(struct heap *s) _Pre(s->a[0 ... 2]); // expected-error {{'s->a[0 ... 2]' is one side of a comparison by itself}}
void writes_twice(struct heap *s) _Writes(s->a[0 ... 2], s->a[4 ... 5]); // expected-error {{'s->a[4 ... 5]' is the second range of that array}}
void writes_apart(struct heap *s, struct heap *q) _Writes(s->a[0 ... 2], q->a[4 ... 5]);
void zero(struct heap *s) _WritesZero(s->a[0 ... 2]); // expected-error {{_WritesZero takes pointer parameters}}

struct own {
  int a[4];
} _Invariant(a[0 ... 3] < 4); // expected-error {{write 'f[]', which bounds every element}}

int outside(struct heap *s) { return s->a[0 ... 2]; } // expected-error {{expected ']'}} expected-note {{to match this '['}}

void says_nothing(struct heap *s) _Pre(s->a[1 ... s->len] <= 9); // expected-warning {{'s->a[1 ... s->len] <= 9' says nothing more than the '_Invariant'}}
void says_little(struct heap *s) _Pre(s->a[1 ... s->len] <= 8);
