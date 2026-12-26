// Each check the core prover does not prove is reported as the static bounds
// analysis reports it, with the check to write.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

typedef __SIZE_TYPE__ size_t;

struct ring {
  unsigned pos;
  unsigned len;
  int buf[64];
} _Invariant(pos < 64 && len <= 64); // expected-note {{the invariant is written here}}
struct flex {
  unsigned n;
  int d[] __counted_by(n);
};
struct jpeg {
  int order[2];
} _Invariant(order[] >= 0 && order[] < 4); // expected-note {{the invariant is written here}}

int needs(int n, int m) _Pre(n >= 1) _Pre(m + 1 <= n); // expected-note 2 {{the '_Pre' is here}}
void takes(int *__counted_by(n) p, int n);
int ended(const char *__counted_by(n) p, int n) _Pre(_Terminated(p));

int both_ends(int i) {
  int a[10] = {0};
  return a[i]; // expected-error {{Safe C cannot prove '0 <= i && i < 10' for 'a[i]' ('a' holds 10 elements)}} expected-note {{if (i < 0 || i >= 10) return -1;}}
}
int upper(int i) {
  int a[10] = {0};
  if (i < 0)
    return 0;
  return a[i]; // expected-error {{Safe C cannot prove 'i < 10' for 'a[i]'}} expected-note {{if (i >= 10) return -1;}}
}
int lower(int i) {
  int a[10] = {0};
  return a[i % 10]; // expected-error {{Safe C cannot prove 'i % 10 >= 0' for 'a[i % 10]'}} expected-note {{int checked = i % 10; if (checked < 0) return -1;}}
}
int unsigned_index(const int *__counted_by(n) p, size_t n, size_t i) {
  return p[i]; // expected-error {{Safe C cannot prove 'i < n' for 'p[i]' ('p' holds 'n' elements)}} expected-note {{if (i >= n) return -1;}}
}
int flexible(struct flex *p) {
  return p->d[0]; // expected-error {{Safe C cannot prove '0 < p->n' for 'p->d[0]' ('p->d' holds 'p->n' elements)}} expected-note {{if (0 >= p->n) return -1;}}
}
int one(int n) {
  int x = 0;
  return (&x)[n]; // expected-error {{('(&x)' holds 1 element)}} expected-note {{if (n < 0 || n >= 1) return -1;}}
}
int carried(char *__bidi_indexable p) {
  return p[0]; // expected-error {{it does not know that 'p' holds that much here}} expected-note {{declare 'p' with '__counted_by(n)' so that each caller states how much it holds, or compare with '__ptr_upper_bound(p) - p' first}}
}
int called(int *__counted_by(n) p, int n) {
  takes(p, n + 1); // expected-error {{Safe C cannot prove the buffer passed to 'takes' holds as much as the size or count passed with it}} expected-note {{compare the size or count}}
  return 0;
}

int precondition(int a, int b) {
  if (a < 1)
    return 0;
  return needs(a, b); // expected-error {{Safe C cannot prove 'b + 1 <= a', which 'needs' requires of every caller}} expected-note {{check it before the call, for example: if (a < 1 || b > a - 1) return -1;}}
}
int precondition_first(int a) {
  return needs(a, 0); // expected-error {{Safe C cannot prove 'a >= 1', which 'needs' requires of every caller}} expected-note {{if (a < 1) return -1;}}
}
int through_pointer(int (*f)(int n) _Pre(n >= 1), int a) { // expected-note {{the '_Pre' is here}}
  return f(a); // expected-error {{Safe C cannot prove 'a >= 1', which 'f' requires of every caller}} expected-note {{if (a < 1) return -1;}}
}
int not_ended(const char *__counted_by(4) p) {
  return ended(p, 4); // expected-error {{Safe C cannot prove '_Terminated(p)', which 'ended' requires of every caller}}
}
int postcondition(int v, int n) _Post(return < n) { // expected-note {{the function promises it here}}
  if (v < n)
    return v;
  return n; // expected-error {{Safe C cannot prove 'n < n' at this return from 'postcondition'}} expected-note {{return here only after a check that rules out 'n >= n'}}
}
void field_write(struct ring *r, unsigned at) {
  r->pos = at; // expected-error {{Safe C cannot prove 'at < 64' after this write to 'r->pos', as the invariant of 'struct ring' requires}} expected-note {{if (at >= 64) return -1;}}
}
void element_init(int k) {
  struct jpeg j = {.order = {1, k}}; // expected-error {{Safe C cannot prove 'k >= 0' for this initializer of 'struct jpeg'}}
  (void)j;
}
int loop(int n) {
  int i = 0;
  while (i < n) {
    _Invariant(i <= 3); // expected-error {{Safe C cannot prove 'i <= 3' on each arrival at this _Invariant}}
    i++;
  }
  return i;
}

struct table {
  int a[100];
} _Invariant(a[] >= 0 && a[] < 4); // expected-note 2 {{the invariant is written here}}
void long_table(int k) {
  struct table zero = {0}, listed = {{1, 2}}, designated = {{[70] = 3}};
  struct table ranged = {{[0 ... 99] = 1}};
  (void)zero, (void)listed, (void)designated, (void)ranged;
  if (k < 0)
    return;
  struct table unknown = {{[70] = k}}; // expected-error {{Safe C cannot prove 'k < 4' for this initializer of 'struct table'}}
  struct table last = {{[0 ... 98] = 1, [99] = 4}}; // expected-error {{Safe C cannot prove '4 < 4' for this initializer of 'struct table'}}
  (void)unknown, (void)last;
}

int refused_post(int v) _Post(return == 0 || return == 1) { return v; } // expected-error {{cannot be in}}
int refused_pre(int i, int j) _Pre(i * j == 3); // expected-error {{cannot be in}}
int calls_refused(int i) { return refused_pre(i, i); }
int assigns_named(int n) _Post(return <= n) {
  n = n + 1; // expected-error {{'n' is named in the _Post of 'assigns_named'}}
  return n;
}
