// Step 3's comparison (safe-c-notes/core-language.md): the old prover's
// verdicts joined with the core prover's, a bounds check by its expression and
// a contract by its kind and expression, one line per key whose sides differ.
// The core prover keeps a state per block: a load of a local whose address does
// not escape reads as the value last stored there, and branch conditions bound
// it. A key both sides prove prints nothing, and a key neither side proves
// prints nothing: a guard one too weak, a store through a pointer to the local,
// or a call given its address.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s

// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+6]]:10 'a[i]'
// CHECK-NOT: compare kinds
int proven_subscript(int i) {
  int a[4] = {0, 0, 0, 0};
  if (i < 0 || i >= 4)
    return 0;
  return a[i];
}

int callee(int n) _Pre(n >= 1);

// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+4]]:10 'callee(k)'
int proven_pre(int k) {
  if (k < 1)
    return 0;
  return callee(k);
}

struct counted {
  const char *__counted_by(len) s;
  unsigned long len;
  unsigned long off;
} _Invariant(off <= len);
int use(struct counted *p);
int take(struct counted c);

// CHECK-NOT: one-sided
// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+2]]:22 '{q, n, 0}'
int counted_declaration(const char *__counted_by(n) q, unsigned long n) {
  struct counted c = {q, n, 0};
  return use(&c);
}

// CHECK-NOT: one-sided
// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+2]]:31 '{q, n, 0}'
int counted_argument(const char *__counted_by(n) q, unsigned long n) {
  return take((struct counted){q, n, 0});
}

// CHECK-NOT: one-sided
// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+2]]:26 '{q, n, 0}'
struct counted counted_return(const char *__counted_by(n) q, unsigned long n) {
  return (struct counted){q, n, 0};
}

// CHECK-NOT: one-sided
// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+3]]:23 '{q, n, 0}'
int counted_assignment(const char *__counted_by(n) q, unsigned long n) {
  struct counted c = {0, 0, 0};
  c = (struct counted){q, n, 0};
  return use(&c);
}

// CHECK-NOT: one-sided
// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+2]]:31 '{q, n, 0}'
int counted_literal(const char *__counted_by(n) q, unsigned long n) {
  return use(&(struct counted){q, n, 0});
}

struct optional {
  char *_Nullable __counted_by_or_null(cap) p;
  unsigned cap;
  unsigned len;
} _Invariant(len <= cap);
int use_optional(struct optional *o);

// CHECK-NOT: one-sided
// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+3]]:23 '{0}'
// CHECK-NOT: compare {{.*}} '&o'
int optional_zero(void) {
  struct optional o = {0};
  return use_optional(&o);
}

// CHECK: compare one-sided-new-unproven deref {{.*}}safe-c-core-compare.c:[[@LINE+5]]:17 '*(i = 9, vl)'
// CHECK-NEXT: compare kinds {{.*}}safe-c-core-compare.c:[[@LINE+4]]:17 '*(i = 9, vl)' old=- new=deref
unsigned long kinds_one_sided(int n) {
  int i = 0;
  int vl[n][n];
  return sizeof(*(i = 9, vl)) + (unsigned long)i; // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}}
}

struct pair {
  int a[4];
  int b;
};
int use_pair(struct pair *p);
int use_int(int *p);

// CHECK-NOT: compare {{.*}} '&o'
int proven_to_single(void) {
  struct pair o = {{0, 0, 0, 0}, 0};
  return use_pair(&o);
}

// CHECK-NOT: compare {{.*}} '&s.a[1]'
int proven_member_element(void) {
  struct pair s = {{0, 0, 0, 0}, 0};
  return use_int(&s.a[1]);
}

// CHECK-NOT: compare {{.*}} 'a[3]'
int proven_constant_subscript(void) {
  int a[4] = {0, 0, 0, 0};
  return a[3];
}

// CHECK-NOT: compare {{.*}} 'a'
// CHECK-NOT: compare {{.*}} '++q'
int proven_constant_step(void) {
  int a[4] = {0, 0, 0, 0};
  int *__indexable q = a;
  ++q;
  return 0;
}

// CHECK-NOT: compare {{.*}} '*p'
int ended_by_deref(const int *__ended_by(e) p, const int *e) {
  return *p; // expected-error {{Safe C cannot prove '*p' is in bounds}} expected-note {{}}
}

int ended_by_callee(const int *__ended_by(e) p, const int *e);

// CHECK-NOT: compare {{.*}} 'ended_by_callee(a, a + 2)'
int ended_by_whole_array(void) {
  int a[2] = {1, 5};
  return ended_by_callee(a, a + 2);
}

// CHECK-NOT: compare {{.*}} 'ended_by_callee(a, a + 3)'
int ended_by_past_array(void) {
  int a[2] = {1, 5};
  return ended_by_callee(a, a + 3); // expected-error {{Safe C cannot prove the buffer passed to 'ended_by_callee'}} expected-note {{}}
}

// CHECK-NOT: compare {{.*}} 'ended_by_callee(a, a + ((__SIZE_TYPE__)1 << 62))'
int ended_by_wrapped_step(void) {
  int a[2] = {1, 5};
  return ended_by_callee(a, a + ((__SIZE_TYPE__)1 << 62)); // expected-error {{Safe C cannot prove the buffer passed to 'ended_by_callee'}} expected-note {{}}
}

// CHECK-NOT: compare {{.*}} 'ended_by_callee(a, a + -1)'
int ended_by_negative_step(void) {
  int a[2] = {1, 5};
  return ended_by_callee(a, a + -1); // expected-error {{Safe C cannot prove the buffer passed to 'ended_by_callee'}} expected-note {{}}
}

struct ended_by_holder { int a[4]; };

void fill_window(unsigned char *__counted_by(n) p, __SIZE_TYPE__ n);
struct window { unsigned char b[512]; };

// CHECK-NOT: compare {{.*}} 'fill_window(&w->b[n - rem], n + rem)'
void window_backlog(struct window *w, __SIZE_TYPE__ n, unsigned short msi) {
  if (n != 256 || msi > 256)
    return;
  unsigned short rem = n - msi;
  fill_window(&w->b[n - rem], n + rem);
}

// CHECK-NOT: compare {{.*}} 'fill_window(&w->b[n - rem], n + rem + 1)'
void window_past(struct window *w, __SIZE_TYPE__ n, unsigned short msi) {
  if (n != 256 || msi > 256)
    return;
  unsigned short rem = n - msi;
  fill_window(&w->b[n - rem], n + rem + 1); // expected-error {{Safe C cannot prove the buffer passed to 'fill_window'}} expected-note {{}}
}

// CHECK-NOT: compare {{.*}} 'fill_window(&w->b[n - rem], n + rem)'
void window_short(struct window *w, __SIZE_TYPE__ n, unsigned short msi) {
  if (n > 256 || msi > 256)
    return;
  unsigned short rem = n - msi;
  fill_window(&w->b[n - rem], n + rem); // expected-error {{Safe C cannot prove the buffer passed to 'fill_window'}} expected-note {{}}
}

// CHECK-NOT: compare {{.*}} 'fill_window(&w->b[n - rem + 1], n + rem)'
void window_shifted(struct window *w, __SIZE_TYPE__ n, unsigned short msi) {
  if (n != 256 || msi > 256)
    return;
  unsigned short rem = n - msi;
  fill_window(&w->b[n - rem + 1], n + rem); // expected-error {{Safe C cannot prove the buffer passed to 'fill_window'}} expected-note {{}}
}

struct window_header { unsigned short pad; unsigned char b[64]; };

// CHECK-NOT: compare {{.*}} 'fill_window(&h->b[c + b + a], c + b)'
void window_terms(struct window_header *h, unsigned char a, __SIZE_TYPE__ b,
                  unsigned c) {
  if (c > 300 || b > 400 || a > 100)
    return;
  fill_window(&h->b[c + b + a], c + b); // expected-error {{Safe C cannot prove the buffer passed to 'fill_window'}} expected-note {{}}
}

// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+4]]:3 'fill_window(&h->b[k], 64 - k)'
void window_rest(struct window_header *h, __SIZE_TYPE__ k) {
  if (k > 64)
    return;
  fill_window(&h->b[k], 64 - k);
}

// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+4]]:3 'fill_window(&h->b[k], 65 - k)'
void window_rest_long(struct window_header *h, __SIZE_TYPE__ k) {
  if (k > 64)
    return;
  fill_window(&h->b[k], 65 - k); // expected-error {{Safe C cannot prove the buffer passed to 'fill_window'}} expected-note {{}}
}

// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+4]]:3 'fill_window(&h->b[k], 64 - k)'
void window_rest_wrapped(struct window_header *h, __SIZE_TYPE__ k) {
  if (k > 65)
    return;
  fill_window(&h->b[k], 64 - k); // expected-error {{Safe C cannot prove the buffer passed to 'fill_window'}} expected-note {{}}
}

// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+6]]:3 'fill_window(&h->b[k], longer)'
void window_rest_two(struct window_header *h, __SIZE_TYPE__ k) {
  if (k > 64)
    return;
  __SIZE_TYPE__ rest = 64 - k;
  __SIZE_TYPE__ longer = 65 - k;
  fill_window(&h->b[k], longer); // expected-error {{Safe C cannot prove the buffer passed to 'fill_window'}} expected-note {{}}
  fill_window(&h->b[k], rest);
}

// CHECK: compare gained bounds-check {{.*}}safe-c-core-compare.c:[[@LINE+3]]:10 'ended_by_callee(v.a, v.a + 4)'
int ended_by_member_array(void) {
  struct ended_by_holder v = {{1, 2, 3, 4}};
  return ended_by_callee(v.a, v.a + 4); // expected-error {{Safe C cannot prove the buffer passed to 'ended_by_callee'}} expected-note {{}}
}

// CHECK-NOT: one-sided
// CHECK-NOT: compare
int unproven_subscript(int i) {
  int a[4] = {0, 0, 0, 0};
  return a[i]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int touch(int *p);

// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+5]]:10
int early_return(int i) {
  int a[10] = {0};
  if (i < 0 || i >= 10)
    return -1;
  return a[i];
}

// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+5]]:10
// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+6]]:10
int for_loop(void) {
  int a[10] = {0}, s = 0;
  for (int i = 0; i < 10; i++)
    s += a[i];
  for (__SIZE_TYPE__ i = 0; i < sizeof a / sizeof a[0]; ++i)
    s += a[i];
  return s;
}

// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+6]]:3
// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+7]]:12
int local_pointer(int i) {
  int a[4] = {0};
  int *p = &a[1];
  p[2] = 1;
  if (i >= -1 && i < 3)
    return p[i];
  return 0;
}

// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+7]]:5
void fill_to_guarded_count(int b) {
  long a[4] = {0};
  int j = -1;
  if (b > 2)
    return;
  while (j++ < b)
    a[j] = 1;
}

struct index_pair {
  int idx;
  int other;
};

// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+6]]:10
int struct_field_index(int i) {
  int a[4] = {0};
  struct index_pair s = {i, 0};
  if (s.idx < 0 || s.idx >= 4)
    return 0;
  return a[s.idx];
}

// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+5]]:10
int guard_one_too_weak(int i) {
  int a[4] = {0};
  if (i < 0 || i > 4)
    return 0;
  return a[i]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+7]]:10
int store_through_pointer_to_slot(int i) {
  int a[4] = {0};
  int *q = &i;
  if (i < 0 || i >= 4)
    return 0;
  *q = 9;
  return a[i]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+6]]:10
int call_takes_slot_address(int i) {
  int a[4] = {0};
  if (i < 0 || i >= 4)
    return 0;
  touch(&i);
  return a[i]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int sum_or_null(const int *_Nullable __counted_by(n) v, unsigned long n);

// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+2]]:9 'sum_or_null(0, 4)'
void null_counted_argument(void) {
  (void)sum_or_null(0, 4);
}

int comparison_folded_out_of_bounds(void) {
  int a[1] = {0};
  int i = 0 < 1;
  return a[i]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

struct inner { int v, a, b; };
struct outer { int gen, next; struct inner value; };

// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+4]]:10 '&a[i].value'
struct inner *_Nullable member_of_counted_element(
    struct outer *__counted_by(n) a, unsigned n, unsigned i) {
  if (i >= n) return 0;
  return &a[i].value;
}

// CHECK-NOT: compare {{.*}}safe-c-core-compare.c:[[@LINE+5]]:10 '&s->value'
struct inner *_Nullable member_through_local(
    struct outer *__counted_by(n) a, unsigned n, unsigned i) {
  if (i >= n) return 0;
  struct outer *s = &a[i];
  return &s->value;
}

// CHECK: compare lost to-single {{.*}}safe-c-core-compare.c:[[@LINE+4]]:10 '&a[i].value'
struct inner *_Nullable member_of_element_past_count(
    struct outer *__counted_by(n) a, unsigned n, unsigned i) {
  if (i > n) return 0;
  return &a[i].value; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
