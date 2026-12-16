// Step 3's comparison (safe-c-notes/core-language.md): the old prover's
// verdicts joined with the core prover's, a bounds check by its expression and
// a contract by its kind and expression, one line per key whose sides differ.
// The core prover gives each register one value from its defining instruction,
// so a key both sides prove prints nothing, a key whose index passes through a
// load is lost, and a key neither side proves prints nothing.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s

// CHECK: compare lost subscript {{.*}}safe-c-core-compare.c:[[@LINE+6]]:10 'a[i]'
// CHECK-NOT: compare kinds
int proven_subscript(int i) {
  int a[4] = {0, 0, 0, 0};
  if (i < 0 || i >= 4)
    return 0;
  return a[i];
}

int callee(int n) _Pre(n >= 1);

// CHECK: compare lost pre {{.*}}safe-c-core-compare.c:[[@LINE+4]]:10 'callee(k)'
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
// CHECK: compare lost inv-init {{.*}}safe-c-core-compare.c:[[@LINE+2]]:22 '{q, n, 0}'
int counted_declaration(const char *__counted_by(n) q, unsigned long n) {
  struct counted c = {q, n, 0};
  return use(&c);
}

// CHECK-NOT: one-sided
// CHECK: compare lost inv-init {{.*}}safe-c-core-compare.c:[[@LINE+2]]:31 '{q, n, 0}'
int counted_argument(const char *__counted_by(n) q, unsigned long n) {
  return take((struct counted){q, n, 0});
}

// CHECK-NOT: one-sided
// CHECK: compare lost inv-init {{.*}}safe-c-core-compare.c:[[@LINE+2]]:26 '{q, n, 0}'
struct counted counted_return(const char *__counted_by(n) q, unsigned long n) {
  return (struct counted){q, n, 0};
}

// CHECK-NOT: one-sided
// CHECK: compare lost inv-init {{.*}}safe-c-core-compare.c:[[@LINE+3]]:23 '{q, n, 0}'
int counted_assignment(const char *__counted_by(n) q, unsigned long n) {
  struct counted c = {0, 0, 0};
  c = (struct counted){q, n, 0};
  return use(&c);
}

// CHECK-NOT: one-sided
// CHECK: compare lost inv-init {{.*}}safe-c-core-compare.c:[[@LINE+2]]:31 '{q, n, 0}'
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
// CHECK: compare lost inv-init {{.*}}safe-c-core-compare.c:[[@LINE+3]]:23 '{0}'
// CHECK-NOT: compare {{.*}} '&o'
int optional_zero(void) {
  struct optional o = {0};
  return use_optional(&o);
}

// CHECK: compare one-sided-new deref {{.*}}safe-c-core-compare.c:[[@LINE+5]]:17 '*(i = 9, vl)'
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

// CHECK-NOT: one-sided
// CHECK-NOT: compare
int unproven_subscript(int i) {
  int a[4] = {0, 0, 0, 0};
  return a[i]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
