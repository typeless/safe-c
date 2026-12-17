// A contract (an _Invariant, a _Pre, a _Post, a loop invariant) is checked and
// assumed one conjunct at a time, an integer comparison as itself: the prover
// reads no comparison through a 0-or-1 value. Each check implies its
// conjunct, so the checks together imply the contract.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=unproven --implicit-check-not=error:

struct pair {
  unsigned a;
  unsigned b;
} _Invariant(a <= b);

void zero_local(void) {
  struct pair t = {0, 1};
  t.a = 0;
  (void)t;
}

void raise_local(unsigned b) {
  struct pair t = {0, b};
  if (t.a < t.b)
    t.a++;
  (void)t;
}

void raise_past(struct pair *t) {
  // COMPARE: safe-c-core-contract-conjuncts.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  t->a++;
}

struct range {
  int lo;
  int hi;
} _Invariant(0 <= lo && lo <= hi);

void init_local(void) {
  struct range r = {0, 5};
  (void)r;
}

void narrow_past(struct range *r) {
  // COMPARE: safe-c-core-contract-conjuncts.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  r->lo++;
}

int bump(int x) _Pre(x >= 0 && x <= 1000) _Post(return >= 1 && return <= 1001) {
  return x + 1;
}

int call_bump(int y) {
  if (y < 0 || y > 1000)
    return 0;
  return bump(y);
}

int call_bump_past(int y) {
  if (y < 0)
    return 0;
  // COMPARE: safe-c-core-contract-conjuncts.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  return bump(y);
}

int bump_past(int x) _Pre(x >= 0) _Post(return >= 1 && return <= 1001) {
  // COMPARE: safe-c-core-contract-conjuncts.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  return x + 1;
}

int sum_to(int n) {
  int s = 0;
  for (int i = 0; i < n; i++) {
    _Invariant(0 <= i && i < n);
    s = i;
  }
  return s;
}
