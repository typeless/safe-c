// A join keeps a bound between two terms that each arm implies, though an arm
// states it only through a constant: where one arm gives the joined value
// 'p->cap * 2' and the other gives 8 where 'p->cap' is 0, 'p->cap' is at most
// the joined value after the join. An arm that gives less keeps no bound.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=error:

typedef unsigned int uint32_t;

struct pool {
  uint32_t cap, used;
} _Invariant(used <= cap);

uint32_t doubled_or_eight(struct pool *p, int *__counted_by(m) n, uint32_t m) {
  if (p->cap > 0x3fffffffu)
    return 0;
  uint32_t cap = p->cap ? p->cap * 2 : 8;
  if (m != cap)
    return 0;
  uint32_t s = 0;
  for (uint32_t i = 0; i < p->used; i++)
    s += n[i];
  return s;
}

uint32_t doubled_or_eight_if(struct pool *p, int *__counted_by(m) n,
                             uint32_t m) {
  if (p->cap > 0x3fffffffu)
    return 0;
  uint32_t cap;
  if (p->cap)
    cap = p->cap * 2;
  else
    cap = 8;
  if (m != cap)
    return 0;
  uint32_t s = 0;
  for (uint32_t i = 0; i < p->used; i++)
    s += n[i];
  return s;
}

uint32_t halved_or_eight(struct pool *p, int *__counted_by(m) n, uint32_t m) {
  uint32_t cap = p->cap ? p->cap / 2 : 8;
  if (m != cap)
    return 0;
  uint32_t s = 0;
  for (uint32_t i = 0; i < p->used; i++)
    s += n[i];
  return s;
}
// COMPARE: [[@LINE-3]]:10: error: Safe C cannot prove
