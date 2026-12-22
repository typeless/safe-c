// A contract's sums do not wrap (static-bounds.md, Contracts), a join keeps
// the order that a difference needs to be exact, and a pointer converted to
// '__indexable' is checked only against its lower bound.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare -mllvm -safe-c-ownership=false %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;
void copy(unsigned char *__counted_by(n) d,
          const unsigned char *__counted_by(n) s, size_t n);
unsigned long read8(const unsigned char *__counted_by(8) p);

void below_a_sum(unsigned char *__counted_by(n) d, size_t n, size_t len,
                 size_t i) _Pre(len + 7 <= n) {
  if (i < len)
    d[i + 7] = 0;
}

void wild_copy(unsigned char *__counted_by(n) d,
               const unsigned char *__counted_by(n) s, size_t n, size_t len)
    _Pre(len + 7 <= n) _Pre(8 <= n) {
  size_t i = 0;
  do {
    copy(d + i, s + i, 8);
    i += 8;
  } while (i < len);
}

size_t count(const unsigned char *__counted_by(room) a, size_t room) {
  size_t i = 0;
  if (room >= 8) {
    if (read8(a))
      return 0;
    i = 8;
  }
  while (room - i >= 8) {
    if (read8(a + i))
      return i;
    i += 8;
  }
  if (room - i >= 1 && a[i])
    i++;
  return i;
}

int fill(char *__indexable b, int n);
int past_the_end(char *__counted_by(n) d, int n, unsigned off) {
  return fill(d + off, 1);
}

void sum_that_wraps(unsigned char *__counted_by(8) b) {
  // CHECK: :[[#@LINE+1]]:3: error: Safe C cannot prove
  below_a_sum(b, 8, (size_t)-7, 1000);
}

size_t difference_that_wraps(const unsigned char *__counted_by(room) a,
                             size_t room, size_t i) {
  if (room - i >= 8)
    // CHECK: :[[#@LINE+1]]:12: error: Safe C cannot prove
    return read8(a + i);
  return 0;
}

int below_the_start(char *__counted_by(n) d, int n, int off) {
  // CHECK: :[[#@LINE+1]]:15: error: Safe C cannot prove 'd + off' does not move an '__indexable' pointer below its start
  return fill(d + off, 1);
}
