// x + y and x - y over two variables are one term per definition, a pointer's
// offset keeps every addend, and a linear proof expands them: 'from + n <= len'
// follows from 'n <= len - from' and 'from <= len'.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=unproven --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;

void take(const char *__counted_by(n) q, size_t n);
void take4(const int *__counted_by(n) q, size_t n);

struct text {
  char *_Owned _Nullable __counted_by(cap) p;
  size_t len;
  size_t cap;
} _Invariant(len <= cap);

int add_tail(struct text *t, size_t n) {
  if (!t->p)
    return 0;
  size_t at = t->len;
  if (n > t->cap - at)
    return 0;
  t->len = at + n;
  return 1;
}

int add_last(int *__counted_by(len) a, size_t len, size_t from, size_t n) {
  if (from > len)
    return 0;
  if (n > len - from || n == 0)
    return 0;
  return a[from + n - 1];
}

void part(const char *__counted_by(len) p, size_t len, size_t from, size_t n) {
  if (from > len)
    from = len;
  if (n > len - from)
    n = len - from;
  take(p + from, n);
}

void part_commuted(const char *__counted_by(len) p, size_t len, size_t from,
                   size_t n) {
  if (n > len)
    return;
  if (from > len - n)
    return;
  take(p + from, n);
}

void part_scaled(const int *__counted_by(len) p, size_t len, size_t from,
                 size_t n) {
  if (from > len)
    return;
  if (n > len - from)
    return;
  // COMPARE: compare lost bounds-check {{.*}}safe-c-core-linear.c:[[@LINE+1]]:3 'take4(p + from, n)'
  take4(p + from, n);
}

int same_difference(int *__counted_by(k) a, size_t k, size_t x, size_t y,
                    size_t n) {
  if (y > x)
    return 0;
  if (x - y != k)
    return 0;
  if (n >= x - y)
    return 0;
  return a[n];
}

int same_sum(int *__counted_by(k) a, size_t k, size_t x, size_t y, size_t n) {
  if (x > 1000 || y > 1000)
    return 0;
  if (x + y != k)
    return 0;
  if (n >= x + y)
    return 0;
  return a[n];
}

char end_joined(char *__counted_by(len) a, size_t len, size_t from, size_t n,
                int c) {
  size_t end;
  if (len == 0)
    return 0;
  if (c) {
    if (from > len)
      return 0;
    if (n > len - from || n == 0)
      return 0;
    end = from + n;
  } else {
    end = len;
  }
  return a[end - 1];
}

void end_taken(const char *__counted_by(len) p, size_t len, size_t from,
               size_t n, int c) {
  size_t end;
  if (c) {
    if (from > len)
      return;
    if (n > len - from)
      return;
    end = from + n;
  } else {
    end = len;
  }
  take(p, end);
}

void tail_after(const char *__counted_by(cap) p, size_t cap, size_t old,
                size_t at, size_t n) {
  if (old > cap)
    return;
  if (at > old || n > old - at)
    return;
  size_t tail = old - at - n;
  take(p + at + n, tail);
}

void tail_grown(const char *__counted_by(cap) p, size_t cap, size_t len,
                size_t old, size_t at, size_t n, size_t grown) {
  if (len > cap)
    return;
  if (at > old || n > old - at)
    return;
  size_t tail = old - at - n;
  if (len < old || len - old != grown)
    return;
  take(p + (at + grown), tail);
}

void doubled(const char *__counted_by(len) p, size_t len, size_t y, size_t n) {
  if (y > 1)
    return;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  if (y > len)
    return;
  if (n > len - y)
    return;
  take(p + y, n);
}

int nested_difference(int *__counted_by(k) a, size_t k, size_t x, size_t y,
                      size_t z, size_t n) {
  if (y > x || z > x - y)
    return 0;
  if (x - y - z != k)
    return 0;
  if (n >= x - y - z)
    return 0;
  return a[n];
}

char sum_bounded(char *__counted_by(len) a, size_t len, size_t x, size_t y,
                 size_t i) {
  if (x > 100 || y > 100)
    return 0;
  if (len < x + y)
    return 0;
  if (i >= x)
    return 0;
  return a[i + y];
}

void no_lower(const char *__counted_by(len) p, size_t len, size_t from,
              size_t n) {
  if (n > len - from)
    return;
  // COMPARE: safe-c-core-linear.c:[[@LINE+1]]:3: error: Safe C cannot prove
  take(p + from, n);
}

void moved_after(const char *__counted_by(len) p, size_t len, size_t from,
                 size_t n) {
  if (from > len)
    return;
  if (n > len - from)
    return;
  from = from + 1;
  // COMPARE: safe-c-core-linear.c:[[@LINE+1]]:3: error: Safe C cannot prove
  take(p + from, n);
}

void moved_in_loop(const char *__counted_by(len) p, size_t len, size_t from,
                   size_t n) {
  for (;;) {
    if (from > len)
      return;
    if (n > len - from)
      return;
    take(p + from, n);
    from++;
    // COMPARE: safe-c-core-linear.c:[[@LINE+1]]:5: error: Safe C cannot prove
    take(p + from, n);
  }
}

void other_length(const char *__counted_by(len) p, size_t len, size_t other,
                  size_t from, size_t n) {
  if (from > other)
    return;
  if (n > other - from)
    return;
  // COMPARE: safe-c-core-linear.c:[[@LINE+1]]:3: error: Safe C cannot prove
  take(p + from, n);
}

char wrapped_sum(const char *__counted_by(len) p, size_t len, unsigned at,
                 unsigned n) {
  unsigned s = at + n;
  if (s >= len)
    return 0;
  // COMPARE: safe-c-core-linear.c:[[@LINE+1]]:10: error: Safe C cannot prove
  return *(p + at + n);
}

void doubled_unguarded(const char *__counted_by(len) p, size_t len, size_t y,
                       size_t n) {
  if (y > 1)
    return;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  y = y + y;
  if (y > len)
    return;
  // COMPARE: safe-c-core-linear.c:[[@LINE+1]]:3: error: Safe C cannot prove
  take(p + y, n);
}
