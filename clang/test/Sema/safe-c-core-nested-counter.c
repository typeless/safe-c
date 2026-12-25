// An inner loop that moves the outer loop's counter up to an end computed from
// it: each time the outer loop enters it, its head counts anew how often a
// bound was dropped and stated again, so the counter keeps its upper bound,
// '++n' does not wrap, and '0 <= n' holds on the next pass. A lower bound of
// 0 or more that a head drops, and that its other facts state below 0, becomes
// 0.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not=error:

int in(void);

int constant_step(void) {
  int n = 0;
  while (n < 300) {
    _Invariant(0 <= n);
    int e = n + 5;
    while (n < e) {
      _Invariant(0 <= n);
      ++n;
    }
  }
  return n;
}

int one_of_two_steps(void) {
  int n = 0;
  while (n < 300) {
    _Invariant(0 <= n);
    int c = 5;
    if (in())
      c = 3;
    for (c += n; n < c; ++n) {
      _Invariant(0 <= n);
    }
  }
  return n;
}

int room_first(int *__counted_by(320) v) {
  int n = 0, tot = (in() & 31) + 257 + (in() & 31) + 1;
  while (n < tot) {
    _Invariant(0 <= n);
    int c = in();
    if (c < 0 || c >= 19)
      return 1;
    if (c < 16) {
      v[n++] = c;
      continue;
    }
    c = c == 16 ? 3 : 5;
    if (tot - n < c)
      return 1;
    for (c += n; n < c; ++n) {
      _Invariant(0 <= n);
      v[n] = 0;
    }
  }
  return n;
}

int three_deep(int *__counted_by(320) v) {
  int n = 0;
  while (n < 300) {
    _Invariant(0 <= n);
    int e = n + 8;
    while (n < e) {
      _Invariant(0 <= n);
      int f = n + 2;
      while (n < f) {
        _Invariant(0 <= n);
        v[n++] = 0;
      }
    }
  }
  return n;
}

int set_from_the_inner_counter(void) {
  int n = 0, m = 0;
  while (n < 50) {
    _Invariant(0 <= n);
    ++n;
    while (m < n) {
      _Invariant(0 <= m);
      int e = m + 6;
      while (m < e) {
        _Invariant(0 <= m);
        n = m;
        ++m;
      }
    }
  }
  return n + m;
}

int moves_below(void) {
  int n = 0;
  while (n < 300) {
    _Invariant(0 <= n);
    int e = n - 5;
    while (n > e) {
      // CHECK: safe-c-core-nested-counter.c:[[@LINE+1]]:20: error: {{.*}}'0 <= n'
      _Invariant(0 <= n);
      --n;
    }
  }
  return n;
}

int past_the_end(int *__counted_by(303) v) {
  int n = 0;
  while (n < 300) {
    _Invariant(0 <= n);
    int e = n + 5;
    while (n < e) {
      _Invariant(0 <= n);
      // CHECK: safe-c-core-nested-counter.c:[[@LINE+1]]:7: error: {{.*}}'v[n]'
      v[n] = 0;
      ++n;
    }
  }
  return n;
}
