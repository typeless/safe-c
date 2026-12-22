// An index that starts as a constant and takes the loop's index on some of the
// turns stays below the count: each path into the join bounds both.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare -mllvm -safe-c-ownership=false %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

int step(void);

int greatest(int *__counted_by(n) v, int n) {
  int best = 0;
  if (n <= 0)
    return 0;
  for (int i = 1; i < n; i++)
    if (v[i] > v[best])
      best = i;
  return v[best];
}

int greatest_from_zero(int *__counted_by(n) v, int n) {
  int best = 0;
  if (n <= 0)
    return 0;
  for (int i = 0; i < n; i++)
    if (v[i] > v[best])
      best = i;
  return v[best];
}

int spread(const int *__counted_by(n) a, int n) {
  int lo = 0, hi = 0;
  if (n < 1)
    return 0;
  for (int i = 1; i < n; i++) {
    if (a[i] < a[lo])
      lo = i;
    if (a[i] > a[hi])
      hi = i;
  }
  return a[hi] - a[lo];
}

void compact(int *__counted_by(n) a, int n) {
  int w = 0;
  for (int i = 0; i < n; i++)
    if (a[i]) {
      a[w] = a[i];
      w++;
    }
  while (w < n)
    a[w++] = 0;
}

int sorted(const int *__counted_by(n) a, int n) {
  int prev = -1;
  for (int i = 0; i < n; i++)
    if (a[i]) {
      if (prev >= 0 && a[prev] > a[i])
        return 0;
      prev = i;
    }
  return 1;
}

int empty(int *__counted_by(n) v, int n) {
  int best = 0;
  for (int i = 0; i < n; i++)
    if (step())
      best = i;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'best < n'
  return v[best];
}

int one_past(int *__counted_by(n) v, int n) {
  int best = 0;
  if (n <= 0)
    return 0;
  for (int i = 0; i <= n; i++)
    if (step())
      best = i;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= best && best < n'
  return v[best];
}

int starts_past(int *__counted_by(n) v, int n) {
  int best = 1;
  if (n <= 0)
    return 0;
  for (int i = 0; i < n; i++)
    if (step())
      best = i;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= best && best < n'
  return v[best];
}
