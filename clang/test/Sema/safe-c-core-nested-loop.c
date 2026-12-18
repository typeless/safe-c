// An inner loop's head, entered again after the outer loop changed the state
// it is entered with, starts from its entry arms alone: the back arm left
// from the previous visit holds the outer index as it was then, and joined
// with the new entry it would drop the index's bound. A count the inner loop
// raises on each visit still settles: the widen keeps the old bound where the
// new one is tighter.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=unproven --implicit-check-not=error:

int use(int c);

int inner_after(int n, const int *__counted_by(n) v, int m) {
  for (int i = 1; i < n; i++) {
    use(v[i]);
    for (int k = 0; k < m; k++)
      use(k);
  }
  return 0;
}

int inner_before(int n, const int *__counted_by(n) v, int m) {
  for (int i = 1; i < n; i++) {
    for (int k = 0; k < m; k++) {
    }
    use(v[i]);
  }
  return 0;
}

int inner_returns(int n, const int *__counted_by(n) v, int m) {
  for (int i = 0; i < n; i++) {
    use(v[i]);
    for (int k = 0; k < m; k++)
      if (k == 3)
        return 1;
  }
  return 0;
}

int index_kept_from_before(int n, const int *__counted_by(n) v, int m) {
  int i = 1;
  for (; i < n; i++) {
    use(v[i]);
    for (int k = 0; k < m; k++) {
    }
  }
  return 0;
}

int inner_breaks(int n, const int *__counted_by(n) v, int m) {
  for (int i = 1; i < n; i++) {
    for (int k = 0; k < m; k++)
      if (use(k))
        break;
    use(v[i]);
  }
  return 0;
}

int three_deep(int n, const int *__counted_by(n) v, int m) {
  for (int i = 1; i < n; i++)
    for (int j = 0; j < m; j++)
      for (int k = 0; k < m; k++)
        use(v[i]);
  return 0;
}

int counter_in_goto_loop(int n, const int *__counted_by(n) v, int x) {
  int s = 0, steps = 0;
again:
  do {
    if (++steps > 40)
      return s;
  } while (!x);
  if (n > 0)
    s += v[0];
  if (s < 100)
    goto again;
  return s;
}

int inner_steps_the_index(int n, const int *__counted_by(n) v, int m) {
  for (int i = 1; i < n; i++) {
    for (int k = 0; k < m; k++)
      i++;
    use(v[i]);
  }
  return 0;
}
// CHECK: safe-c-core-nested-loop.c:[[@LINE-4]]:9: error: {{.*}}'v[i]'
