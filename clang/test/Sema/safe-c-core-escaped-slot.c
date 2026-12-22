// What a local whose address escapes holds is known until a write that may
// reach it, and a store into one local's bounds changes no other local.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare -mllvm -safe-c-ownership=false %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

void set(int *x);
unsigned long length(const char *__null_terminated s _Noescape);

struct state {
  unsigned long size, used;
} _Invariant(used <= size);
int run(struct state *s);

int field_before_the_call(unsigned long n) {
  struct state s = {.size = n};
  s.used = 0;
  return run(&s);
}

int set_after_the_call(void) {
  int m[4] = {0};
  int x = 1;
  // CHECK: :[[#@LINE+2]]:11: error: Safe C cannot prove '0 <= x && x < 4'
  // CHECK: compare gained subscript {{.*}}:[[#@LINE+1]]:11
  int r = m[x];
  set(&x);
  return r;
}

int flags(const char *__null_terminated a) {
  int h[3] = {0};
  for (const char *__null_terminated p = a; *p; p++) {
    char c = *p;
    if (c < '1' || c > '3')
      return 0;
    h[c - '1'] = 1;
  }
  return h[0];
}

unsigned long zero_at_a_variable_index(unsigned i) {
  char t[8];
  t[i % 8] = 0;
  return length(t);
}

int read_after_the_call(void) {
  int m[4] = {0};
  int x = 1;
  set(&x);
  // CHECK: :[[#@LINE+1]]:10: error: Safe C cannot prove '0 <= x && x < 4'
  return m[x];
}

int written_through_a_pointer(int c) {
  int m[4] = {0};
  int x = 1, y = 2;
  int *q = c ? &x : &y;
  *q = 100;
  // CHECK: :[[#@LINE+1]]:10: error: Safe C cannot prove '0 <= x && x < 4'
  return m[x];
}

int element_written_through_a_pointer(int i) {
  int m[4] = {0};
  int t[4] = {1, 1, 1, 1};
  if (i < 0 || i > 3)
    return 0;
  int *q = t;
  q[i] = 9;
  // CHECK: :[[#@LINE+1]]:10: error: Safe C cannot prove '0 <= t[0] && t[0] < 4'
  return m[t[0]];
}

int in_a_loop(int n) {
  int m[4] = {0};
  int x = 1;
  for (int k = 0; k < n; k++) {
    // CHECK: :[[#@LINE+1]]:5: error: Safe C cannot prove '0 <= x && x < 4'
    m[x] = 0;
    set(&x);
  }
  return 0;
}

unsigned long zero_in_another_buffer(char *__counted_by(8) p) {
  char t[8];
  p[(&t[3] - &t[0]) & 7] = 0;
  // CHECK: :[[#@LINE+1]]:17: error: Safe C cannot prove
  return length(t);
}

struct room {
  unsigned long cap, used;
} _Invariant(used <= cap);
unsigned long empty(struct room *_Nullable r) _Post(return == 3);
void take(struct room *r);

void list_that_calls_between_its_stores(void) {
  struct room *_Nullable g = 0;
again:;
  // CHECK: :[[#@LINE+3]]:44: error: Safe C cannot prove 'g' points to a whole element
  // CHECK: compare lost inv-init {{.*}}:[[#@LINE+2]]:19
  // CHECK: compare gained to-single {{.*}}:[[#@LINE+1]]:44
  struct room r = {.cap = 3, .used = empty(g)};
  if (!g) {
    g = &r;
    goto again;
  }
  take(&r);
}
