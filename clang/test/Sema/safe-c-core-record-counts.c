// A counted pointer field read from a struct held in a local keeps its count:
// the use's own count assume gives the held value its bytes in the state,
// whatever stored it (a parameter, a call result, a copy, a join of arms) and
// until the value or its count is redefined. The one-past twin of each stays
// an error. A `_Nullable` field's `single` assume does the same, which proves a
// member read the old prover cannot (gained).
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=unproven --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;

struct _View str {
  const char *__counted_by(len) p;
  size_t len;
};

struct str trim(struct str s);

int direct(struct str s, size_t b) {
  if (b < s.len)
    return s.p[b];
  return 0;
}

int direct_past(struct str s, size_t b) {
  if (b <= s.len)
    // COMPARE: safe-c-core-record-counts.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
    return s.p[b];
  return 0;
}

int trim_end(struct str s) {
  size_t b = 0, e = s.len;
  while (b < e && s.p[b] == ' ')
    b++;
  while (e > b && s.p[e - 1] == ' ')
    e--;
  return (int)(e - b);
}

int returned(struct str s, size_t b) {
  struct str r = trim(s);
  if (b < r.len)
    return r.p[b];
  return 0;
}

int joined(struct str s, int c, size_t b) {
  struct str r = s;
  if (c)
    r = trim(s);
  if (b < r.len)
    return r.p[b];
  return 0;
}

int joined_past(struct str s, int c, size_t b) {
  struct str r = s;
  if (c)
    r = trim(s);
  if (b <= r.len)
    // COMPARE: safe-c-core-record-counts.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
    return r.p[b];
  return 0;
}

int reassigned_in_loop(struct str s) {
  struct str rest = trim(s);
  int k = 0;
  while (rest.len) {
    size_t n = 0;
    while (n < rest.len && rest.p[n] != ' ')
      n++;
    k++;
    rest = trim(rest);
  }
  return k;
}

int reassigned_in_loop_past(struct str s) {
  struct str rest = trim(s);
  int k = 0;
  while (rest.len) {
    size_t n = 0;
    // COMPARE: safe-c-core-record-counts.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
    while (n <= rest.len && rest.p[n] != ' ')
      n++;
    k++;
    rest = trim(rest);
  }
  return k;
}

int copied_from_pointer(struct str *ps, size_t b) {
  struct str r = *ps;
  if (b < r.len)
    return r.p[b];
  return 0;
}

int copied_from_pointer_past(struct str *ps, size_t b) {
  struct str r = *ps;
  if (b <= r.len)
    // COMPARE: safe-c-core-record-counts.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
    return r.p[b];
  return 0;
}

struct outer {
  struct str s;
  int x;
};

int nested(struct outer o, size_t b) {
  if (b < o.s.len)
    return o.s.p[b];
  return 0;
}

int nested_past(struct outer o, size_t b) {
  if (b <= o.s.len)
    // COMPARE: safe-c-core-record-counts.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
    return o.s.p[b];
  return 0;
}

struct str g;

int copied_from_global(size_t b) {
  struct str r = g;
  if (b < r.len)
    return r.p[b];
  return 0;
}

int pointer_replaced(struct str s, struct str t, size_t b) {
  if (b < s.len) {
    s = t;
    // COMPARE: safe-c-core-record-counts.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
    return s.p[b];
  }
  return 0;
}

int local_alias_loop(struct str s) {
  const char *q = s.p;
  int k = 0;
  for (size_t i = 0; i < s.len; i++)
    k += q[i];
  return k;
}

int view_of_wider(const char *__counted_by(8) w, size_t i) {
  struct str c = {w, 4};
  int k = c.len ? c.p[0] : 0;
  if (i < 8)
    k += w[i];
  return k;
}

int view_of_wider_past(const char *__counted_by(8) w) {
  struct str c = {w, 4};
  // COMPARE: safe-c-core-record-counts.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  return c.p[4];
}

struct node {
  int v;
};

struct _View nodes {
  struct node *_Nullable p;
};

void use(int);
int more(void);

void always_null(void) {
  struct node *_Nullable b = 0;
  struct nodes v = {0};
  while (more()) {
    b = v.p;
    for (int y = 0; y < 3; y++)
      if (b)
        use(b->v);
    v.p = b;
  }
}

struct _View cursor {
  const struct node *_Nullable p;
  int n;
};

struct cursor first_of(int k);

int last_value(void) {
  const struct node *_Nullable e = 0;
  while (more()) {
    struct cursor w = first_of(1);
    e = w.p;
  }
  if (e)
    // COMPARE: safe-c-core-record-counts.c:[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove 'e->v' is in bounds
    // COMPARE: compare gained member {{.*}}safe-c-core-record-counts.c:[[@LINE+1]]:{{[0-9]+}} 'e->v'
    return e->v;
  return 0;
}

int last_value_past(void) {
  const struct node *_Nullable e = 0;
  while (more()) {
    struct cursor w = first_of(1);
    e = w.p;
  }
  if (e)
    // COMPARE: safe-c-core-record-counts.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'e[1]' is in bounds
    return e[1].v;
  return 0;
}

struct flexible {
  int n;
  int d[__counted_by(n)];
};

// COMPARE: safe-c-core-record-counts.c:[[@LINE+1]]:{{[0-9]+}}: error: -fbounds-safety forbids passing 'struct flexible' by copy
int flexible_by_value(struct flexible f) { return f.n; }
