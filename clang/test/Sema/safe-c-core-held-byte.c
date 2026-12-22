// A byte loaded from or stored to a buffer, 0 and not written since, ends a
// string that starts at or before the byte and whose bounds reach past it.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare -mllvm -safe-c-ownership=false %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not='cannot prove'

typedef long unsigned int size_t;
void st(const char *__null_terminated s);
void w(void);
int cnt(void);

void ends_dbn_n1(const char *__counted_by(n) p, size_t n) {
  if (n > 0 && p[n - 1] == 0) {
    w();
    st(__unsafe_null_terminated_from_indexable(p));
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator
  }
}

void ends_dbn_n2(char *__counted_by(n) p, size_t n) {
  if (n > 0 && p[n - 1] == 0) {
    p[n - 1] = 'a';
    st(__unsafe_null_terminated_from_indexable(p));
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator
  }
}

void ends_dbn_n3(const char *__counted_by(n) p, size_t n) {
  if (n > 2 && p[1] == 0)
    st(__unsafe_null_terminated_from_indexable(p + 2));
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator
}

void ends_dbn_n4(const char *__counted_by(n) p, const char *__counted_by(n) q,
                 size_t n) {
  if (n > 0 && p[n - 1] == 0)
    st(__unsafe_null_terminated_from_indexable(q));
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator
}

void ends_dbn_n5(const char *__counted_by(n) p, size_t n) {
  if (n > 0 && p[n - 1] != 0)
    st(__unsafe_null_terminated_from_indexable(p));
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator
}

void ends_dbn_n6(const char *__counted_by(n) p, size_t n) {
  if (n > 4 && p[4] == 0) {
    const char *__counted_by(3) q = p;
    st(__unsafe_null_terminated_from_indexable(q));
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator
  }
}

void ends_dbn_n7(const char *__counted_by(n) p, size_t n) {
  for (size_t i = 0; i < n; i++) {
    if (p[i] != 0) {
      if (cnt())
        st(__unsafe_null_terminated_from_indexable(p + i));
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator
    }
  }
}

void ends_dbn_n8(const int *__counted_by(n) p, size_t n,
                 const char *__counted_by(n) q) {
  if (n > 0 && p[n - 1] == 0)
    st(__unsafe_null_terminated_from_indexable(q));
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator
}

void ends_dbn_g1(const char *__counted_by(n) p, size_t n) {
  if (n > 2 && p[2] == 0)
    st(__unsafe_null_terminated_from_indexable(p + 2));
}

void ends_dbn_g2(const char *__counted_by(n) p, size_t n) {
  if (n > 2 && p[2] == 0)
    st(__unsafe_null_terminated_from_indexable(p + 1));
}

void ends_dbn_g3(const char *__counted_by(n) p, size_t n, size_t i) {
  if (i < n && p[i] == 0)
    st(__unsafe_null_terminated_from_indexable(p));
}

void ends_dbn_g4(const char *__counted_by(n) p, size_t n, size_t i) {
  if (i < n && !p[i])
    st(__unsafe_null_terminated_from_indexable(p + i));
}

void ends_dbn_g5(char *__counted_by(n) p, size_t n) {
  if (n > 3) {
    p[3] = 0;
    st(__unsafe_null_terminated_from_indexable(p));
  }
}

void ends_dbn_g6(const char *__counted_by(n) p, size_t n) {
  if (n == 0 || p[n - 1])
    return;
  if (n > 7)
    st(__unsafe_null_terminated_from_indexable(p));
  else
    st(__unsafe_null_terminated_from_indexable(p));
}

void ends_dbn_g7(const char *__counted_by(n) p, size_t n) {
  for (size_t i = 0; i < n; i++)
    if (p[i] == 0) {
      st(__unsafe_null_terminated_from_indexable(p));
      return;
    }
}

void ends_dbn_n9(char *__counted_by(n) p, size_t n, size_t i) {
  if (n > 3 && i < n) {
    p[3] = 0;
    p[i] = 1;
    st(__unsafe_null_terminated_from_indexable(p));
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator
  }
}

void ends_dbn_n10(char *__counted_by(n) p, size_t n, int *__counted_by(2) q) {
  if (n > 3) {
    p[3] = 0;
    q[1] = 1;
    st(__unsafe_null_terminated_from_indexable(p));
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator
  }
}

void ends_dbn_g8(char *__counted_by(n) p, size_t n, size_t k, char c) {
  if (k < n) {
    p[k] = c;
    if (c == 0)
      st(__unsafe_null_terminated_from_indexable(p));
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator
// CHECK: compare gained term-from-indexable {{.*}}:[[@LINE-2]]:
  }
}
