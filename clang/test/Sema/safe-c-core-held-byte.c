// A byte loaded from or stored to a buffer, 0 and not written since, ends a
// string that starts at or before the byte and whose bounds reach past it.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -mllvm \
// RUN:   -safe-c-ownership=false %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not='cannot prove' --implicit-check-not=error:

typedef long unsigned int size_t;
void st(const char *__null_terminated s);
void w(void);
int cnt(void);

void ends_dbn_n1(const char *__counted_by(n) p, size_t n) {
  if (n > 0 && p[n - 1] == 0) {
    w();
    // CHECK-DAG: :[[@LINE+3]]:{{[0-9]+}}: error: '__unsafe_terminated_by_from_indexable' can switch off Safe
    // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: this buffer is checked for its terminator before the call, a
    // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds
    st(__unsafe_null_terminated_from_indexable(p));
  }
}

void ends_dbn_n2(char *__counted_by(n) p, size_t n) {
  if (n > 0 && p[n - 1] == 0) {
    p[n - 1] = 'a';
    // CHECK-DAG: :[[@LINE+3]]:{{[0-9]+}}: error: '__unsafe_terminated_by_from_indexable' can switch off Safe
    // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: this buffer is checked for its terminator before the call, a
    // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds
    st(__unsafe_null_terminated_from_indexable(p));
  }
}

void ends_dbn_n3(const char *__counted_by(n) p, size_t n) {
  if (n > 2 && p[1] == 0)
    // CHECK-DAG: :[[@LINE+3]]:{{[0-9]+}}: error: '__unsafe_terminated_by_from_indexable' can switch off Safe
    // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: this buffer is checked for its terminator before the call, a
    // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds
    st(__unsafe_null_terminated_from_indexable(p + 2));
}

void ends_dbn_n4(const char *__counted_by(n) p, const char *__counted_by(n) q,
                 size_t n) {
  if (n > 0 && p[n - 1] == 0)
    // CHECK-DAG: :[[@LINE+3]]:{{[0-9]+}}: error: '__unsafe_terminated_by_from_indexable' can switch off Safe
    // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: this buffer is checked for its terminator before the call, a
    // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds
    st(__unsafe_null_terminated_from_indexable(q));
}

void ends_dbn_n5(const char *__counted_by(n) p, size_t n) {
  if (n > 0 && p[n - 1] != 0)
    // CHECK-DAG: :[[@LINE+3]]:{{[0-9]+}}: error: '__unsafe_terminated_by_from_indexable' can switch off Safe
    // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: this buffer is checked for its terminator before the call, a
    // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds
    st(__unsafe_null_terminated_from_indexable(p));
}

void ends_dbn_n6(const char *__counted_by(n) p, size_t n) {
  if (n > 4 && p[4] == 0) {
    const char *__counted_by(3) q = p;
    // CHECK-DAG: :[[@LINE+3]]:{{[0-9]+}}: error: '__unsafe_terminated_by_from_indexable' can switch off Safe
    // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: this buffer is checked for its terminator before the call, a
    // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds
    st(__unsafe_null_terminated_from_indexable(q));
  }
}

void ends_dbn_n7(const char *__counted_by(n) p, size_t n) {
  for (size_t i = 0; i < n; i++) {
    if (p[i] != 0) {
      if (cnt())
        // CHECK-DAG: :[[@LINE+3]]:{{[0-9]+}}: error: '__unsafe_terminated_by_from_indexable' can switch off Safe
        // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: this buffer is checked for its terminator before the call, a
        // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds
        st(__unsafe_null_terminated_from_indexable(p + i));
    }
  }
}

void ends_dbn_n8(const int *__counted_by(n) p, size_t n,
                 const char *__counted_by(n) q) {
  if (n > 0 && p[n - 1] == 0)
    // CHECK-DAG: :[[@LINE+3]]:{{[0-9]+}}: error: '__unsafe_terminated_by_from_indexable' can switch off Safe
    // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: this buffer is checked for its terminator before the call, a
    // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds
    st(__unsafe_null_terminated_from_indexable(q));
}

void ends_dbn_g1(const char *__counted_by(n) p, size_t n) {
  if (n > 2 && p[2] == 0)
    // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: '__unsafe_terminated_by_from_indexable' can switch off Safe
    // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: this buffer is checked for its terminator before the call, a
    st(__unsafe_null_terminated_from_indexable(p + 2));
}

void ends_dbn_g2(const char *__counted_by(n) p, size_t n) {
  if (n > 2 && p[2] == 0)
    // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: '__unsafe_terminated_by_from_indexable' can switch off Safe
    // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: this buffer is checked for its terminator before the call, a
    st(__unsafe_null_terminated_from_indexable(p + 1));
}

void ends_dbn_g3(const char *__counted_by(n) p, size_t n, size_t i) {
  if (i < n && p[i] == 0)
    // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: '__unsafe_terminated_by_from_indexable' can switch off Safe
    // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: this buffer is checked for its terminator before the call, a
    st(__unsafe_null_terminated_from_indexable(p));
}

void ends_dbn_g4(const char *__counted_by(n) p, size_t n, size_t i) {
  if (i < n && !p[i])
    // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: '__unsafe_terminated_by_from_indexable' can switch off Safe
    // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: this buffer is checked for its terminator before the call, a
    st(__unsafe_null_terminated_from_indexable(p + i));
}

void ends_dbn_g5(char *__counted_by(n) p, size_t n) {
  if (n > 3) {
    p[3] = 0;
    // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: '__unsafe_terminated_by_from_indexable' can switch off Safe
    // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: this buffer is checked for its terminator before the call, a
    st(__unsafe_null_terminated_from_indexable(p));
  }
}

void ends_dbn_g6(const char *__counted_by(n) p, size_t n) {
  if (n == 0 || p[n - 1])
    return;
  if (n > 7)
    // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: '__unsafe_terminated_by_from_indexable' can switch off Safe
    // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: this buffer is checked for its terminator before the call, a
    st(__unsafe_null_terminated_from_indexable(p));
  else
    // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: '__unsafe_terminated_by_from_indexable' can switch off Safe
    // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: this buffer is checked for its terminator before the call, a
    st(__unsafe_null_terminated_from_indexable(p));
}

void ends_dbn_g7(const char *__counted_by(n) p, size_t n) {
  for (size_t i = 0; i < n; i++)
    if (p[i] == 0) {
      // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: '__unsafe_terminated_by_from_indexable' can switch off Safe
      // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: this buffer is checked for its terminator before the call, a
      st(__unsafe_null_terminated_from_indexable(p));
      return;
    }
}

void ends_dbn_n9(char *__counted_by(n) p, size_t n, size_t i) {
  if (n > 3 && i < n) {
    p[3] = 0;
    p[i] = 1;
    // CHECK-DAG: :[[@LINE+3]]:{{[0-9]+}}: error: '__unsafe_terminated_by_from_indexable' can switch off Safe
    // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: this buffer is checked for its terminator before the call, a
    // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds
    st(__unsafe_null_terminated_from_indexable(p));
  }
}

void ends_dbn_n10(char *__counted_by(n) p, size_t n, int *__counted_by(2) q) {
  if (n > 3) {
    p[3] = 0;
    q[1] = 1;
    // CHECK-DAG: :[[@LINE+3]]:{{[0-9]+}}: error: '__unsafe_terminated_by_from_indexable' can switch off Safe
    // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: this buffer is checked for its terminator before the call, a
    // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove a terminator lies within the pointer's bounds
    st(__unsafe_null_terminated_from_indexable(p));
  }
}

void ends_dbn_g8(char *__counted_by(n) p, size_t n, size_t k, char c) {
  if (k < n) {
    p[k] = c;
    if (c == 0)
      // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: '__unsafe_terminated_by_from_indexable' can switch off Safe
      // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: this buffer is checked for its terminator before the call, a
      st(__unsafe_null_terminated_from_indexable(p));
  }
}
