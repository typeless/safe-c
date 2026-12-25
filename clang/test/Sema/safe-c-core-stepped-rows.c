// A pointer or an index that starts at a variable and steps with a counter is
// related to the counter, whether the counter rises or falls.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h %s 2>&1 | FileCheck %s \
// RUN:   --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;
typedef unsigned char u8;
#define INT_MAX __INT_MAX__
#define UINT_MAX (__INT_MAX__ * 2u + 1)
u8 *_Nullable __sized_by_or_null(n) take(size_t n);

void up_const(u8 *__counted_by(n) q, int n) {
  u8 *__indexable d = q;
  for (int i = 0; i < n; ++i, d += 1)
    d[0] = 1;
}

void up_const2(u8 *__counted_by(n * 2) q, int n) {
  if (n > 1000)
    return;
  u8 *__indexable d = q;
  for (int i = 0; i < n; ++i, d += 2)
    d[1] = 1;
}

void up_var1(u8 *__counted_by(n) q, int n, int s, int x) {
  if (s < 0 || s > n || x > n - s)
    return;
  u8 *__indexable d = q + s;
  for (int i = 0; i < x; ++i, d += 1)
    d[0] = 1;
}

void up_var2(u8 *__counted_by(n) q, int n, int s, int x) {
  if (n > 100000 || s < 0 || s > n || x < 0 || x > 1000 || x * 2 > n - s)
    return;
  u8 *__indexable d = q + s;
  for (int i = 0; i < x; ++i, d += 2)
    d[1] = 1;
}

void dn_const(u8 *__counted_by(n) q, int n) {
  u8 *__indexable d = q;
  for (int i = n - 1; i >= 0; --i, d += 1)
    d[0] = 1;
}

void dn_const2(u8 *__counted_by(n * 2) q, int n) {
  if (n > 1000)
    return;
  u8 *__indexable d = q;
  for (int i = n - 1; i >= 0; --i, d += 2)
    d[1] = 1;
}

void dn_var2(u8 *__counted_by(n) q, int n, int s, int x) {
  if (n > 100000 || s < 0 || s > n || x < 0 || x > 1000 || x * 2 > n - s)
    return;
  u8 *__indexable d = q + s;
  for (int i = x - 1; i >= 0; --i, d += 2)
    d[1] = 1;
}

void idx_dn_var1(u8 *__counted_by(n) q, int n, int s, int x) {
  if (s < 0 || s > n || x > n - s)
    return;
  int d = s;
  for (int i = x; i > 0; --i, d += 1)
    q[d] = 1;
}

static u8 *_Nullable __sized_by_or_null(a * b * c) mad3(int a, int b, int c) {
  if (a < 0 || b < 0 || c < 0)
    return 0;
  if (b != 0 && a > INT_MAX / b)
    return 0;
  if (c != 0 && a * b > INT_MAX / c)
    return 0;
  return take(a * b * c);
}

void a_up_index(int x, int y) {
  if (x <= 0 || y <= 0)
    return;
  u8 *_Nullable __indexable g = mad3(2, x, y);
  if (!g)
    return;
  for (int j = 0; j < (int)y; ++j) {
    u8 *__indexable d = g + j * x * 2;
    for (int i = 0; i < x; ++i) {
      d[i * 2] = 1;
      d[i * 2 + 1] = 2;
    }
  }
}

void b_up_step(int x, int y) {
  if (x <= 0 || y <= 0)
    return;
  u8 *_Nullable __indexable g = mad3(2, x, y);
  if (!g)
    return;
  for (int j = 0; j < (int)y; ++j) {
    u8 *__indexable d = g + j * x * 2;
    for (int i = 0; i < x; ++i, d += 2) {
      d[0] = 1;
      d[1] = 2;
    }
  }
}

void c_down_step(int x, int y) {
  if (x <= 0 || y <= 0)
    return;
  u8 *_Nullable __indexable g = mad3(2, x, y);
  if (!g)
    return;
  for (int j = 0; j < (int)y; ++j) {
    u8 *__indexable d = g + j * x * 2;
    for (int i = x - 1; i >= 0; --i, d += 2) {
      d[0] = 1;
      d[1] = 2;
    }
  }
}

void e_var(int x, int y, int n) {
  if (x <= 0 || y <= 0)
    return;
  if (n != 2)
    return;
  u8 *_Nullable __indexable g = mad3(n, x, y);
  if (!g)
    return;
  for (int j = 0; j < (int)y; ++j) {
    u8 *__indexable d = g + j * x * n;
    for (int i = 0; i < x; ++i, d += 2) {
      d[0] = 1;
      d[1] = 2;
    }
  }
}

void f_var_switch(int x, int y, int n) {
  if (x <= 0 || y <= 0)
    return;
  if (n < 1 || n > 4)
    return;
  u8 *_Nullable __indexable g = mad3(n, x, y);
  if (!g)
    return;
  for (int j = 0; j < (int)y; ++j) {
    u8 *__indexable d = g + j * x * n;
    switch (n) {
    case 2:
      for (int i = 0; i < x; ++i, d += 2) {
        d[0] = 1;
        d[1] = 2;
      }
      break;
    default:
      break;
    }
  }
}

void h_unsigned_signs(unsigned x, unsigned y) {
  if (x < 1 || y < 1 || x > INT_MAX || y > INT_MAX)
    return;
  u8 *_Nullable __indexable g = mad3(2, x, y);
  if (!g)
    return;
  for (int j = 0; j < (int)y; ++j) {
    u8 *__indexable d = g + j * x * 2;
    for (int i = x - 1; i >= 0; --i, d += 2) {
      d[0] = 1;
      d[1] = 2;
    }
  }
}

void one_past(u8 *__counted_by(n) q, int n, int s, int x) {
  if (s < 0 || s > n || x > n - s)
    return;
  u8 *__indexable d = q + s;
  for (int i = 0; i < x; ++i, d += 1)
    d[1] = 1;
    // CHECK: :[[@LINE-1]]:5: error: Safe C cannot prove
}

void step_too_wide(u8 *__counted_by(n) q, int n, int s, int x) {
  if (n > 100000 || s < 0 || s > n || x < 0 || x > 1000 || x * 2 > n - s)
    return;
  u8 *__indexable d = q + s;
  for (int i = 0; i < x; ++i, d += 3)
    d[1] = 1;
    // CHECK: :[[@LINE-1]]:5: error: Safe C cannot prove
}

void one_more(u8 *__counted_by(n) q, int n, int s, int x) {
  if (s < 0 || s > n || x > n - s)
    return;
  u8 *__indexable d = q + s;
  for (int i = 0; i <= x; ++i, d += 1)
  // CHECK: :[[@LINE-1]]:34: error: Safe C cannot prove
    d[0] = 1;
    // CHECK: :[[@LINE-1]]:5: error: Safe C cannot prove
}

void row_past(int x, int y) {
  if (x <= 0 || y <= 0)
    return;
  u8 *_Nullable __indexable g = mad3(2, x, y);
  if (!g)
    return;
  for (int j = 0; j <= y; ++j) {
    u8 *__indexable d = g + j * x * 2;
    // CHECK: :[[@LINE-1]]:25: error: Safe C cannot prove
    for (int i = x - 1; i >= 0; --i, d += 2)
      d[1] = 2;
      // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove
  }
}

void start_moves(u8 *__counted_by(n) q, int n, int s, int x) {
  if (s < 0 || s > n || x > n - s)
    return;
  u8 *__indexable d = q + s;
  for (int i = 0; i < x; ++i, d += 1) {
  // CHECK: :[[@LINE-1]]:33: error: Safe C cannot prove
    d[0] = 1;
    // CHECK: :[[@LINE-1]]:5: error: Safe C cannot prove
    if (i == 3)
      d += 1;
      // CHECK: :[[@LINE-1]]:9: error: Safe C cannot prove
  }
}

int both_fall(const u8 *__counted_by(n) q, int n, int s, int x, int u) {
  if (n > 100000 || s < 0 || s > n || x < 0 || x > 1000 || x * 2 > n - (s + u) || u < 0 || u > 50 || s > n - 50)
    return 0;
  const u8 *__bidi_indexable d = q + u + s + x * 2;
  int sum = 0;
  for (int i = x; i > 0; --i) {
    d -= 2;
    sum ^= d[0];
  }
  return sum;
}

void constant_less(char *__counted_by(100) b, int x) {
  short w = 0;
  for (int i = 0; x > 0 && i < 40; ++i) {
    if (w < 8)
      w += 4 - x;
    b[i] = w;
  }
}

int narrow_counter(const u8 *__counted_by(n) q, int n, int s, int x) {
  if (n > 100000 || s < 0 || s > n || x < 0 || x > 1000 || x * 2 > n - s)
    return 0;
  int sum = 0;
  const u8 *__indexable d = q + s;
  for (unsigned char i = 0; i < x; ++i, d += 2)
  // CHECK: :[[@LINE-1]]:43: error: Safe C cannot prove
    sum ^= d[1];
    // CHECK: :[[@LINE-1]]:12: error: Safe C cannot prove
  return sum;
}

int counter_starts_again(const u8 *__counted_by(n) q, int n, int s, int x) {
  if (n > 100000 || s < 0 || s > n || x < 0 || x > 1000 || x * 2 > n - s)
    return 0;
  int sum = 0;
  const u8 *__indexable d = q + s;
  for (int i = 0; i < x; ++i, d += 2) {
  // CHECK: :[[@LINE-1]]:33: error: Safe C cannot prove
    sum ^= d[1];
    // CHECK: :[[@LINE-1]]:12: error: Safe C cannot prove
    if (sum == 3)
      i = 0;
  }
  return sum;
}

int two_steps(const u8 *__counted_by(n) q, int n, int s, int x) {
  if (n > 100000 || s < 0 || s > n || x < 0 || x > 1000 || x * 2 > n - s)
    return 0;
  int sum = 0;
  const u8 *__indexable d = q + s;
  for (int i = 0; i < x; ++i) {
    sum ^= d[1];
    // CHECK: :[[@LINE-1]]:12: error: Safe C cannot prove
    if (sum & 1)
      d += 2;
      // CHECK: :[[@LINE-1]]:9: error: Safe C cannot prove
    else
      d += 4;
      // CHECK: :[[@LINE-1]]:9: error: Safe C cannot prove
  }
  return sum;
}

int counter_waits(const u8 *__counted_by(n) q, int n, int s, int x) {
  if (n > 100000 || s < 0 || s > n || x < 0 || x > 1000 || x * 2 > n - s)
    return 0;
  int sum = 0;
  const u8 *__indexable d = q + s;
  for (int i = 0; i < x;) {
    sum ^= d[1];
    // CHECK: :[[@LINE-1]]:12: error: Safe C cannot prove
    d += 2;
    // CHECK: :[[@LINE-1]]:7: error: Safe C cannot prove
    if (sum & 1)
      continue;
    ++i;
  }
  return sum;
}

int other_object(const u8 *__counted_by(n) q, int n, int s, int x, const u8 *__counted_by(4) r) {
  if (n > 100000 || s < 0 || s > n || x < 0 || x > 1000 || x * 2 > n - s)
    return 0;
  int sum = 0;
  const u8 *__indexable d = q + s;
  for (int i = 0; i < x; ++i, d += 2) {
  // CHECK: :[[@LINE-1]]:33: error: Safe C cannot prove
    sum ^= d[1];
    // CHECK: :[[@LINE-1]]:12: error: Safe C cannot prove
    if (i == 1)
      d = r;
  }
  return sum;
}
