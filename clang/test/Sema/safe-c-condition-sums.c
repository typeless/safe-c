// A comparison in a contract may add any number of integers, each times a
// constant: what it says of the sum bounds the accesses below it, and nothing
// one byte further.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -mllvm -safe-c-ownership=false -verify %s

typedef __SIZE_TYPE__ size_t;
typedef unsigned __int128 u128;

int three(const char *__counted_by(n) p, unsigned n, unsigned at, unsigned len)
    _Pre(at + len < n) { // expected-note 2 {{the '_Pre' is here}}
  return p[at + (size_t)len];
}
int three_past(const char *__counted_by(n) p, unsigned n, unsigned at,
               unsigned len) _Pre(at + len <= n) {
  return p[at + (size_t)len]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
int stepped(const char *__counted_by(64) p, unsigned at, unsigned len)
    _Pre(at + len <= 63 && len > 0) {
  unsigned next = at + 1, rest = len - 1;
  return p[next + rest];
}
int stepped_past(const char *__counted_by(64) p, unsigned at, unsigned len)
    _Pre(at + len <= 63 && len > 0) {
  unsigned next = at + 2, rest = len - 1;
  return p[next + rest]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
int calls_three(const char *__counted_by(n) p, unsigned n, unsigned at,
                unsigned len) {
  if (n <= at || len >= n - at)
    return 0;
  return three(p, n, at, len);
}
int calls_three_past(const char *__counted_by(n) p, unsigned n, unsigned at,
                     unsigned len) {
  if (n < at || len > n - at)
    return 0;
  return three(p, n, at, len); // expected-error {{Safe C cannot prove 'at + len < n', which 'three' requires}} expected-note {{check it before the call}}
}
// The C check wraps, and the contract does not.
int calls_three_wraps(const char *__counted_by(n) p, unsigned n, unsigned at,
                      unsigned len) {
  if (at + len >= n)
    return 0;
  return three(p, n, at, len); // expected-error {{Safe C cannot prove 'at + len < n', which 'three' requires}} expected-note {{check it before the call}}
}

int four(const char *__counted_by(n) p, unsigned n, unsigned a, unsigned b,
         unsigned c) _Pre(a + b + c + 1 <= n) {
  return p[(size_t)a + b + c];
}
int four_past(const char *__counted_by(n) p, unsigned n, unsigned a, unsigned b,
              unsigned c) _Pre(a + b + c <= n) {
  return p[(size_t)a + b + c]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}

int twice(const char *__counted_by(n) p, unsigned n, unsigned i)
    _Pre(2 * i < n) {
  return p[2 * (size_t)i];
}
int twice_past(const char *__counted_by(n) p, unsigned n, unsigned i)
    _Pre(i * 2 <= n) {
  return p[2 * (size_t)i]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}

struct window {
  char *__counted_by(size) buf;
  unsigned size, start, ahead, half;
} _Invariant(start + ahead <= size && size == 2 * half); // expected-note 0+ {{the invariant is written here}}

int in_window(struct window *w, unsigned i) {
  if (i >= w->ahead)
    return 0;
  return w->buf[w->start + (size_t)i];
}
int in_window_past(struct window *w, unsigned i) {
  if (i > w->ahead)
    return 0;
  return w->buf[w->start + (size_t)i]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
int in_half(struct window *w, unsigned i) {
  if (i >= w->half)
    return 0;
  return w->buf[w->half + (size_t)i];
}
int in_half_past(struct window *w, unsigned i) {
  if (i > w->half)
    return 0;
  return w->buf[w->half + (size_t)i]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
void takes(struct window *w, unsigned n) {
  if (n > w->ahead)
    return;
  w->ahead -= n;
  w->start += n;
}
void takes_first(struct window *w, unsigned n) {
  if (n > w->ahead)
    return;
  w->start += n;
  w->ahead -= n;
}
void takes_one_side(struct window *w, unsigned n) {
  if (n > w->ahead)
    return;
  w->start += n; // expected-error {{Safe C cannot prove '(w->start + n) + w->ahead <= w->size' after this write to 'w->start'}} expected-note {{check the new value first}}
}
void grows(struct window *w) {
  w->half += 1; // expected-error {{Safe C cannot prove 'w->size == 2 * (w->half + 1)' after this write to 'w->half'}} expected-note {{check the new value first}}
}
// Each value of a sum is one the invariant names.
unsigned *third(struct window *w) { return &w->ahead; } // expected-error {{the address of 'ahead' would let it change}}

void starts(void) {
  struct window ok = {0};
  struct window sum = {.start = 1}; // expected-error {{Safe C cannot prove '1 + 0 <= 0' for this initializer}}
  (void)ok; (void)sum;
}
struct plain { unsigned a, b, c; } _Invariant(a + b <= 3 * c); // expected-note {{the invariant is written here}}
struct plain fits = {1, 2, 1};
struct plain over = {2, 2, 1}; // expected-error {{Safe C cannot prove '2 + 2 <= 3 * 1' for this initializer}}

unsigned between(unsigned z, unsigned s, unsigned a, unsigned n) _Pre(s + a <= z)
    _Pre(n <= a) _Post(return <= z) {
  return s + n;
}
unsigned between_past(unsigned z, unsigned s, unsigned a, unsigned n) _Pre(s + a <= z)
    _Pre(n <= a + 1) _Post(return <= z) { // expected-note {{the function promises it here}}
  return s + n; // expected-error {{Safe C cannot prove '(s + n) <= z'}} expected-note {{}}
}
void split(unsigned z, unsigned s, unsigned a) _Pre(s + a <= z); // expected-note {{the '_Pre' is here}}
void move_on(unsigned z, unsigned s, unsigned a, unsigned n) _Pre(s + a <= z) _Pre(n <= a) {
  split(z, s + n, a - n);
}
void move_past(unsigned z, unsigned s, unsigned a, unsigned n) _Pre(s + a <= z) _Pre(n < a) {
  split(z, s + n + 1, a - n); // expected-error {{Safe C cannot prove}} expected-note {{}}
}
char weighted(const char *__counted_by(z) p, unsigned z, unsigned a, unsigned b, unsigned c)
    _Pre(a + 2 * b + c < z) {
  return p[a + b];
}
char weighted_past(const char *__counted_by(z) p, unsigned z, unsigned a, unsigned b, unsigned c)
    _Pre(a + 2 * b + c <= z) {
  return p[a + 2 * b]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
char subtracted(const char *__counted_by(z) p, unsigned z, unsigned a, unsigned b)
    _Pre(a - b < z) _Pre(a >= b) {
  return p[a - b];
}
char subtracted_wraps(const char *__counted_by(z) p, unsigned z, unsigned a, unsigned b)
    _Pre(a - b < z) {
  return p[a - b]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}

// The order and the side a value is written on do not matter to whether two declarations agree.
void same(int a, int b, int c) _Pre(a + b < c);
void same(int a, int b, int c) _Pre(c > b + a);
void same_scaled(int a, int b) _Pre(2 * a <= b + a);
void same_scaled(int a, int b) _Pre(a - b <= 0);
void same_equal(int a, int b) _Pre(a == b);
void same_equal(int a, int b) _Pre(b == a);
void other(int a, int b, int c) _Pre(a + b < c); // expected-note {{previous}}
void other(int a, int b, int c) _Pre(a - b < c); // expected-error {{conflicting types for 'other'}}
void other_scale(int a, int b) _Pre(2 * a < b); // expected-note {{previous}}
void other_scale(int a, int b) _Pre(3 * a < b); // expected-error {{conflicting types for 'other_scale'}}

int loop_of_three(const char *__counted_by(n) s, unsigned n) {
  unsigned at = 0, left = n, odd = 0;
  while (left != 0) {
    _Invariant(at + left <= n);
    odd += s[at] & 1;
    at++;
    left--;
  }
  return odd != 0;
}
int loop_of_three_past(const char *__counted_by(n) s, unsigned n) {
  unsigned at = 0, left = n, odd = 0;
  while (left != 0) {
    _Invariant(at + left <= n);
    at++;
    left--;
    odd += s[at] & 1; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
  }
  return odd != 0;
}

// The value stored in a branch is not one the other path has computed, so
// nothing about it is kept where they meet, and the rest is still proven.
struct queue {
  int at, left, size;
} _Invariant(0 <= left && at + left <= size); // expected-note 0+{{the invariant is written here}}
int after_branch(struct queue *q) {
  if (q->left > 0)
    q->left--;
  return 0;
}
int after_branch_past(struct queue *q) {
  if (q->left > 0)
    q->left -= 2; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  return 0;
}

// A register keeps the value of its last computation, or has none yet, where
// the variable it was computed from has another value: after a loop that may
// not run and after a branch that may not be taken.
struct part {
  int at, left;
} _Invariant(0 <= at && 0 <= left && at + left <= 8);
int after_loop_past(const char *__counted_by(8) p, struct part o) {
  while (o.left > 0)
    o.left--;
  return p[o.at + o.left]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
int after_loop(const char *__counted_by(9) p, struct part o) {
  while (o.left > 0)
    o.left--;
  return p[o.at + o.left];
}
int after_test_past(const char *__counted_by(8) p, struct part o) {
  if (o.left > 0) {
    o.left--;
  }
  return p[o.at + o.left]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
int other_branch_past(const char *__counted_by(9) p, struct part o) {
  int sum = 0;
  if (o.at < 1) {
    sum += p[o.at + o.left - 1]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
  } else {
    o.at--;
  }
  return sum;
}
