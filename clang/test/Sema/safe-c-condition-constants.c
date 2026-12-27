// Constants in a condition are mathematical integers too: '0u - 1' is -1 and
// '0x80000000u * 2' is 2^32, for the function's body, its callers and the
// conversion of its address alike.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

typedef char (*below)(const char *__counted_by(4) s, unsigned n) _Pre(n < 0x100000000);
char wraps(const char *__counted_by(4) s, unsigned n) _Pre(n < 0x80000000u * 2) {
  return s[n]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
below same = wraps;

typedef char (*above)(const char *__counted_by(4) s, unsigned n) _Pre(n + 1 > 0);
char less(const char *__counted_by(4) s, unsigned n) _Pre(n > 0u - 1) {
  return s[n]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
above also = less;

struct count { unsigned n; } _Invariant(n > 0u - 1);
static struct count g;
char past(const char *__counted_by(4) s, unsigned c) {
  if (g.n <= 100)
    return s[c]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
  return 0;
}

char times(const char *__counted_by(4) s, unsigned n) _Pre(n * (0u - 1) > -4) { return s[n]; }
char times_past(const char *__counted_by(4) s, unsigned n) _Pre(n * (0u - 1) > -5) {
  return s[n]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
char products(const char *__counted_by(4) s, unsigned long n) _Pre(1099511627776 * 4 + n < 1099511627776 * 4 + 4) {
  return s[n];
}
char products_past(const char *__counted_by(4) s, unsigned long n) _Pre(1099511627776 * 4 + n <= 1099511627776 * 4 + 4) {
  return s[n]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
char other(const char *__counted_by(4) s, unsigned n) _Pre(n < 8 / 2 * (1 << 0)) { return s[n]; }
int huge(unsigned n) _Pre(n < 1099511627776 * 1099511627776); // expected-error {{'1099511627776 * 1099511627776' is too large for a contract}}

int ends(char *__counted_by(n) b, unsigned n, unsigned k) _Pre(n >= 1) _Post(return == 0 || (_Terminated(b) && k < n)) {
  b[0] = 0;
  return k < n;
}
int ends_past(char *__counted_by(n) b, unsigned n, unsigned k) _Pre(n >= 1) _Post(return == 0 || (_Terminated(b) && k < n)) { // expected-note 0+ {{}}
  b[0] = 0;
  return k <= n; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
int ends_open(char *__counted_by(n) b, unsigned n, unsigned k) _Pre(n >= 1) _Post(return == 0 || (_Terminated(b) && k < n)) {
  b[0] = 1;
  return k < n; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}

void once(long long x) _Pre(1 * x < 0) {} // expected-note 0+ {{}}
void once_again(long long x) _Pre(x * 1 < 0) { once(x); }
void minus(long long x) _Pre(-1 * x > 0) { once(x); }
void minus_past(long long x) _Pre(-1 * x >= 0) {
  once(x); // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}

struct wide { unsigned __int128 n; } _Invariant(n < 4); // expected-note 0+ {{}}
static struct wide three = {3};
static struct wide most = {-1}; // expected-error {{}} expected-note 0+ {{}}
static struct wide high[2] = {{0}, {(unsigned __int128)1 << 127}}; // expected-error {{}} expected-note 0+ {{}}
int read_wide(void) { return three.n < 4 && most.n < 4 && high[1].n < 4; }
