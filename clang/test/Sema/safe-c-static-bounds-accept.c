// In functions marked __bounds_proven: accesses the compiler proves in bounds,
// one group per source of the proof. Nothing is reported.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s
// expected-no-diagnostics

#include "Inputs/safe-c-static-bounds-libc-types.h"

typedef __SIZE_TYPE__ size_t;
int isalpha(int);
void *__sized_by(n) fill(void *__sized_by(n) dst, int c, size_t n);

// A constant index into a local array.
__bounds_proven int constant(void) {
  int a[10] = {0};
  a[9] = 1;
  return a[0];
}

// A canonical for loop.
__bounds_proven int for_loop(void) {
  int a[10] = {0}, s = 0;
  for (int i = 0; i < 10; i++)
    s += a[i];
  for (size_t i = 0; i < sizeof a / sizeof a[0]; ++i)
    s += a[i];
  return s;
}

// A guard that returns early.
__bounds_proven int early_return(int i) {
  int a[10] = {0};
  if (i < 0 || i >= 10)
    return -1;
  return a[i];
}

// A guard with '&&'.
__bounds_proven int and_guard(int i) {
  int a[10] = {0};
  if (i >= 0 && i < 10)
    return a[i];
  return 0;
}

// '%', '&' and a cast to unsigned char bound the index.
__bounds_proven int remainder_and_mask(unsigned x, int c) {
  int a[10] = {0}, b[16] = {0}, t[256] = {0};
  return a[x % 10] + b[x & 15] + t[(unsigned char)c];
}

// Division of a bounded index.
__bounds_proven int halves(int i) {
  int a[10] = {0};
  if (i >= 0 && i <= 19)
    return a[i / 2];
  return 0;
}

// A __counted_by parameter: its count is the bound.
__bounds_proven int counted(const int *__counted_by(n) p, size_t n) {
  int s = 0;
  for (size_t k = 0; k < n; ++k)
    s += p[k];
  return s;
}

// A __counted_by field read through a pointer.
struct buf {
  size_t len;
  char *__counted_by(len) data;
};
__bounds_proven int field(struct buf *b, size_t i) {
  if (i < b->len)
    return b->data[i];
  return 0;
}

// A local pointer into an array, at a known offset.
__bounds_proven int local_pointer(int i) {
  int a[4] = {0};
  int *p = &a[1];
  p[2] = 1;
  if (i >= -1 && i < 3)
    return p[i];
  return *p;
}

// A row of a two-dimensional array.
__bounds_proven int matrix(int i) {
  int m[3][4] = {{0}};
  if (i >= 0 && i < 3)
    return m[i][3];
  return 0;
}

// A case label is a fact.
__bounds_proven int cases(int i) {
  int a[4] = {0};
  switch (i) {
  case 3:
    return a[i];
  }
  return 0;
}

// A loop with two conditions.
__bounds_proven int two_conditions(size_t n) {
  char b[8] = {0};
  size_t k = 0;
  while (k < n && k < sizeof b) {
    b[k] = 1;
    k++;
  }
  return b[0];
}

// A variable-length array holds the elements its size said when declared.
__bounds_proven int vla(unsigned n) {
  if (n == 0 || n > 64)
    return 0;
  int a[n];
  for (unsigned i = 0; i < n; i++)
    a[i] = i;
  return a[n - 1];
}

// A flexible array member counted by a field.
struct flex {
  unsigned n;
  int d[] __counted_by(n);
};
__bounds_proven int flexible(struct flex *p) { return p->n ? p->d[0] : 0; }

// A size passed with a buffer, checked first.
__bounds_proven int sized(void) {
  char d[16];
  fill(d, 0, sizeof d);
  return d[3];
}

// A ctype argument converted to unsigned char.
__bounds_proven int classify(int c) { return isalpha((unsigned char)c); }


// A string literal passed where an unannotated header's 'const char *' is
// taken as a terminated string (printf's format on glibc): the literal holds
// its terminator, so no search.
__bounds_proven int literal(void) { return printf("%d\n", 1); }

// A struct passed by value: 's.p' and its count 's.len' are bound through an
// opaque copy of 's', and the guard on 's.len' still proves the index.
struct _View sv { const char *__counted_by(len) p; size_t len; };
__bounds_proven char by_value(struct sv s, size_t i) {
  if (i < s.len)
    return s.p[i];
  return 0;
}
__bounds_proven size_t by_value_loop(struct sv s, char c) {
  size_t i = 0;
  while (i < s.len && s.p[i] != c)
    i++;
  return i;
}

// An array passed with a count it holds: the pointer difference behind the
// count check is a constant number of bytes.
int sum_n(const int *__counted_by(n) v, size_t n);
int sum3(const int *__counted_by(3) v);
__bounds_proven int array_argument(void) {
  int a[3] = {1, 2, 3};
  return sum_n(a, 3) + sum_n(a, 2) + sum3(a);
}

// Three values: 'cap - len' and 's.len - from' are derived variables, so the
// guard on one and the bounds of the other meet (G1, G10).
__bounds_proven void tail_fill(char *__counted_by(cap) p, size_t cap, size_t len, size_t n) {
  if (len > cap || n > cap - len)
    return;
  libc_fill(p + len, 0, n);
}
__bounds_proven struct sv tail(struct sv s, size_t from) {
  if (from > s.len)
    return s;
  struct sv r = {s.p + from, s.len - from};
  return r;
}
__bounds_proven int two_before_end(int argc, const int *__counted_by(argc) argv, int i) {
  if (i < 0 || argc - i != 2)
    return 0;
  return argv[i] + argv[i + 1];
}

// A __single pointer made wide holds one element (G3).
struct handle { int fd; };
struct handle *_Nullable open_handle(void);
int handle_fd(struct handle *h);
__bounds_proven int use_handle(void) {
  struct handle *_Nullable h = open_handle();
  if (!h)
    return -1;
  return handle_fd(h) + h[0].fd;
}

// calloc(n, size) returns null or n * size bytes: the product cannot wrap
// (G6).
__bounds_proven int first_of(size_t n) {
  int *_Nullable p = calloc(n, sizeof(int));
  if (!p || n == 0)
    return 0;
  int x = p[0] + p[n - 1];
  free(p);
  return x;
}

// A field's facts last across calls that cannot write it: strlen writes
// nothing.
struct tbuf { size_t cap; char *_Owned _Nullable __counted_by(cap) p; size_t len; };
__bounds_proven void buf_put(struct tbuf *b, const char *__null_terminated s, char c) {
  if (!b->p || b->len >= b->cap)
    return;
  (void)strlen(s);
  b->p[b->len] = c;
}

// Copying into a fresh allocation leaves the old one's fields alone, and a
// sum of sizes that cannot wrap is the sum.
__bounds_proven int buf_grow(struct tbuf *b, size_t n) {
  if (n > 1000 || b->len > 1000)
    return 0;
  size_t cap = b->len + n + 16;
  char *_Owned _Nullable bigger = calloc(cap, 1);
  if (!bigger)
    return 0;
  if (b->p && b->len <= b->cap)
    memcpy(bigger, b->p, b->len);
  // Taking p sets cap to 0, so len is 0 until the new buffer is in.
  size_t len = b->len;
  b->len = 0;
  free(_Take(b->p));
  _Set(b->p, b->cap, bigger, cap);
  b->len = len;
  return 1;
}

// After a callee grew the buffer by exactly w bytes (checked), the old
// length plus w is the new one; a struct parameter's fields are out of any
// pointer's reach.
struct str2 { const char *__counted_by(len) p; size_t len; };
int buf_add(struct tbuf *b, const char *__counted_by(n) from, size_t n);
__bounds_proven int buf_splice(struct tbuf *b, size_t at, size_t n, struct str2 with) {
  if (at > b->len || n > b->len - at)
    return 0;
  size_t old = b->len, tail = old - at - n;
  if (!buf_add(b, with.p, with.len) || !b->p)
    return 0;
  if (b->len < old || b->len - old != with.len)
    return 0;
  if (b->len > b->cap)
    return 0;
  memmove(b->p + at + with.len, b->p + at + n, tail);
  // memmove stores bytes, which may change b->cap: check again.
  if (at > b->cap || with.len > b->cap - at)
    return 0;
  memcpy(b->p + at, with.p, with.len);
  b->len = old - n + with.len;
  return 1;
}

// getc returns an unsigned char's value or EOF.
__bounds_proven int next_is_space(FILE *f) {
  int c = getc(f);
  return isspace(c);
}

// A ?: keeps what holds of both arms: the smaller size fits both buffers.
__bounds_proven void min_copy(char *__counted_by(an) a, size_t an, const char *__counted_by(bn) b, size_t bn) {
  size_t n = an < bn ? an : bn;
  memcpy(a, b, n);
}

// A pointer ?: holds what both arms hold: 3 bytes here.
__bounds_proven char pick(int c, size_t k) {
  const char *s = c ? "ab" : "abc";
  return k < 3 ? s[k] : 0;
}

// A step past an element known not to be the terminator stays in the string,
// across stores to locals no pointer reaches.
__bounds_proven int count_flags(const char *__null_terminated a) {
  int seen[2] = {0, 0};
  if (*a != '-')
    return 0;
  int n = 0;
  for (const char *__null_terminated p = a + 1; *p; p++) {
    seen[*p == 'x'] = 1;
    n++;
  }
  return n + seen[0];
}

// strlen of a local string is the length its to-indexable bounds have.
__bounds_proven struct str2 whole(const char *__null_terminated a) {
  size_t n = strlen(a);
  struct str2 s = {__null_terminated_to_indexable(a), n};
  return s;
}

// snprintf ends what it writes with a terminator unless it fails; closing a
// FILE cannot write a byte array.
__bounds_proven int remove_tmp(const char *__null_terminated path, FILE *f) {
  char tmp[64];
  int n = snprintf(tmp, sizeof tmp, "%s.tmp", path);
  if (n < 0)
    return -1;
  fclose(f);
  return remove(tmp);
}

// A view whose last byte was checked to be 0 is a string.
__bounds_proven int remove_view(struct str2 z) {
  if (z.len > 0 && z.p[z.len - 1] == 0)
    return remove(z.p);
  return -1;
}

// '&a[i]' takes an address in what a points to, not a's own: a's bounds
// stay known.
struct pair2 { size_t at, len; };
void fill_pair(size_t i, struct pair2 *out);
__bounds_proven void fill_all(size_t n) {
  struct pair2 *_Nullable a = calloc(n, sizeof(struct pair2));
  if (!a)
    return;
  for (size_t i = 0; i < n; i++)
    fill_pair(i, &a[i]);
  free(a);
}

// *at, read through a local pointer, keeps what a check showed.
__bounds_proven char at_index(struct str2 s, const size_t *at) {
  return *at < s.len ? s.p[*at] : 0;
}


// A check that stops the program teaches the same as one that returns:
// exit, abort, a trap, and assert in the form Darwin expands it to
// (the condition inside __builtin_expect).
void exit(int);
void abort(void);
_Noreturn void assert_rtn(void);
__bounds_proven int guard_exit(const int *__counted_by(n) a, size_t n, size_t i) {
  if (i >= n) exit(1);
  return a[i];
}
__bounds_proven int guard_abort(const int *__counted_by(n) a, size_t n, size_t i) {
  if (i >= n) abort();
  return a[i];
}
__bounds_proven int guard_trap(const int *__counted_by(n) a, size_t n, size_t i) {
  if (i >= n) __builtin_trap();
  return a[i];
}
__bounds_proven int guard_assert(const int *__counted_by(n) a, size_t n, size_t i) {
  (__builtin_expect(!(i < n), 0) ? assert_rtn() : (void)0);
  return a[i];
}
// Each side of '||' shows the character is not the terminator, so both paths
// into the body do.
__bounds_proven int skip_newlines(const char *s) {
  while (*s == '\r' || *s == '\n')
    s++;
  return *s;
}

// 'off + 7' cannot wrap: it is at most n, through 'n - off'.
__bounds_proven int sum_below_length(const int *__counted_by(n) p, size_t n, size_t off) {
  if (off > n || n - off < 8)
    return -1;
  return p[off + 7];
}

// A call's result is passed on with the count it was asked for. The result is
// computed once, so the check of it against its own bounds is of one value.
struct Sess { unsigned char st[16]; size_t n; };
const unsigned char *__counted_by(len) view(const void *_Nullable p, size_t len);
void take(const unsigned char *__counted_by(len) p, size_t len);
void take32(const unsigned char p[32]);
void take_st(unsigned char st[16], const unsigned char *__counted_by(len) p, size_t len);
__bounds_proven void result_same_count(const void *p, size_t n) { take(view(p, n), n); }
__bounds_proven void result_constant_count(const void *p) { take(view(p, 32), 32); }
__bounds_proven void result_to_array(const void *p) { take32(view(p, 32)); }
__bounds_proven void result_smaller_count(const void *p, size_t n) {
  if (n < 4)
    return;
  take(view(p, n), 4);
}
__bounds_proven void result_empty(void) { take(view(0, 0), 0); }
// The address of an array field of fixed size reads the pointer only, so a
// call in another argument does not change it.
__bounds_proven void array_field_beside_call(struct Sess *s, const void *p, size_t n) {
  take_st(s->st, view(p, n), n);
}
