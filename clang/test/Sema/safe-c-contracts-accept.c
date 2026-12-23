// Contracts: _Pre, _Post and _Invariant let one visible check cover the
// accesses below it. Nothing is reported.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s
// expected-no-diagnostics

#include "Inputs/safe-c-contracts-libc-types.h"

typedef __SIZE_TYPE__ size_t;
typedef unsigned char uint8_t;

// _Pre: the body starts knowing it.
unsigned rd32(const uint8_t *__counted_by(n) p, size_t n, size_t off)
    _Pre(off + 4 <= n) {
  return p[off] + p[off + 1] + p[off + 2] + p[off + 3];
}

// Callers prove it with their arguments for the parameters.
unsigned header(const uint8_t *__counted_by(n) p, size_t n) {
  if (n < 8)
    return 0;
  return rd32(p, n, 0) + rd32(p, n, 4);
}
// The check that cannot wrap: 'off + 4 > n' could (see the reject test).
unsigned at(const uint8_t *__counted_by(n) p, size_t n, size_t off) {
  if (n < 4 || off > n - 4)
    return 0;
  return rd32(p, n, off);
}
unsigned words(const uint8_t *__counted_by(n) p, size_t n) {
  unsigned s = 0;
  if (n < 4)
    return 0;
  for (size_t i = 0; i <= n - 4; i += 4)
    s += rd32(p, n, i);
  return s;
}

// Several _Pre all hold; a caller's own _Pre proves a callee's.
int pick(const int *__counted_by(n) v, int n, int i, int j) _Pre(0 <= i)
    _Pre(i < n) _Pre(0 <= j && j < n) {
  return v[i] + v[j];
}
int pick_first(const int *__counted_by(n) v, int n) _Pre(n > 0) {
  return pick(v, n, 0, n - 1);
}

// A redeclaration repeats the contract, or leaves it out.
int get(const int *__counted_by(n) v, int n, int i) _Pre(0 <= i && i < n);
int get(const int *__counted_by(n) v, int n, int i) _Pre(0 <= i && i < n);
int get(const int *__counted_by(n) v, int n, int i);
int get(const int *__counted_by(n) v, int n, int i) { return v[i]; }
int use_get(const int *__counted_by(n) v, int n) {
  return n > 2 ? get(v, n, 2) : 0;
}

// _Post: proven at every return, known to callers of the result.
size_t last_word(const char *__counted_by(n) s, size_t n) _Pre(n > 0)
    _Post(return < n) {
  size_t i = n - 1;
  while (i > 0 && s[i] == ' ')
    i--;
  if (i == 0)
    return 0;
  return i;
}
char last(const char *__counted_by(n) s, size_t n) {
  if (n == 0)
    return 0;
  size_t k = last_word(s, n);
  return s[k] + s[last_word(s, n)];
}
// The fact is about the argument's value at the call, kept after the
// variable changes.
char last_then(const char *__counted_by(n) s, size_t n) {
  if (n == 0)
    return 0;
  size_t m = n;
  size_t k = last_word(s, m);
  m = 0;
  return s[k];
}

// A signed result with an error value.
int find(const char *__counted_by(n) s, int n, char c) _Pre(n >= 0)
    _Post(return < n) _Post(return >= -1) {
  for (int i = 0; i < n; i++)
    if (s[i] == c)
      return i;
  return -1;
}
char found(const char *__counted_by(n) s, int n) {
  if (n < 0)
    return 0;
  int k = find(s, n, 'x');
  if (k < 0)
    return 0;
  return s[k];
}

// _Invariant: every write keeps it, every struct is known to satisfy it.
struct ring {
  unsigned char buf[64];
  size_t pos;
  size_t len;
} _Invariant(pos < 64 && len <= 64);

unsigned char ring_peek(const struct ring *r) { return r->buf[r->pos]; }
unsigned char ring_by_value(struct ring r) { return r.buf[r.pos]; }
void ring_step(struct ring *r) {
  if (r->pos + 1 < 64)
    r->pos++;
  else
    r->pos = 0;
  r->buf[r->pos] = 0;
}
void ring_set(struct ring *r, size_t at) {
  if (at >= 64)
    return;
  r->pos = at;
  r->len = 64;
  if (r->len > 0)
    r->len -= 1;
}
// Invariant facts survive a call; local facts beyond them do not need to.
void ring_after_call(struct ring *r) {
  ring_step(r);
  r->buf[r->pos] = 1;
}
// Initialization: listed fields, the rest zero.
struct ring ring_new(void) {
  struct ring r = {.pos = 3, .len = 10};
  struct ring z = {0};
  r.buf[r.pos] = z.buf[z.pos];
  return r;
}
_Thread_local struct ring rings[4];
static _Thread_local struct ring one = {.pos = 1};
int ring_static(void) {
  static _Thread_local struct ring s;
  return ring_peek(&s) + ring_peek(&one) + ring_peek(&rings[3]);
}
// Zeroed memory satisfies this invariant.
void ring_zero(void) {
  struct ring rs[2] = {0};
  memset(rs, 0, sizeof rs);
  ring_step(&rs[1]);
}
struct ring *_Nullable ring_alloc(void) {
  return calloc(1, sizeof(struct ring));
}

// A field that is the count of another.
struct span {
  int *__counted_by(n) p;
  int n;
  int at;
} _Invariant(0 <= at && at < n);
int span_get(const struct span *s) { return s->p[s->at]; }
void span_next(struct span *s) {
  if (s->at + 1 < s->n)
    s->at++;
}

// Library results: read returns at most its count.
char first_read(void) {
  char buf[16];
  ssize_t r = read(0, buf, sizeof buf);
  if (r <= 0)
    return 0;
  return buf[r - 1];
}
char term(const char *__counted_by(n) s, size_t n) {
  size_t k = strnlen(s, n);
  if (k >= n)
    return 0;
  return s[k];
}

// Inside __unsafe the caller is trusted.
int trusted(const int *__counted_by(n) v, int n, int i) {
  int r;
  __unsafe { r = get(v, n, i); }
  return r;
}
