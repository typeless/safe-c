// Contracts the prover cannot prove, and annotations Safe C refuses. Any
// other error stops the prover, so the second run holds the ones Sema reports.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s -DSEMA

#include "Inputs/safe-c-contracts-libc-types.h"

typedef __SIZE_TYPE__ size_t;
typedef unsigned char uint8_t;

unsigned rd32(const uint8_t *__counted_by(n) p, size_t n, size_t off)
    _Pre(off + 4 <= n) { // expected-note 0+ {{the '_Pre' is here}}
  return p[off] + p[off + 3];
}

struct ring {
  unsigned char buf[64];
  size_t pos;
  size_t len;
} _Invariant(pos < 64 && len <= 64); // expected-note 0+ {{the invariant is written here}}

struct one {
  int lo;
  int hi;
} _Invariant(lo < hi); // expected-note 0+ {{the invariant is written here}}

#ifndef SEMA
unsigned no_check(const uint8_t *__counted_by(n) p, size_t n, size_t off) {
  return rd32(p, n, off); // expected-error {{Safe C cannot prove 'off + 4 <= n', which 'rd32' requires of every caller}} expected-note {{check it before the call, for example: if (n < 4 || off > n - 4) return -1;}}
}
// The C check wraps for off near SIZE_MAX, so it proves nothing.
unsigned wraps(const uint8_t *__counted_by(n) p, size_t n, size_t off) {
  if (off + 4 > n)
    return 0;
  return rd32(p, n, off); // expected-error {{Safe C cannot prove 'off + 4 <= n', which 'rd32' requires of every caller}} expected-note {{check it before the call}}
}
// Substitution: the caller's values for the parameters.
unsigned shifted(const uint8_t *__counted_by(n) p, size_t n, size_t off) {
  if (n < 4 || off > n - 4)
    return 0;
  return rd32(p, n, off + 1); // expected-error {{Safe C cannot prove '(off + 1) + 4 <= n', which 'rd32' requires of every caller}} expected-note {{check it before the call}}
}

// _Post on every return.
int clamp(int v, int n) _Pre(n > 0) _Post(return < n) _Post(return >= 0) { // expected-note 2 {{the function promises it here}}
  if (v < 0)
    return 0;
  if (v >= n)
    return n; // expected-error {{Safe C cannot prove 'n < n' at this return from 'clamp'}} expected-note {{return here only after a check}}
  return v - 1; // expected-error {{Safe C cannot prove '(v - 1) >= 0' at this return from 'clamp'}} expected-note {{return here only after a check}}
}
int moves(int n) _Post(return <= n) {
  n = n + 1; // expected-error {{'n' is named in the _Post of 'moves', a promise about the value the caller passed, so the body may not assign it}}
  return n;
}
int falls(int n) _Post(return <= n) {
  if (n > 0)
    return 0;
} // expected-error {{'falls' can reach the end of its body without a return}} expected-error {{non-void function does not return a value in all control paths}}

// Callers know the _Post and nothing more.
size_t below(size_t n) _Post(return <= n);
char too_far(const char *__counted_by(n) s, size_t n) {
  size_t k = below(n);
  return s[k]; // expected-error {{Safe C cannot prove 'k < n'}} expected-note {{}}
}

// Invariant writes of every kind.
void w_assign(struct ring *r, size_t at) {
  r->pos = at; // expected-error {{Safe C cannot prove 'at < 64' after this write to 'r->pos', as the invariant of 'struct ring' requires}} expected-note {{check the new value first}}
}
void w_compound(struct ring *r) {
  r->len += 1; // expected-error {{Safe C cannot prove '(r->len + 1) <= 64' after this write to 'r->len'}} expected-note {{check the new value first}}
}
void w_inc(struct ring *r) {
  r->pos++; // expected-error {{Safe C cannot prove '(r->pos + 1) < 64' after this write to 'r->pos'}} expected-note {{check the new value first}}
}
void w_dec(struct ring *r) {
  --r->pos; // expected-error {{Safe C cannot prove '(r->pos - 1) < 64' after this write to 'r->pos'}} expected-note {{check the new value first}}
}
void w_array(struct ring *__counted_by(2) rs) {
  rs[1].pos = 64; // expected-error {{Safe C cannot prove '64 < 64' after this write to 'rs[1].pos'}} expected-note {{check the new value first}}
}
void w_init(void) {
  struct ring a = {.pos = 64};  // expected-error {{Safe C cannot prove '64 < 64' for this initializer of 'struct ring', as its invariant requires}}
  struct ring b = {{0}, 1, 65}; // expected-error {{Safe C cannot prove '65 <= 64' for this initializer of 'struct ring'}}
  struct one z = {0};           // expected-error {{Safe C cannot prove '0 < 0' for this initializer of 'struct one'}}
  struct one o = {.hi = 1};
  (void)a; (void)b; (void)z; (void)o;
}
// The invariant holds after a call; a local fact about the struct does not.
void opaque(struct ring *r);
unsigned char after_call(struct ring *r) {
  if (r->pos + 1 >= 64)
    return 0;
  opaque(r);
  return r->buf[r->pos + 1]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

// Library facts: snprintf's result says nothing about the buffer.
char after_snprintf(void) {
  char buf[8];
  int k = snprintf(buf, sizeof buf, "%d", 12345678);
  if (k < 0)
    return 0;
  return buf[k]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
// read can return -1.
char read_neg(void) {
  char buf[16];
  ssize_t r = read(0, buf, sizeof buf);
  return buf[r]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
// A function that is not the C library's gets no library fact.
size_t strnlen2(const char *__counted_by(n) s, size_t n);
char not_libc(const char *__counted_by(n) s, size_t n) {
  size_t k = strnlen2(s, n);
  if (k == n)
    return 0;
  return s[k]; // expected-error {{Safe C cannot prove 'k < n'}} expected-note {{have 'strnlen2' promise a bound}}
}

// Suggestions in the core prover's errors.
int idx(const int *__counted_by(n) v, int n, int i) {
  return v[i]; // expected-error {{Safe C cannot prove}} expected-note {{'i' is a parameter}}
}
struct cur {
  int *__counted_by(len) p;
  int len;
  int pos;
};
int at_pos(struct cur *c) {
  return c->p[c->pos]; // expected-error {{Safe C cannot prove}} expected-note {{with '_Invariant(0 <= pos && pos < len)' after its closing brace}}
}
int pick(void);
int at_call(const int *__counted_by(n) v, int n) {
  int k = pick();
  return v[k]; // expected-error {{Safe C cannot prove}} expected-note {{have 'pick' promise a bound}}
}

#else
// Only direct calls prove a _Pre.
unsigned (*fp)(const uint8_t *__counted_by(n), size_t n, size_t) = rd32; // expected-error {{this function has a _Pre, which a call through the converted pointer would not prove}}

int main(int argc, char **argv) _Pre(argc > 0); // expected-error {{'main' cannot have a '_Pre': the system calls it without proving the condition}}

// Conditions.
int g;
int bad1(int a, int b) _Pre(a * b < 10);       // expected-error {{'a * b' cannot be in a '_Pre'}}
int bad2(int a) _Pre(a < g);                   // expected-error {{'g' cannot be in a '_Pre'}}
int bad3(int a, int b, int c) _Pre(a + b < c); // expected-error {{each comparison in a '_Pre' may relate at most two parameters}}
int bad4(int a) _Pre(a < 1 || a > 5);          // expected-error {{cannot be in a '_Pre'}}
int bad5(int *p) _Pre(p != 0);                 // expected-error {{'p' is not an integer}}
int bad6(int a) _Pre(1 < 2);                   // expected-error {{this comparison names no parameter}}
int *bad7(int n) _Post(return < n);            // expected-error {{'return' in a _Post names the result of 'bad7', which is not an integer}}
int bad8(int a) _Pre(return < a);              // expected-error {{expected expression}}
struct bf {
  int a : 4;
  int b;
} _Invariant(a < b); // expected-error {{'a' cannot be in an '_Invariant': it is a bit-field}}

// A constant product, quotient, shift or bit operation counts as its value.
struct sized { int n; } _Invariant(0 <= n && n < 2 * 4 + (16 >> 2) - 8 / 2); // expected-note {{the invariant is written here}}
struct scaled { int n, m; } _Invariant(0 <= n && n < 2 * m); // expected-error {{'2 * m' cannot be in an '_Invariant'}}
struct divided { int n; } _Invariant(0 <= n && n < 8 / 0); // expected-error {{'8 / 0' cannot be in an '_Invariant'}} expected-warning 0+ {{division by zero}}
int sized_make(void) {
  struct sized s = {7}, t = {8}; // expected-error {{Safe C cannot prove '8 < 2 * 4 + (16 >> 2) - 8 / 2' for this initializer}}
  return s.n + t.n;
}

// Redeclarations.
int r1(int i, int n) _Pre(i < n); // expected-note {{previous declaration is here}}
int r1(int i, int n) _Pre(i <= n); // expected-error {{conflicting types for 'r1'}}
int r2(int i, int n);
int r2(int i, int n) _Pre(i < n);
int r3(int i, int n);
int r3_use(int i) { return r3(0, 1); }
int r3(int i, int n) _Pre(i < n);  // expected-error {{'r3' gets a contract after it is used or defined}}

// Every struct starts satisfying its invariant.
void w_uninit(void) {
  struct ring c; // expected-error {{'c' holds 'struct ring', which has an invariant}}
  struct ring d = {.pos = d.pos}; // expected-error {{'d' is read in its own initializer}} expected-error {{Safe C cannot prove 'd.pos < 64' for this initializer}}
  (void)c; (void)d;
}
_Thread_local struct one zero_global; // expected-error {{'struct one' starts as zero bytes here, which break its invariant 'lo < hi'}}
struct one *_Nullable zero_heap(void) {
  return calloc(1, sizeof(struct one)); // expected-error {{'struct one' starts as zero bytes here}}
}
void zero_set(struct one *__counted_by(1) o) {
  memset(o, 0, sizeof *o); // expected-error {{'struct one' starts as zero bytes here}}
}
// Its bytes change only through checked writes.
size_t *w_addr(struct ring *r) { return &r->pos; } // expected-error {{the address of 'pos' would let it change}}
void w_bytes(struct ring *__counted_by(1) r) {
  memset(r, 1, sizeof *r); // expected-error {{}} expected-note {{'struct ring' has an invariant}}
}
union holds {
  struct one o; // expected-error {{'o' holds 'struct one', which has an invariant, so it cannot be in a union}}
  int i;
};

// _Terminated names a pointer to bytes.
int wide_terminated(int *__counted_by(n) b, size_t n) _Pre(_Terminated(b)); // expected-error {{_Terminated takes a parameter or 'return' that points to bytes}} \
    // expected-error {{'_Terminated(b)' cannot be in a '_Pre': it compares integer parameters and constants, added or subtracted, joined by '&&'}}
static _Thread_local char shared_text[16];
int global_terminated(void) _Post(_Terminated(shared_text)) { // expected-error {{'shared_text' cannot be in a '_Post'}}
  shared_text[15] = 0;
  return 0; // expected-error {{Safe C cannot prove '_Terminated(0)' at this return}}
}
#endif
