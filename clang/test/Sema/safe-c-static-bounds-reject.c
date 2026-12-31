// In a function marked __bounds_proven, each kind of access the compiler
// cannot prove in bounds is an error that says which check to write, and
// nothing is inserted for it. The same functions unmarked compile as they
// always did, with run-time checks.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -triple aarch64-linux-gnu -isystem %S/Inputs -verify %s
// RUN: sed 's/__bounds_proven//' %s > %t.c
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety \
// RUN:   -fnullability-safety -fnullability-default=nonnull -include safec.h \
// RUN:   -triple aarch64-linux-gnu -I %S -isystem %S/Inputs %t.c

typedef __SIZE_TYPE__ size_t;
int isalpha(int);
void takes_one(int *p);
void takes_counted(int *__counted_by(n) p, int n);
int index_of(void);

// First: after any Safe C error, bounds-safety builds no count-assignment checks
// (nor errors) for the rest of the file.
struct counted {
  int len;
  int *__counted_by(len) items;
};
__bounds_proven void count_assignment(struct counted *c, int *__counted_by(n) p, int n) {
  c->items = p; // expected-error {{Safe C cannot prove the pointer assigned here holds as many elements as its count says}} \
                   expected-note {{assign a count the pointer is known to hold}}
  c->len = n + 1;
}

__bounds_proven int param_index(int i) {
  int a[10] = {0};
  return a[i]; // expected-error {{Safe C cannot prove '0 <= i && i < 10' for 'a[i]' ('a' holds 10 elements)}} \
                  expected-note {{'i' is a parameter: have every caller prove it with '_Pre(0 <= i && i < 10)' after the parameter list, or check it here, for example: if (i < 0 || i >= 10) return -1;}}
}

__bounds_proven int upper_only(void) {
  int a[10] = {0};
  for (int i = 0; i <= 10; i++)
    a[i] = 1; // expected-error {{Safe C cannot prove 'i < 10' for 'a[i]'}} \
                 expected-note {{check it first, for example: if (i >= 10) return -1;}}
  return a[0];
}

__bounds_proven int after_loop(void) {
  int a[10] = {0};
  int i;
  for (i = 0; i < 10; i++)
    a[i] = i;
  return a[i]; // expected-error {{Safe C cannot prove 'i < 10' for 'a[i]'}} \
                  expected-note {{check it}}
}

__bounds_proven int unsigned_wrap(void) {
  int a[10] = {0};
  unsigned i = 0;
  i--;
  return a[i]; // expected-error {{Safe C cannot prove 'i < 10'}} expected-note {{check it}}
}

__bounds_proven int negative_remainder(int x) {
  int a[10] = {0};
  return a[x % 10]; // expected-error {{Safe C cannot prove 'x % 10 >= 0'}} expected-note {{check it}}
}

__bounds_proven int narrow_wrap(void) {
  int a[128] = {0};
  signed char c = 127;
  c++;
  return a[c]; // expected-error {{for 'a[c]'}} expected-note {{check it}}
}

struct buf {
  size_t len;
  char *__counted_by(len) data;
};
void touch(struct buf *b);
__bounds_proven int call_kills(struct buf *b, size_t i) {
  if (i < b->len) {
    touch(b);
    return b->data[i]; // expected-error {{Safe C cannot prove 'i < b->len' for 'b->data[i]' ('b->data' holds 'b->len' elements)}} \
                          expected-note {{'i' is a parameter}}
  }
  return 0;
}

__bounds_proven int deref(int i) {
  int a[4] = {0};
  int *p = a;
  p += i;
  return *p; // expected-error {{Safe C cannot prove '*p' is in bounds: 'p' may point outside its bounds here}} \
                expected-note {{index the object from its start}}
}

__bounds_proven int past_end(void) {
  int a[4] = {0};
  int *p = a;
  p++;
  return p[3]; // expected-error {{Safe C cannot prove 'p[3]' is in bounds}} expected-note {{index the object from its start}}
}

struct pair {
  int a, b;
};
__bounds_proven int member(void) {
  struct pair two[2] = {{0}};
  struct pair *p = two;
  p += index_of();
  return p->b; // expected-error {{Safe C cannot prove 'p->b' is in bounds}} expected-note {{index the object from its start}}
}

__bounds_proven void to_single(void) {
  int a[4] = {0};
  takes_one(&a[index_of()]); // expected-error {{Safe C cannot prove '&a[index_of()]' points to a whole element, as a pointer without bounds must: '&a[index_of()]' may point outside its bounds here}} \
                                expected-note {{index the object from its start}}
}

__bounds_proven void counted_argument(void) {
  int a[4] = {0};
  takes_counted(a, index_of()); // expected-error {{Safe C cannot prove the buffer passed to 'takes_counted' holds as much as the size or count passed with it}} \
                                   expected-note {{compare the size or count with the buffer's before the call}}
  int five = 5;
  takes_counted(a, five); // expected-error {{Safe C cannot prove the buffer passed to 'takes_counted' holds as much as the size or count passed with it}} \
                            expected-note {{compare the size or count with the buffer's before the call}}
}

__bounds_proven int ctype(int c) {
  return isalpha(c); // expected-error {{Safe C cannot prove the argument of 'isalpha' is EOF or an unsigned char's value (-1 to 255)}} \
                        expected-note {{pass '(unsigned char)c', or check that it is between -1 and 255 first}}
}

#include "Inputs/safe-c-static-bounds-libc-types.h"
__bounds_proven int libc_size(size_t n) {
  char d[16];
  libc_fill(d, 0, n); // expected-error {{Safe C cannot prove the buffer passed to the C library function 'libc_fill' holds as much as the size or count passed with it}} \
                         expected-note {{compare}}
  return d[0];
}

// In __unsafe code an access that is not proven keeps its run-time check.
__bounds_proven __unsafe int unsafe_index(int i) {
  int a[10] = {0};
  return a[i];
}

struct flex {
  unsigned n;
  int d[] __counted_by(n);
};
__bounds_proven int flexible(struct flex *p) {
  return p->d[0]; // expected-error {{Safe C cannot prove '0 < p->n' for 'p->d[0]' ('p->d' holds 'p->n' elements)}} \
                     expected-note {{check it first}}
}

__bounds_proven int vla(unsigned n) {
  if (n == 0 || n > 64)
    return 0;
  int a[n];
  return a[n]; // expected-error {{Safe C cannot prove 'n < n' for 'a[n]' ('a' holds 'n' elements)}} \
                  expected-note {{'n' is a parameter}}
}

int *__bidi_indexable somewhere(void);
__bounds_proven int unknown_bounds(void) {
  return *somewhere(); // expected-error {{Safe C cannot prove '*somewhere()' is in bounds: it does not know the bounds of 'somewhere()' here}} \
                          expected-note {{Safe C knows the bounds of arrays}}
}

// Near misses for derived variables: one past the end, and a guard whose
// derived variable moved (len++) or died (len = m) before the access.
__bounds_proven void tail_fill_past(char *__counted_by(cap) p, size_t cap, size_t len, size_t n) {
  if (len > cap || n > cap - len)
    return;
  libc_fill(p + len + 1, 0, n); // expected-error {{Safe C cannot prove the buffer passed to the C library function 'libc_fill' holds as much as the size or count passed with it}} \
                                   expected-note {{compare the size or count with the buffer's before the call}}
}
__bounds_proven void tail_fill_moved(char *__counted_by(cap) p, size_t cap, size_t len, size_t n) {
  if (len > cap || n > cap - len)
    return;
  len++;
  libc_fill(p + len, 0, n); // expected-error {{Safe C cannot prove the buffer passed to the C library function 'libc_fill' holds as much as the size or count passed with it}} \
                                   expected-note {{compare the size or count with the buffer's before the call}}
}
__bounds_proven void tail_fill_killed(char *__counted_by(cap) p, size_t cap, size_t len, size_t n, size_t m) {
  if (len > cap || n > cap - len || m < len)
    return;
  len = m;
  libc_fill(p + len, 0, n); // expected-error {{Safe C cannot prove the buffer passed to the C library function 'libc_fill' holds as much as the size or count passed with it}} \
                                   expected-note {{compare the size or count with the buffer's before the call}}
}
struct sv2 { const char *__counted_by(len) p; size_t len; };
__bounds_proven struct sv2 tail_one_more(struct sv2 s, size_t from) {
  if (from > s.len)
    return s;
  struct sv2 r = {s.p + from, s.len - from + 1}; // expected-error {{Safe C cannot prove the pointer assigned here holds as many elements as its count says}} \
                                                    expected-note {{assign a count}}
  return r;
}
__bounds_proven int at_end(int argc, const int *__counted_by(argc) argv, int i) {
  if (i < 0 || argc - i != 0)
    return 0;
  return argv[i]; // expected-error {{Safe C cannot prove 'i < argc' for 'argv[i]' ('argv' holds 'argc' elements)}} \
                     expected-note {{check it}}
}
// A __single pointer made wide holds one element, not two.
struct handle { int fd; };
struct handle *_Nullable open_handle(void);
__bounds_proven int second_handle(int n) {
  struct handle *_Nullable h = open_handle();
  if (!h || n != 1)
    return -1;
  struct handle *q = h;
  q += n;
  return q->fd; // expected-error {{Safe C cannot prove 'q->fd' is in bounds}} expected-note {{}}
}

// calloc's n elements end before p[n].
__bounds_proven int past_calloc(size_t n) {
  int *_Nullable p = calloc(n, sizeof(int));
  if (!p)
    return 0;
  int x = p[n]; // expected-error {{Safe C cannot prove 'p[n]' is in bounds}} expected-note {{}}
  free(p);
  return x;
}

// Any call may write a field reached through a pointer.
struct tbuf { size_t cap; char *_Owned _Nullable __counted_by(cap) p; size_t len; };
void touch_tbuf(struct tbuf *b);
__bounds_proven void buf_put_after_call(struct tbuf *b, char c) {
  if (!b->p || b->len >= b->cap)
    return;
  touch_tbuf(b);
  b->p[b->len] = c; // expected-error {{Safe C cannot prove 'b->len < b->cap' for 'b->p[b->len]'}} expected-note {{}} expected-error {{dereference of nullable pointer}} expected-note {{add a null check}}
}

// A size_t store may write a size_t field.
struct cbox { size_t n; int a[4]; };
__bounds_proven void count_store(struct cbox *c, size_t *out) {
  if (c->n >= 4)
    return;
  memset(out, 0, sizeof *out);
  c->a[c->n] = 1; // expected-error {{Safe C cannot prove 'c->n < 4' for 'c->a[c->n]'}} expected-note {{}}
}

// x * 1000 < 500 says nothing when the product may wrap.
__bounds_proven char scaled_wrap(const char *__counted_by(4) buf, size_t x) {
  if (x <= (__SIZE_MAX__ >> 4) && x * 1000 < 500)
    return buf[x]; // expected-error {{Safe C cannot prove 'x < 4' for 'buf[x]'}} expected-note {{}}
  return 0;
}

// One past getc's range.
__bounds_proven int next_plus_is_space(FILE *f, int k) {
  int c = getc(f);
  if (k != 1)
    return 0;
  return isspace(c + k); // expected-error {{Safe C cannot prove the argument of 'isspace' is EOF or an unsigned char's value (-1 to 255)}} expected-note {{}}
}

// The larger size fits only one of them.
__bounds_proven void max_copy(char *__counted_by(an) a, size_t an, const char *__counted_by(bn) b, size_t bn) {
  size_t n = an < bn ? bn : an;
  memcpy(a, b, n); // expected-error 2 {{Safe C cannot prove the buffer passed to the C library function 'memcpy' holds as much as the size or count passed with it}} expected-note 2 {{}}
}

// "ab" holds 3 bytes, not 4.
__bounds_proven char pick_past(int c, size_t k) {
  const char *s = c ? "ab" : "abc";
  return k < 4 ? s[k] : 0; // expected-error {{Safe C cannot prove 's[k]' is in bounds}} expected-note {{}}
}

// The element may be the terminator: c may be 0.
__bounds_proven const char *__null_terminated skip_if(const char *__null_terminated a, char c) {
  if (*a != c)
    return a;
  return a + 1; // expected-error {{Safe C cannot prove 'a + 1' does not step past the terminator}}
}

// One side of '||' lets the element be the terminator.
__bounds_proven const char *__null_terminated skip_or_zero(const char *__null_terminated a) {
  if (*a == '\r' || *a == 0)
    return a + 1; // expected-error {{Safe C cannot prove 'a + 1' does not step past the terminator}}
  return a;
}
__bounds_proven const char *__null_terminated skip_or_flag(const char *__null_terminated a, int k) {
  if (k || *a == 'x')
    return a + 1; // expected-error {{Safe C cannot prove 'a + 1' does not step past the terminator}}
  return a;
}

// A call may have written the terminator there.
void rewrite(void);
__bounds_proven const char *__null_terminated skip_after_call(const char *__null_terminated a) {
  if (!*a)
    return a;
  rewrite();
  return a + 1; // expected-error {{Safe C cannot prove 'a + 1' does not step past the terminator}}
}

// The array is reachable through a pointer (it is passed below), so a store
// to it may write the string.
void use_seen(int *__counted_by(2) s);
__bounds_proven int count_flags_escaped(const char *__null_terminated a, size_t k) {
  int seen[2] = {0, 0};
  int n = 0;
  for (const char *__null_terminated p = a; *p; p++) { // expected-error {{Safe C cannot prove 'p++' does not step past the terminator}}
    if (k < 2)
      seen[k] = 1;
    n++;
  }
  use_seen(seen);
  return n;
}

// A call between may have shortened the string.
struct str3 { const char *__counted_by(len) p; size_t len; };
__bounds_proven struct str3 whole_after_call(const char *__null_terminated a) {
  size_t n = strlen(a);
  rewrite();
  struct str3 s = {__null_terminated_to_indexable(a), n}; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return s;
}

// A failed snprintf promises nothing.
__bounds_proven int remove_unchecked(const char *__null_terminated path) {
  char tmp[64];
  (void)snprintf(tmp, sizeof tmp, "%s.tmp", path);
  return remove(tmp); // expected-error {{Safe C cannot prove a terminator lies within the pointer's bounds}}
}

// A store to the array may overwrite the terminator.
__bounds_proven int remove_after_store(const char *__null_terminated path, size_t k) {
  char tmp[64];
  int n = snprintf(tmp, sizeof tmp, "%s.tmp", path);
  if (n < 0 || k >= sizeof tmp)
    return -1;
  tmp[k] = 'x';
  return remove(tmp); // expected-error {{Safe C cannot prove a terminator lies within the pointer's bounds}}
}

// A call after the check may have written the byte.
__bounds_proven int remove_view_after_call(struct str3 z) {
  if (z.len > 1 && z.p[z.len - 1] == 0) {
    rewrite();
    return remove(z.p); // expected-error {{Safe C cannot prove a terminator lies within the pointer's bounds}}
  }
  return -1;
}

// One past the end.
struct pair2 { size_t at, len; };
void fill_pair(size_t i, struct pair2 *out);
__bounds_proven void fill_all_past(size_t n) {
  struct pair2 *_Nullable a = calloc(n, sizeof(struct pair2));
  if (!a)
    return;
  for (size_t i = 0; i <= n; i++)
    fill_pair(i, &a[i]); // expected-error {{Safe C cannot prove '&a[i]' points to a whole element}} expected-note {{}}
  free(a);
}

// A store through another pointer may have changed *at.
__bounds_proven char at_index_after_store(struct str3 s, const size_t *at, size_t *other) {
  if (*at >= s.len)
    return 0;
  *other = 100;
  return s.p[*at]; // expected-error {{Safe C cannot prove '*at < s.len' for 's.p[*at]'}} expected-note {{}}
}

// p points to x: a write to x is a write to *p.
__bounds_proven int through_local(const int *__counted_by(4) a, int v) {
  int x = 0;
  int *p = &x;
  if (*p >= 4 || *p < 0)
    return 0;
  x = v;
  return a[*p]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

// A 4-byte store through a cast pointer (which needs '__unsafe') changes part of an 8-byte field.
struct wide_len { size_t len; };
__bounds_proven char punned_store(struct wide_len *v, const char *__counted_by(10) buf) {
  if (v->len >= 10)
    return 0;
  int *ip;
  __unsafe { ip = (int *)&v->len; }
  ip[1] = 1;
  return buf[v->len]; // expected-error {{Safe C cannot prove 'v->len < 10' for 'buf[v->len]'}} expected-note {{}}
}


// __builtin_expect passes its first argument through and nothing more: an
// assert whose condition is the wrong way round proves nothing.
_Noreturn void assert_rtn(void);
__bounds_proven int guard_assert_wrong(const int *__counted_by(n) a, size_t n, size_t i) {
  (__builtin_expect(!(i >= n), 0) ? assert_rtn() : (void)0);
  return a[i]; // expected-error {{Safe C cannot prove 'i < n' for 'a[i]'}} \
                  expected-note {{have every caller prove it with '_Pre(i < n)'}}
}

typedef __PTRDIFF_TYPE__ ptrdiff_t;
// A size_t above PTRDIFF_MAX becomes a negative ptrdiff_t.
__bounds_proven int wide_cast(const int *__counted_by(4) p, size_t x) {
  ptrdiff_t s = (ptrdiff_t)x;
  if (s >= 4)
    return -1;
  return p[s]; // expected-error {{cannot prove '0 <= s && s < 4'}} expected-note 0+ {{}}
}
__bounds_proven int wide_cast_below(const int *__counted_by(4) p, size_t x, size_t y) {
  if (x > y || (ptrdiff_t)x >= 4)
    return -1;
  return p[x]; // expected-error {{cannot prove 'x < 4'}} expected-note 0+ {{}}
}

// A value too low for the narrower type wraps to a large one: an upper bound
// on the wide value is not enough.
__bounds_proven int wide_int128(const int *__counted_by(8) p, __int128 x) {
  if (x > 5)
    return 0;
  long y = (long)x;
  if (y < 0)
    return 0;
  return p[y]; // expected-error {{cannot prove '0 <= y && y < 8'}} expected-note 0+ {{}}
}
__bounds_proven int wide_bitint(const int *__counted_by(8) p, _BitInt(100) x) {
  long y = 0;
  if (x > 5)
    return 0;
  y += x;
  if (y < 0)
    return 0;
  return p[y]; // expected-error {{cannot prove '0 <= y && y < 8'}} expected-note 0+ {{}}
}
__bounds_proven int wide_through_another(const int *__counted_by(8) p, __int128 x, long z) {
  if (x > z || z > 5)
    return 0;
  long y = x + 0;
  if (y < 0)
    return 0;
  return p[y]; // expected-error {{cannot prove '0 <= y && y < 8'}} expected-note 0+ {{}}
}
__bounds_proven int wide_both_ends(const int *__counted_by(8) p, __int128 x, unsigned __int128 u) {
  if (x < 0 || x > 5 || u > 5)
    return 0;
  return p[(long)x] + p[(long)u];
}

// Signed overflow wraps in Safe C: a sum that may overflow is any int.
__bounds_proven int wrap_sum(const int *__counted_by(n) a, int n, int i) {
  if (i < 0 || n <= 0)
    return 0;
  int j = i + 1;
  return j < n ? a[j] : 0; // expected-error {{cannot prove 'j >= 0'}} expected-note 0+ {{}}
}
__bounds_proven int wrap_twice(const int *__counted_by(n) a, int n, int i) {
  int j = i * 2;
  return i >= 0 && j < n ? a[j] : 0; // expected-error {{cannot prove 'j >= 0'}} expected-note 0+ {{}}
}
__bounds_proven int wrap_step(const int *__counted_by(n) a, int n, int i) {
  if (i < 0)
    return 0;
  i++;
  return i < n ? a[i] : 0; // expected-error {{cannot prove 'i >= 0'}} expected-note 0+ {{}}
}
// A null pointer's count may be negative, so 'n - i' may wrap.
__bounds_proven int wrap_null_count(const int *__counted_by(n) _Nullable a, int n, int i) {
  int t[4] = {0};
  if (i < 0 || n - i != 2 || n >= 4)
    return 0;
  return t[i]; // expected-error {{cannot prove 'i < 4'}} expected-note 0+ {{}}
}
__bounds_proven int not_null_count(const int *__counted_by(n) _Nullable a, int n, int i) {
  if (i < 0 || n - i != 2 || !a)
    return 0;
  return a[i];
}
// The value of 'i -= 1' is the new i, not one less.
__bounds_proven int compound_value(const int *__counted_by(n) a, int n, int i) {
  if (i < 1 || i > n)
    return 0;
  return a[(i -= 1) + 1]; // expected-error {{cannot prove '(i -= 1) + 1 < n'}} expected-note 0+ {{}}
}
__bounds_proven int compound_value_ok(const int *__counted_by(n) a, int n, int i) {
  if (i < 1 || i > n)
    return 0;
  return a[i -= 1];
}
int *_Owned _Nullable __counted_by_or_null(n) make_ints(unsigned n);
__bounds_proven void write_past(unsigned n, unsigned i) {
  int *_Owned _Nullable p = make_ints(n);
  if (!p)
    return;
  p[i] = 1; // expected-error {{Safe C cannot prove 'p[i]' is in bounds: it may be past the end of what 'p' points to}} expected-note {{index the object}}
  free(p);
}
__bounds_proven void write_before(int i) {
  int *_Owned _Nullable p = make_ints(4);
  if (!p)
    return;
  if (i < 4)
    p[i] = 1; // expected-error {{Safe C cannot prove 'p[i]' is in bounds: it may be before the start of what 'p' points to}} expected-note {{index the object}}
  p[i] = 1; // expected-error {{Safe C cannot prove 'p[i]' is in bounds: it may be before the start or past the end of what 'p' points to}} expected-note {{index the object}}
  free(p);
}
__bounds_proven int read_before(unsigned i) {
  int a[8] = {0};
  int *q = a - 1;
  if (i < 4)
    return q[i]; // expected-error {{Safe C cannot prove 'q[i]' is in bounds: it may be before the start of what 'q' points to}} expected-note {{index the object}}
  return 0;
}
__bounds_proven int read_past(size_t n, size_t i) {
  int *_Owned _Nullable p = make_ints(4);
  if (!p)
    return 0;
  int r = p[i]; // expected-error {{Safe C cannot prove 'p[i]' is in bounds: it may be past the end of what 'p' points to}} expected-note {{index the object}}
  free(p);
  return r;
}
