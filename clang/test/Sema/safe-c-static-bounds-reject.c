// Static bounds (the default under -fsafe-c): each kind of access the compiler
// cannot prove in bounds is an error that says which check to write, and
// nothing is inserted for it. -fsafe-c-bounds=runtime checks them at run time.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -triple aarch64-linux-gnu -isystem %S/Inputs -verify %s
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=runtime -fbounds-safety \
// RUN:   -fnullability-safety -fnullability-default=nonnull -include safec.h \
// RUN:   -triple aarch64-linux-gnu -isystem %S/Inputs %s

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
void count_assignment(struct counted *c, int *__counted_by(n) p, int n) {
  c->items = p; // expected-error {{Safe C cannot prove the pointer assigned here holds as many elements as its count says}} \
                   expected-note {{assign a count the pointer is known to hold}}
  c->len = n + 1;
}

int param_index(int i) {
  int a[10] = {0};
  return a[i]; // expected-error {{Safe C cannot prove '0 <= i && i < 10' for 'a[i]' ('a' holds 10 elements)}} \
                  expected-note {{'i' is a parameter: check it in this function, for example: if (i < 0 || i >= 10) return -1; or have the caller pass '&a[i]' instead of 'a' and 'i'}}
}

int upper_only(void) {
  int a[10] = {0};
  for (int i = 0; i <= 10; i++)
    a[i] = 1; // expected-error {{Safe C cannot prove 'i < 10' for 'a[i]'}} \
                 expected-note {{check it before the access, for example: if (i >= 10) return -1;}}
  return a[0];
}

int after_loop(void) {
  int a[10] = {0};
  int i;
  for (i = 0; i < 10; i++)
    a[i] = i;
  return a[i]; // expected-error {{Safe C cannot prove 'i < 10' for 'a[i]'}} \
                  expected-note {{check it}}
}

int unsigned_wrap(void) {
  int a[10] = {0};
  unsigned i = 0;
  i--;
  return a[i]; // expected-error {{Safe C cannot prove 'i < 10'}} expected-note {{check it}}
}

int negative_remainder(int x) {
  int a[10] = {0};
  return a[x % 10]; // expected-error {{Safe C cannot prove 'x % 10 >= 0'}} expected-note {{check it}}
}

int shift_past_end(int n) {
  int a[16] = {0};
  if (n < 0 || n > 4)
    return 0;
  return a[1 << n]; // expected-error {{Safe C cannot prove '1 << n < 16'}} expected-note {{check it}}
}

int shift_count_unbounded_below(int n) {
  int a[16] = {0};
  if (n > 3)
    return 0;
  return a[1 << n]; // expected-error {{for 'a[1 << n]'}} expected-note {{check it}}
}

int shift_into_sign_bit(int n) {
  int a[16] = {0};
  if (n < 0 || n > 31)
    return 0;
  return a[(1 << n) >> 28]; // expected-error {{for 'a[(1 << n) >> 28]'}} expected-note {{check it}}
}

int narrow_wrap(void) {
  int a[128] = {0};
  signed char c = 127;
  c++;
  return a[c]; // expected-error {{for 'a[c]'}} expected-note {{check it}}
}

long long_below_size(size_t n, long i) {
  int a[4] = {0};
  if (i >= 0 && (size_t)i < n) {
    long j = i + 1;
    if (j < 4)
      return a[j]; // expected-error {{for 'a[j]'}} expected-note {{check it}}
  }
  return 0;
}
long long_from_size(size_t x) {
  int a[4] = {0};
  long j = (long)x;
  if (j < 4)
    return a[j]; // expected-error {{for 'a[j]'}} expected-note {{check it}}
  return 0;
}
int long_wrap(long i) {
  int a[4] = {0};
  if (i <= 3) {
    long j = i - 1;
    if (j >= 0)
      return a[j]; // expected-error {{for 'a[j]'}} expected-note {{check it}}
  }
  return 0;
}
struct long_len { long len; } _Invariant(len <= 3); // expected-note {{the invariant is written here}}
long long_field_wrap(struct long_len *p) {
  p->len--; // expected-error {{after this write}} expected-note {{check the new value first}}
  return p->len;
}
int signed_wrap(int i) {
  int a[4] = {0};
  if (i >= 2) {
    int j = i + 1;
    if (j < 4)
      return a[j]; // expected-error {{for 'a[j]'}} expected-note {{check it}}
  }
  return 0;
}

struct buf {
  size_t len;
  char *__counted_by(len) data;
};
void touch(struct buf *b);
int call_kills(struct buf *b, size_t i) {
  if (i < b->len) {
    touch(b);
    return b->data[i]; // expected-error {{Safe C cannot prove 'i < b->len' for 'b->data[i]' ('b->data' holds 'b->len' elements)}} \
                          expected-note {{'i' is a parameter}}
  }
  return 0;
}

size_t shrink(struct buf *b);
int call_in_condition_kills(struct buf *b, size_t i) {
  if (i < b->len && shrink(b) > 0)
    return b->data[i]; // expected-error {{Safe C cannot prove 'i < b->len' for 'b->data[i]' ('b->data' holds 'b->len' elements)}} \
                          expected-note {{'i' is a parameter}}
  return 0;
}

int call_in_nested_condition_kills(struct buf *b, size_t i, int k) {
  if ((i < b->len && shrink(b) > 0) && k)
    return b->data[i]; // expected-error {{Safe C cannot prove 'i < b->len' for 'b->data[i]' ('b->data' holds 'b->len' elements)}} \
                          expected-note {{'i' is a parameter}}
  return 0;
}

int call_in_negated_condition_kills(struct buf *b, size_t i) {
  if (!(i >= b->len || shrink(b) == 0))
    return b->data[i]; // expected-error {{Safe C cannot prove 'i < b->len' for 'b->data[i]' ('b->data' holds 'b->len' elements)}} \
                          expected-note {{'i' is a parameter}}
  return 0;
}

int deref(int i) {
  int a[4] = {0};
  int *p = a;
  p += i;
  return *p; // expected-error {{Safe C cannot prove '*p' is in bounds: 'p' may point outside its bounds here}} \
                expected-note {{index the object from its start}}
}

int past_end(void) {
  int a[4] = {0};
  int *p = a;
  p++;
  return p[3]; // expected-error {{Safe C cannot prove 'p[3]' is in bounds}} expected-note {{index the object from its start}}
}

struct pair {
  int a, b;
};
int member(void) {
  struct pair two[2] = {{0}};
  struct pair *p = two;
  p += index_of();
  return p->b; // expected-error {{Safe C cannot prove 'p->b' is in bounds}} expected-note {{index the object from its start}}
}

void to_single(void) {
  int a[4] = {0};
  takes_one(&a[index_of()]); // expected-error {{Safe C cannot prove '&a[index_of()]' points to a whole element, as a pointer without bounds must: '&a[index_of()]' may point outside its bounds here}} \
                                expected-note {{index the object from its start}}
}

void counted_argument(void) {
  int a[4] = {0};
  takes_counted(a, index_of()); // expected-error {{Safe C cannot prove the buffer passed to 'takes_counted' holds as much as the size or count passed with it}} \
                                   expected-note {{compare the size or count with the buffer's before the call}}
  int five = 5;
  takes_counted(a, five); // expected-error {{Safe C cannot prove the buffer passed to 'takes_counted' holds as much as the size or count passed with it}} \
                            expected-note {{compare the size or count with the buffer's before the call}}
}

int ctype(int c) {
  return isalpha(c); // expected-error {{Safe C cannot prove the argument of 'isalpha' is EOF or an unsigned char's value (-1 to 255)}} \
                        expected-note {{pass '(unsigned char)c', or check that it is between -1 and 255 first}}
}

#include "Inputs/safe-c-static-bounds-libc-types.h"
int libc_size(size_t n) {
  char d[16];
  libc_fill(d, 0, n); // expected-error {{Safe C cannot prove the buffer passed to the C library function 'libc_fill' holds as much as the size or count passed with it}} \
                         expected-note {{compare}}
  return d[0];
}

// In __unsafe code an access that is not proven keeps its run-time check.
__unsafe int unsafe_index(int i) {
  int a[10] = {0};
  return a[i];
}

struct flex {
  unsigned n;
  int d[] __counted_by(n);
};
int flexible(struct flex *p) {
  return p->d[0]; // expected-error {{Safe C cannot prove '0 < p->n' for 'p->d[0]' ('p->d' holds 'p->n' elements)}} \
                     expected-note {{check it before the access}}
}

int vla(unsigned n) {
  if (n == 0 || n > 64)
    return 0;
  int a[n];
  return a[n]; // expected-error {{Safe C cannot prove 'n < n' for 'a[n]' ('a' holds 'n' elements)}} \
                  expected-note {{'n' is a parameter}}
}

int *__bidi_indexable somewhere(void);
int unknown_bounds(void) {
  return *somewhere(); // expected-error {{Safe C cannot prove '*somewhere()' is in bounds: it does not know the bounds of 'somewhere()' here}} \
                          expected-note {{Safe C knows the bounds of arrays}}
}

// Near misses for derived variables: one past the end, and a guard whose
// derived variable moved (len++) or died (len = m) before the access.
void tail_fill_past(char *__counted_by(cap) p, size_t cap, size_t len, size_t n) {
  if (len > cap || n > cap - len)
    return;
  libc_fill(p + len + 1, 0, n); // expected-error {{Safe C cannot prove the buffer passed to the C library function 'libc_fill' holds as much as the size or count passed with it}} \
                                   expected-note {{compare the size or count with the buffer's before the call}}
}
void tail_fill_moved(char *__counted_by(cap) p, size_t cap, size_t len, size_t n) {
  if (len > cap || n > cap - len)
    return;
  len++;
  libc_fill(p + len, 0, n); // expected-error {{Safe C cannot prove the buffer passed to the C library function 'libc_fill' holds as much as the size or count passed with it}} \
                                   expected-note {{compare the size or count with the buffer's before the call}}
}
void tail_fill_killed(char *__counted_by(cap) p, size_t cap, size_t len, size_t n, size_t m) {
  if (len > cap || n > cap - len || m < len)
    return;
  len = m;
  libc_fill(p + len, 0, n); // expected-error {{Safe C cannot prove the buffer passed to the C library function 'libc_fill' holds as much as the size or count passed with it}} \
                                   expected-note {{compare the size or count with the buffer's before the call}}
}
struct sv2 { const char *__counted_by(len) p; size_t len; };
struct sv2 tail_one_more(struct sv2 s, size_t from) {
  if (from > s.len)
    return s;
  struct sv2 r = {s.p + from, s.len - from + 1}; // expected-error {{Safe C cannot prove the pointer assigned here holds as many elements as its count says}} \
                                                    expected-note {{assign a count}}
  return r;
}
int at_end(int argc, const int *__counted_by(argc) argv, int i) {
  if (i < 0 || argc - i != 0)
    return 0;
  return argv[i]; // expected-error {{Safe C cannot prove 'i < argc' for 'argv[i]' ('argv' holds 'argc' elements)}} \
                     expected-note {{check it}}
}
struct grow2 { size_t cap, len; } _Invariant(len <= cap); // expected-note {{the invariant is written here}}
void shrink_cap(struct grow2 *v) {
  if (v->len > 1000)
    return;
  size_t cap = v->len / 2 + 8;
  v->cap = cap; // expected-error {{Safe C cannot prove 'v->len <= cap' after this write to 'v->cap', as the invariant of 'struct grow2' requires}} \
                   expected-note {{}}
}

// A do-while runs len + 1 times: one read past the room the test leaves.
struct cursor2 { const unsigned char *__counted_by(cap) buf; size_t cap, pos; } _Invariant(pos <= cap); // expected-note {{the invariant is written here}}
unsigned sum_one_past_room(struct cursor2 *c, size_t len) {
  unsigned sum = 0;
  if (c->cap - c->pos < len)
    return 0;
  do
    sum += c->buf[c->pos++]; // expected-error {{after this write to 'c->pos'}} expected-note {{check the new value}}
  while (len--);
  return sum;
}

// A __single pointer made wide holds one element, not two.
struct handle { int fd; };
struct handle *_Nullable open_handle(void);
int second_handle(int n) {
  struct handle *_Nullable h = open_handle();
  if (!h || n != 1)
    return -1;
  struct handle *q = h;
  q += n;
  return q->fd; // expected-error {{Safe C cannot prove 'q->fd' is in bounds}} expected-note {{}}
}

// calloc's n elements end before p[n].
int past_calloc(size_t n) {
  int *_Nullable p = calloc(n, sizeof(int));
  if (!p)
    return 0;
  int x = p[n]; // expected-error {{Safe C cannot prove 'p[n]' is in bounds}} expected-note {{}}
  free(p);
  return x;
}

// Any call may write a field reached through a pointer.
struct tbuf { size_t cap; char *_Owned _Nullable __counted_by(cap) p; size_t len; } _Invariant(len <= cap); // expected-note {{the invariant is written here}}
void touch_tbuf(struct tbuf *b);
void buf_put_after_call(struct tbuf *b, char c) {
  if (!b->p || b->len >= b->cap)
    return;
  touch_tbuf(b);
  if (!b->p)
    return;
  b->p[b->len] = c; // expected-error {{Safe C cannot prove 'b->len < b->cap' for 'b->p[b->len]'}} expected-note {{}}
}

// A size_t store may write a size_t field of a struct with no invariant.
struct cbox { size_t n; int a[4]; };
void count_store(struct cbox *c, size_t *out) {
  if (c->n >= 4)
    return;
  memset(out, 0, sizeof *out);
  c->a[c->n] = 1; // expected-error {{Safe C cannot prove 'c->n < 4' for 'c->a[c->n]'}} expected-note {{}}
}

// The grown length is old + w, so old - n + w + 1 may pass the capacity.
int buf_add(struct tbuf *b, const char *__counted_by(n) from, size_t n);
int buf_splice_one_more(struct tbuf *b, size_t n, const char *__counted_by(w) with, size_t w) {
  if (n > b->len)
    return 0;
  size_t old = b->len;
  if (!buf_add(b, with, w))
    return 0;
  if (b->len < old || b->len - old != w)
    return 0;
  b->len = old - n + w + 1; // expected-error {{after this write to 'b->len'}} expected-note {{}}
  return 1;
}

// x * 1000 < 500 says nothing when the product may wrap.
char scaled_wrap(const char *__counted_by(4) buf, size_t x) {
  if (x <= (__SIZE_MAX__ >> 4) && x * 1000 < 500)
    return buf[x]; // expected-error {{Safe C cannot prove 'x < 4' for 'buf[x]'}} expected-note {{}}
  return 0;
}

// One past getc's range.
int next_plus_is_space(FILE *f, int k) {
  int c = getc(f);
  if (k != 1)
    return 0;
  return isspace(c + k); // expected-error {{Safe C cannot prove the argument of 'isspace' is EOF or an unsigned char's value (-1 to 255)}} expected-note {{}}
}

// The larger size fits only one of them.
void max_copy(char *__counted_by(an) a, size_t an, const char *__counted_by(bn) b, size_t bn) {
  size_t n = an < bn ? bn : an;
  memcpy(a, b, n); // expected-error 2 {{Safe C cannot prove the buffer passed to the C library function 'memcpy' holds as much as the size or count passed with it}} expected-note 2 {{}}
}

// "ab" holds 3 bytes, not 4.
char pick_past(int c, size_t k) {
  const char *s = c ? "ab" : "abc";
  return k < 4 ? s[k] : 0; // expected-error {{Safe C cannot prove 's[k]' is in bounds}} expected-note {{}}
}

// The element may be the terminator: c may be 0.
const char *__null_terminated skip_if(const char *__null_terminated a, char c) {
  if (*a != c)
    return a;
  return a + 1; // expected-error {{Safe C cannot prove 'a + 1' does not step past the terminator}}
}

// A call may have written the terminator there.
void rewrite(void);
const char *__null_terminated skip_after_call(const char *__null_terminated a) {
  if (!*a)
    return a;
  rewrite();
  return a + 1; // expected-error {{Safe C cannot prove 'a + 1' does not step past the terminator}}
}

// The array is reachable through a pointer (it is passed below), so a store
// to it may write the string.
void use_seen(int *__counted_by(2) s);
int count_flags_escaped(const char *__null_terminated a, size_t k) {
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
struct str3 whole_after_call(const char *__null_terminated a) {
  size_t n = strlen(a);
  rewrite();
  struct str3 s = {__null_terminated_to_indexable(a), n}; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return s;
}

// A failed snprintf promises nothing.
int remove_unchecked(const char *__null_terminated path) {
  char tmp[64];
  (void)snprintf(tmp, sizeof tmp, "%s.tmp", path);
  return remove(tmp); // expected-error {{Safe C cannot prove a terminator lies within the pointer's bounds}}
}

// A store to the array may overwrite the terminator.
int remove_after_store(const char *__null_terminated path, size_t k) {
  char tmp[64];
  int n = snprintf(tmp, sizeof tmp, "%s.tmp", path);
  if (n < 0 || k >= sizeof tmp)
    return -1;
  tmp[k] = 'x';
  return remove(tmp); // expected-error {{Safe C cannot prove a terminator lies within the pointer's bounds}}
}

// A call after the check may have written the byte.
int remove_view_after_call(struct str3 z) {
  if (z.len > 1 && z.p[z.len - 1] == 0) {
    rewrite();
    return remove(z.p); // expected-error {{Safe C cannot prove a terminator lies within the pointer's bounds}}
  }
  return -1;
}

// One past the end.
struct pair2 { size_t at, len; };
void fill_pair(size_t i, struct pair2 *out);
void fill_all_past(size_t n) {
  struct pair2 *_Nullable a = calloc(n, sizeof(struct pair2));
  if (!a)
    return;
  for (size_t i = 0; i <= n; i++)
    fill_pair(i, &a[i]); // expected-error {{Safe C cannot prove '&a[i]' points to a whole element}} expected-note {{}}
  free(a);
}

// A store through another pointer may have changed *at.
char at_index_after_store(struct str3 s, const size_t *at, size_t *other) {
  if (*at >= s.len)
    return 0;
  *other = 100;
  return s.p[*at]; // expected-error {{Safe C cannot prove '*at < s.len' for 's.p[*at]'}} expected-note {{}}
}

// p points to x: a write to x is a write to *p.
int through_local(const int *__counted_by(4) a, int v) {
  int x = 0;
  int *p = &x;
  if (*p >= 4 || *p < 0)
    return 0;
  x = v;
  return a[*p]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

// A 4-byte store through a cast pointer changes part of an 8-byte field.
struct wide_len { size_t len; };
char punned_store(struct wide_len *v, const char *__counted_by(10) buf) {
  if (v->len >= 10)
    return 0;
  int *ip = (int *)&v->len;
  ip[1] = 1;
  return buf[v->len]; // expected-error {{Safe C cannot prove 'v->len < 10' for 'buf[v->len]'}} expected-note {{}}
}

// _Take sets cap to 0 while len may be above it.
struct tv { size_t cap; char *_Owned _Nullable __counted_by(cap) p; size_t len; } _Invariant(len <= cap); // expected-note 2 {{the invariant is written here}}
char tv_take_then_read(struct tv *v, const char *__counted_by(10) buf) {
  free(_Take(v->p)); // expected-error {{Safe C cannot prove 'v->len <= 0' after this write to 'v->cap', as the invariant of 'struct tv' requires}} \
                        expected-note {{taking 'v->p' sets 'v->cap' to 0; set 'v->len = 0;' first}}
  if (v->cap < 10)
    return buf[v->cap - v->len];
  return 0;
}

// _Set writes the count too: len may be above n.
void tv_set(struct tv *v, char *_Owned __counted_by(n) q, size_t n) {
  if (v->p) {
    free(q);
    return;
  }
  _Set(v->p, v->cap, q, n); // expected-error {{after this write to 'v->cap'}} expected-note {{}}
}

// A byte other than zero stored in the buffer may overwrite its terminator.
int scan_after_overwrite(const char *__counted_by(n) src, size_t n, size_t k) {
  char buf[16];
  size_t i = 0;
  for (; i < 15 && i < n; i++)
    buf[i] = src[i];
  if (i >= 16)
    return 0;
  buf[i] = 0;
  if (k < 16)
    buf[k] = 'x';
  char *p = buf;
  while (*p) // expected-error {{Safe C cannot prove '*p' is in bounds: 'p' may point outside its bounds here}} \
             // expected-note {{index the object from its start ('v[i]') and check the index, as in 'if (i >= n) return -1;'}}
    p++;
  return 0;
}

// A call that receives the buffer may overwrite its terminator.
void scribble(char *__counted_by(n) b, size_t n);
int scan_after_call(const char *__counted_by(n) src, size_t n) {
  char buf[16];
  size_t i = 0;
  for (; i < 15 && i < n; i++)
    buf[i] = src[i];
  if (i >= 16)
    return 0;
  buf[i] = 0;
  scribble(buf, 16);
  char *p = buf;
  while (*p) // expected-error {{Safe C cannot prove '*p' is in bounds: 'p' may point outside its bounds here}} \
             // expected-note {{index the object from its start ('v[i]') and check the index, as in 'if (i >= n) return -1;'}}
    p++;
  return 0;
}

// _Terminated is checked at each return and at each call.
static char *__bidi_indexable step_past(char *__bidi_indexable s)
    _Pre(_Terminated(s)) _Post(_Terminated(return)) {
  return s + 1; // expected-error {{Safe C cannot prove '_Terminated(s + 1)' at this return from 'step_past'}}
}
int unterminated(char *__counted_by(n) b, size_t n) {
  return *step_past(b); // expected-error {{Safe C cannot prove '_Terminated(b)' for this call to 'step_past'}}
}

// A call may overwrite the terminator of a buffer it receives, whatever its
// body does.
static void put_x(char *__counted_by(n) b, size_t n) {
  if (n > 0)
    b[0] = 'x';
}
static void copy_x(char *__counted_by(n) b, size_t n) {
  if (n > 0)
    memcpy(b, "x", 1);
}
static void bump(char *__counted_by(n) b, size_t n) {
  if (n > 0)
    ++*b;
}
int scan_after_copy(void) {
  char buf[16] = "";
  copy_x(buf, sizeof buf);
  bump(buf, sizeof buf);
  char *p = buf;
  while (*p) // expected-error {{Safe C cannot prove '*p' is in bounds: 'p' may point outside its bounds here}} \
             // expected-note {{index the object from its start ('v[i]') and check the index, as in 'if (i >= n) return -1;'}}
    p++;
  return 0;
}
int scan_after_bump(void) {
  char buf[16] = "";
  bump(buf, sizeof buf);
  char *p = buf;
  while (*p) // expected-error {{Safe C cannot prove '*p' is in bounds: 'p' may point outside its bounds here}} \
             // expected-note {{index the object from its start ('v[i]') and check the index, as in 'if (i >= n) return -1;'}}
    p++;
  return 0;
}
int scan_after_put(void) {
  char buf[16] = "";
  put_x(buf, sizeof buf);
  char *p = buf;
  while (*p) // expected-error {{Safe C cannot prove '*p' is in bounds: 'p' may point outside its bounds here}} \
             // expected-note {{index the object from its start ('v[i]') and check the index, as in 'if (i >= n) return -1;'}}
    p++;
  return 0;
}

// A guarded post gives no fact where the result may be zero, and the callee
// proves it at each return.
int read_into(char *__counted_by(n) s, int n)
    _Post(return == 0 || _Terminated(s));
int overwrite(char *__counted_by(n) s, int n);
int take_name(const char *s _Noescape);
int read_unchecked(void) {
  char a[8];
  read_into(a, 8);
  return take_name(a); // expected-error {{Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time}}
}
int read_then_overwrite(void) {
  char a[8];
  if (read_into(a, 8) && overwrite(a, 8))
    return take_name(a); // expected-error {{Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time}}
  return 0;
}
int read_nothing(char *__counted_by(n) s, int n)
    _Post(return == 0 || _Terminated(s)) {
  return n; // expected-error {{Safe C cannot prove '_Terminated(s)' at this return from 'read_nothing'}}
}
int past_len(void) {
  char a[8] = "x";
  return a[strlen(a) + 1]; // expected-error {{Safe C cannot prove}} \
                           // expected-note {{check it before the access, for example: if (strlen(a) + 1 >= 8) return -1;}}
}

int fill_past_end(char *__counted_by(num) str, int num) _Pre(num >= 2) {
  int i = 0;
  while (i < num)
    str[i++] = 'a';
  str[i] = 0; // expected-error {{Safe C cannot prove 'i < num' for 'str[i]'}} \
              // expected-note {{check it before the access, for example: if (i >= num) return -1;}}
  return i;
}

size_t fill_without_room(char *__counted_by(num) str, int num) {
  size_t i = 0;
  while ((int)i < num - 1)
    str[i++] = 'a';
  str[i] = 0; // expected-error {{Safe C cannot prove 'i < num' for 'str[i]'}} \
              // expected-note {{check it before the access, for example: if (i >= num) return -1;}}
  return i;
}

void clear_do_while_or(int *__counted_by(n) a, int n) _Pre(n >= 10) {
  int j = 2;
  do {
    a[j] = 0; // expected-error {{Safe C cannot prove '0 <= j && j < n' for 'a[j]'}} \
              // expected-note {{check it before the access, for example: if (j < 0 || j >= n) return -1;}}
    j++;
  } while (j < n + 1 || j < 0);
}

void store_after_do_while_and(int *__counted_by(n) a, int n, int k)
    _Pre(n >= 10) {
  int j = 0;
  if (k > 9)
    return;
  do
    j++;
  while (j < 3 && k < 5);
  a[k - 5] = 1; // expected-error {{Safe C cannot prove '0 <= k - 5 && k - 5 < n' for 'a[k - 5]'}} \
                // expected-note {{check it before the access}}
}

void fill_do_while_and_step(void) {
  int a[10] = {0};
  int j = 0;
  do {
    a[j] = 1; // expected-error {{Safe C cannot prove}} \
              // expected-note {{check it before the access}}
    j++;
  } while (j < 10 && (j = j + 5, 1));
}

void store_unless_not_or(int *__counted_by(n) a, int n, int i) {
  if (i < 0)
    return;
  if (!(n > 100 || i < n))
    return;
  a[i] = 0; // expected-error {{Safe C cannot prove 'i < n' for 'a[i]'}} \
            // expected-note {{'i' is a parameter: check it in this function}}
}

void store_if_comma_or(int *__counted_by(n) a, int n, int i) {
  int z = 0;
  if (i < 0)
    return;
  if ((z = 1, n > 100 || i < n))
    a[i] = 0; // expected-error {{Safe C cannot prove 'i < n' for 'a[i]'}} \
              // expected-note {{'i' is a parameter: check it in this function}}
}

void fill_to_guarded_count_past(int b) {
  long a[4] = {0};
  int j = -1;
  if (b > 4)
    return;
  while (j++ < b)
    a[j] = 1; // expected-error {{Safe C cannot prove 'j < 4' for 'a[j]'}} \
              // expected-note {{check it before the access}}
}

void fill_after_post_step(int b) {
  long a[4] = {0};
  int j = -1;
  if (b > 2)
    return;
  while (j++ < b && (j = j + 2, 1))
    a[j] = 1; // expected-error {{Safe C cannot prove}} \
              // expected-note {{check it before the access}}
}

void fill_after_post_rewrite(int b) {
  long a[3] = {0};
  int j = -1, k;
  if (b > 2)
    return;
  while ((k = j++, j = k + 2, k < b))
    a[j] = 1; // expected-error {{Safe C cannot prove}} \
              // expected-note {{check it before the access}}
}

void store_read_before_write(void) {
  long a[4] = {0};
  int j = 7;
  a[j + (j = 0, 0)] = 1; // expected-warning {{unsequenced modification and access to 'j'}} \
                         // expected-error {{Safe C cannot prove}} \
                         // expected-note {{check it before the access}}
}

struct stale_holder {
  int i;
};

void store_field_read_before_write(struct stale_holder *h) {
  long a[4] = {0};
  h->i = 7;
  a[h->i + (h->i = 0, 0)] = 1; // expected-error {{Safe C cannot prove}} \
                               // expected-note {{check it before the access}}
}

void store_read_before_branch_write(int k) {
  long a[4] = {0};
  int j = 7;
  a[j + (k ? (j = 0) : (j = 0)) * 0] = 1; // expected-warning {{unsequenced modification and access to 'j'}} \
                                          // expected-error {{Safe C cannot prove}} \
                                          // expected-note {{check it before the access}}
}

void store_read_before_logical_write(int k) {
  long a[4] = {0};
  int j = 7;
  a[j + (k && (j = 0, 1) || (j = 0, 1))] = 1; // expected-warning {{unsequenced modification and access to 'j'}} \
                                              // expected-error {{Safe C cannot prove}} \
                                              // expected-note {{check it before the access}}
}

void store_field_read_before_branch_write(struct stale_holder *h, int k) {
  long a[4] = {0};
  h->i = 7;
  a[h->i + (k ? (h->i = 0) : (h->i = 0)) * 0] = 1; // expected-error {{Safe C cannot prove}} \
                                                   // expected-note {{check it before the access}}
}

void fill_post_before_write(void) {
  long a[4] = {0};
  int j = -1;
  while (j++ < (j = 7) - 5) { // expected-warning {{multiple unsequenced modifications to 'j'}}
    a[j] = 1; // expected-error {{Safe C cannot prove}} \
              // expected-note {{check it before the access}}
    break;
  }
}

void clear_post_past_end(int *__counted_by(n) a, int n) _Pre(n >= 10) {
  int j = -1;
  while (j++ < n)
    a[j] = 0; // expected-error {{Safe C cannot prove 'j < n' for 'a[j]'}} \
              // expected-note {{check it before the access, for example: if (j >= n) return -1;}}
}

int two_before_end_past(int argc, const int *__counted_by(argc) argv, int i) {
  if (i < 0 || argc - i != 2)
    return 0;
  return argv[i] + argv[i + 2]; // expected-error {{for 'argv[i + 2]'}} expected-note {{check it}}
}

void clear_array_past_end(size_t m) {
  unsigned char buf[512] = {0};
  if (m > 257)
    return;
  memset(&buf[m], 0, 256); // expected-error {{Safe C cannot prove the buffer passed to the C library function 'memset' holds as much as the size or count passed with it}} expected-note {{}}
}

void clear_array_unchecked(size_t m) {
  unsigned char buf[512] = {0};
  memset(buf + m, 0, 1); // expected-error {{the C library function 'memset'}} expected-note {{}}
}

struct window {
  unsigned char bytes[512];
};

void slide_window_one_more(struct window *w, unsigned m) {
  if (m > 256)
    return;
  memmove(w->bytes, &w->bytes[m], 513 - m); // expected-error 2 {{the C library function 'memmove'}} expected-note 2 {{}}
}

void clear_array_room_after_step(size_t m) {
  unsigned char buf[512] = {0};
  if (m > 256)
    return;
  size_t room = 512 - m;
  m++;
  memset(&buf[m], 0, room); // expected-error {{the C library function 'memset'}} expected-note {{}}
}

void clear_array_room_after_store(size_t m, size_t k) {
  unsigned char buf[512] = {0};
  if (m > 256 || k > 256)
    return;
  size_t room = 512 - m;
  m = k;
  memset(&buf[m], 0, room); // expected-error {{the C library function 'memset'}} expected-note {{}}
}

void clear_array_room_grown(size_t m) {
  unsigned char buf[512] = {0};
  if (m > 256)
    return;
  size_t room = 512 - m;
  room++;
  memset(&buf[m], 0, room); // expected-error {{the C library function 'memset'}} expected-note {{}}
}

void clear_array_room_copied(size_t m) {
  unsigned char buf[512] = {0};
  if (m > 256)
    return;
  size_t room = 512 - m;
  size_t left = room;
  m += 2;
  memset(&buf[m], 0, left); // expected-error {{the C library function 'memset'}} expected-note {{}}
}

void step_index(size_t *i);

void clear_array_room_after_call(size_t m) {
  unsigned char buf[512] = {0};
  if (m > 256)
    return;
  size_t room = 512 - m;
  step_index(&m);
  if (m > 256)
    return;
  memset(&buf[m], 0, room); // expected-error {{the C library function 'memset'}} expected-note {{}}
}

struct attached {
  int size;
  void *other;
};

int attached_past_one(struct attached *a) {
  const struct attached *_Nullable o = 0;
  __unsafe { o = __unsafe_forge_single(const struct attached *, a->other); }
  if (o == 0)
    return 0;
  return o[1].size; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int attached_as_char(struct attached *a) {
  const char *_Nullable c = 0;
  __unsafe { c = (const char *)__unsafe_forge_single(const struct attached *, a->other); }
  if (c == 0)
    return 0;
  return c[1]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

struct history {
  const unsigned char *bytes;
  unsigned size;
};

void copy_history_past_end(struct history *h, unsigned char *__counted_by(k) out,
                           unsigned k) {
  if (k > h->size)
    return;
  const unsigned char *all = 0;
  __unsafe { all = __unsafe_forge_bidi_indexable(const unsigned char *, h->bytes, h->size); }
  memmove(out, all + (h->size - k) + 1, k); // expected-error {{the C library function 'memmove'}} expected-note {{}}
}

int word_past_bytes(const int *words) {
  const int *w = 0;
  __unsafe { w = __unsafe_forge_bidi_indexable(const int *, words, 8); }
  return w[2]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int word_size_changed(const int *words, unsigned n) {
  const int *w = 0;
  __unsafe { w = __unsafe_forge_bidi_indexable(const int *, words, n); }
  n += 4;
  if (n < 8)
    return 0;
  return w[1]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int first_byte_unchecked(char *__bidi_indexable p) {
  return p[0]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int first_byte_upper_only(char *__bidi_indexable p) {
  if (p >= __builtin_get_pointer_upper_bound(p))
    return 0;
  return p[0]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int second_byte_checked_one(char *__bidi_indexable p) {
  if (p < __builtin_get_pointer_lower_bound(p) ||
      p >= __builtin_get_pointer_upper_bound(p))
    return 0;
  return p[1]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int byte_after_step(char *__bidi_indexable p) {
  if (p < __builtin_get_pointer_lower_bound(p) ||
      p >= __builtin_get_pointer_upper_bound(p))
    return 0;
  p++;
  return p[0]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int first_byte_other_bounds(char *__bidi_indexable p, char *__bidi_indexable q) {
  if (p < __builtin_get_pointer_lower_bound(q) ||
      p >= __builtin_get_pointer_upper_bound(q))
    return 0;
  return p[0]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int first_byte_not_end(char *__bidi_indexable p) {
  if (p != __builtin_get_pointer_upper_bound(p))
    return p[0]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

char step_past_start(const char *__bidi_indexable s) _Pre(_Terminated(s)) {
  if (s == __builtin_get_pointer_lower_bound(s))
    return 0;
  s++;
  return s[0]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

static const int steps[8] = {0, 1, 2, 1, 0, 4, 4, 4};

int step_unlikely_wrong_way(unsigned k) {
  if (__builtin_expect(k < 8, 0))
    return 0;
  return steps[k]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int step_compared_to_zero(unsigned k) {
  if (__builtin_expect((k < 8) == 0, 0))
    return steps[k]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

void put_three(unsigned char *__counted_by(n) d, int n) {
  if (n < 2)
    return;
  unsigned char *op = d;
  *op++ = 1;
  *op++ = 2;
  *op++ = 3; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

void put_token_after(unsigned char *__counted_by(n) d, int n) {
  if (n < 1)
    return;
  unsigned char *op = d;
  unsigned char *token = op++;
  *token = 1;
  *op = 2; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int back_past_start(const int *__counted_by(n) a, int n) {
  if (n < 2)
    return 0;
  const int *p = a;
  const int *q = p--;
  return *q + *p; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int walk_other_buffer(const unsigned char *__counted_by(n) a,
                      const unsigned char *__counted_by(n) b, int n) {
  const unsigned char *ip = a;
  const unsigned char *const iend = b + n;
  int s = 0;
  while (ip < iend)
    s += *ip++; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return s;
}

int walk_end_reassigned(const unsigned char *__counted_by(n) a,
                        const unsigned char *__counted_by(n) b, int n) {
  const unsigned char *ip = a;
  const unsigned char *iend = a + n;
  iend = b + n;
  int s = 0;
  while (ip < iend)
    s += *ip++; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return s;
}

int walk_joined_ends(const unsigned char *__counted_by(n) a,
                     const unsigned char *__counted_by(n) b, int n, int c) {
  const unsigned char *ip = a;
  const unsigned char *iend;
  if (c)
    iend = a + n;
  else
    iend = b + n;
  int s = 0;
  while (ip < iend)
    s += *ip++; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return s;
}

int walk_to_end_inclusive(const unsigned char *__counted_by(n) src, int n) {
  const unsigned char *ip = src;
  const unsigned char *const iend = src + n;
  if (ip <= iend)
    return *ip; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int walk_to_unguarded_limit(const unsigned char *__counted_by(n) src, int n) {
  const unsigned char *ip = src;
  const unsigned char *const lim = src + n - 4;
  int s = 0;
  while (ip < lim) {
    s += ip[3]; // expected-error {{Safe C cannot prove}} expected-note {{}}
    ip++;
  }
  return s;
}

int stored_index_wraps(const int *__counted_by(16) a, const int *__counted_by(16) b,
                       unsigned long i) {
  const int *q = a + i;
  const int *const e = a + 16;
  if (q >= a && q < e)
    return b[i]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int walk_by_distance_one_past(const unsigned char *__counted_by(n) src, int n) {
  const unsigned char *ip = src;
  const unsigned char *const iend = src + n;
  int s = 0;
  while (ip < iend) {
    if (iend - ip >= 1)
      s += ip[1]; // expected-error {{Safe C cannot prove}} expected-note {{}}
    ip++;
  }
  return s;
}

void clear_array_one_past(void) {
  int a[16];
  int *p = a;
  int *const e = a + 16;
  while (p <= e)
    *p++ = 0; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int walk_written_param(const unsigned char *__counted_by(n) src, int n,
                       const unsigned char *__counted_by(m) other, int m) {
  const unsigned char *const iend = src + n;
  src = other;
  n = m;
  const unsigned char *ip = src;
  int s = 0;
  while (ip < iend)
    s += *ip++; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return s;
}

int two_before_end_mirrored_past(int argc, const int *__counted_by(argc) argv,
                                 int i) {
  if (i < 0 || i - argc != -2)
    return 0;
  return argv[i + 2]; // expected-error {{for 'argv[i + 2]'}} expected-note {{check it}}
}

int last_byte_past_second_int(void) {
  int a[4] = {0};
  int *p = a + 3;
  unsigned char *c = (unsigned char *)p;
  return c[4]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

void clear_array_expected_past_end(void) {
  int a[16];
  int *p = a;
  int *const e = a + 17;
  while (__builtin_expect(p < e, 1))
    *p++ = 0; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

void step_by_flag_past(_Bool i) {
  char a[7] = {0};
  char *p = a;
  p = p + i;
  p[6] = 1; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

void step_by_index_past(int i, int n, char *__counted_by(n) b) {
  if (i < 0 || i > n)
    return;
  char *p = b;
  p += i;
  *p = 1; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

void step_back_by_index_past(unsigned i) {
  char a[8] = {0};
  if (i > 8)
    return;
  char *p = a + 7;
  p -= i;
  *p = 1; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

void step_from_offset_by_index_past(int i, int j, int n,
                                    char *__counted_by(n) b) {
  if (n < 4 || j < 0 || j > 4 || i < 0 || i >= n - 3)
    return;
  char *p = b + j;
  p += i;
  *p = 1; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int step_by_checked_room_at_end(const unsigned char *__counted_by(n) src,
                                int n, unsigned long ll) {
  const unsigned char *ip = src;
  const unsigned char *const iend = src + n;
  if ((unsigned long)(iend - ip) < ll)
    return -1;
  ip += ll;
  return *ip; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int step_by_room_plus_one(const unsigned char *__counted_by(n) src, int n,
                          unsigned long ll) {
  const unsigned char *ip = src;
  const unsigned char *const iend = src + n;
  if (ll < 1 || (unsigned long)(iend - ip) + 1 < ll)
    return -1;
  ip += ll;
  return ip[-1]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int high_nibble_of_short(unsigned short t) {
  int a[16] = {0};
  return a[t >> 4]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int top_five_bits(unsigned t) {
  int a[16] = {0};
  return a[t >> 27]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int shift_by_width(int x) {
  int a[1] = {0};
  if (x >= 0)
    return a[x >> 32]; // expected-warning {{shift count >= width of type}} expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int fill_runs_one_past(const unsigned char *__counted_by(n) src, int n,
                       unsigned char *__counted_by(m) dst, int m) {
  if (n < 1 || m < 1)
    return -1;
  const unsigned char *ip = src;
  const unsigned char *const iend = src + n;
  unsigned char *op = dst;
  unsigned char *const oend = dst + m;
  while (ip < iend) {
    unsigned long ml = (*ip++ & 15) + 4;
    if ((unsigned long)(oend - op) + 1 < ml)
      return -1;
    for (unsigned long k = 0; k < ml; k++)
      op[k] = 1; // expected-error {{Safe C cannot prove}} expected-note {{}}
    op += ml;
  }
  return 0;
}

void copy_with_slack_short(unsigned char *__counted_by(n) d, unsigned long n,
                     unsigned long len) _Pre(len + 64 <= n);

void room_less_short_margin(unsigned char *__counted_by(m) dst, int m, unsigned long ll) {
  unsigned char *op = dst;
  unsigned char *const oend = dst + m;
  if ((unsigned long)(oend - op) < 64)
    return;
  if (ll > (unsigned long)(oend - op) - 63)
    return;
  copy_with_slack_short(op, ll + 64, ll); // expected-error {{Safe C cannot prove the buffer}} expected-note {{}}
}

int read_tokens_past_margin(const unsigned char *__counted_by(n) src, int n) {
  const unsigned char *ip = src;
  const unsigned char *const iend = src + n;
  int sum = 0;
  if (iend - ip < 17)
    return -1;
  while (1) {
    sum += *ip++;
    if (iend - ip < 17)
      break;
    sum += ip[17]; // expected-error {{Safe C cannot prove}} expected-note {{}}
    ip += 1;
  }
  return sum;
}

int skip_runs_past_margin(const unsigned char *__counted_by(n) src, int n) {
  const unsigned char *ip = src;
  const unsigned char *const iend = src + n;
  int sum = 0;
  if (iend - ip < 17)
    return -1;
  while (1) {
    unsigned token = *ip++; // expected-error {{Safe C cannot prove}} expected-note {{}}
    if (iend - ip < 17)
      break;
    ip += token & 31;
  }
  return sum;
}

void fill_after_prefix_one_past(unsigned char *__counted_by(total) base, unsigned long total, unsigned long prefixSize, unsigned k) _Pre(prefixSize <= total) {
  unsigned char *op = base + prefixSize;
  unsigned char *const oend = base + total;
  if (oend - op < 64)
    return;
  while (1) {
    unsigned long ml = k & 255;
    op[64] = 0; // expected-error {{Safe C cannot prove}} expected-note {{}}
    if ((unsigned long)(oend - op) < 65 || ml > (unsigned long)(oend - op) - 65)
      break;
    op += ml;
  }
}

int read_match_either_bound_past(unsigned char *__counted_by(n) base, unsigned long n, unsigned long prefixSize, unsigned long offset, int mode) _Pre(prefixSize <= n) {
  unsigned char *op = base + prefixSize;
  const unsigned char *const lowPrefix = base;
  unsigned long reach = 0;
  if (mode == 1 && prefixSize >= 65535)
    reach = 65536;
  if (prefixSize == n)
    return 0;
  if (offset <= reach || offset <= (unsigned long)(op - lowPrefix))
    return (op - offset)[0]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int both_rooms_bitand_past(const unsigned char *__counted_by(n) ip, unsigned long n, unsigned char *__counted_by(m) op, unsigned long m) {
  if (__builtin_expect((((n > 16) & (m >= 32))) != 0, 1)) {
    op[31] = ip[17]; // expected-error {{Safe C cannot prove}} expected-note {{}}
    return 1;
  }
  return 0;
}

int either_room_bitor(const unsigned char *__counted_by(n) ip, unsigned long n, unsigned char *__counted_by(m) op, unsigned long m) {
  if ((n > 16) | (m >= 32))
    return ip[16]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int bitand_of_values(const unsigned char *__counted_by(n) ip, unsigned long n, unsigned long a) {
  if ((n > 16) & a)
    return ip[16];
  return 0;
}

int copy_runs_until_bitor_past(const unsigned char *__counted_by(n) src, int n, unsigned char *__counted_by(m) dst, int m) {
  const unsigned char *ip = src;
  const unsigned char *const iend = src + n;
  unsigned char *op = dst;
  unsigned char *const oend = dst + m;
  if ((iend - ip < 17) | (oend - op < 16))
    return 0;
  while (1) {
    unsigned t = *ip++;
    if ((iend - ip < 17) | (oend - op < 32))
      break;
    op[15] = ip[17]; // expected-error {{Safe C cannot prove}} expected-note {{}}
    ip += t & 15;
    op += t & 15;
  }
  return 0;
}

unsigned refine_rd4(const unsigned char *__counted_by(4) p);
unsigned refine_rd8(const unsigned char *__counted_by(8) p);
int refine_until_fixed_point(const unsigned char *__counted_by(n) src, unsigned long n, unsigned char *__counted_by(m) dst, unsigned long m) {
  const unsigned char *ip = src;
  const unsigned char *anchor = ip;
  const unsigned char *const iend = src + n;
  unsigned char *op = dst;
  unsigned h;
  if ((unsigned long)(iend - ip) < 13)
    return 0;
  ip++;
  h = refine_rd8(ip);
  while (1) {
    unsigned char *token = op;
    do {
      if ((unsigned long)(iend - ip) < 11)
        return (int)h;
      if (refine_rd4(ip) == h)
        break;
    } while (1);
    {
      unsigned litLength = (unsigned)(ip - anchor);
      if (litLength >= 15) {
        unsigned len = litLength;
        for (; len >= 255; len -= 255)
          *op++ = 255;
      } else
        *token = 1; // expected-error {{Safe C cannot prove}} expected-note {{}}
    }
    anchor = ip;
    h = refine_rd8(++ip);
  }
}

int room_less_a_length_one_short(unsigned char *__counted_by(cap) dest, unsigned long cap, unsigned len, unsigned long at) {
  unsigned char *op;
  unsigned char *const end = dest + cap;
  if (at > cap)
    return 0;
  op = dest + at;
  if ((unsigned long)(end - op) < (unsigned long)len + 8)
    return 0;
  op[7] = 1;
  op[(unsigned long)len + 8] = 2; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 1;
}

int step_into_a_second_pointer_one_short(const unsigned char *__counted_by(total) buf, unsigned long total, unsigned long step) {
  const unsigned char *const iend = buf + total;
  const unsigned char *ip = buf, *fwd = buf;
  do {
    ip = fwd;
    if ((unsigned long)(iend - ip) < 7 || step > (unsigned long)(iend - ip) - 7)
      return 0;
    fwd = ip + step;
    if (fwd[6] == 1)
      break;
  } while (fwd[7] != 0); // expected-error {{Safe C cannot prove}} expected-note {{}}
  return (int)(ip - buf);
}

int signed_test_of_an_index_past_ptrdiff_max(unsigned char *__counted_by(n) buf, unsigned long n, unsigned long a) {
  unsigned char *q = buf + a;
  if ((long)a > (long)n - 12)
    return 0;
  return q[11]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int lower_limit_from_a_conditional_one_short(const unsigned char *__counted_by(n) buf, unsigned long n, unsigned long pre, int whole, unsigned long at) {
  const unsigned char *const src = buf + (pre <= n ? pre : n);
  const unsigned char *const low = whole ? buf : src;
  const unsigned char *m;
  if (at >= n)
    return 0;
  m = buf + at;
  if (m >= low)
    return m[-1]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int conditional_of_two_buffers(const unsigned char *__counted_by(n) a, unsigned long n, const unsigned char *__counted_by(n) b, int pick, unsigned long at) {
  const unsigned char *const low = pick ? a : b;
  const unsigned char *m;
  if (at >= n)
    return 0;
  m = a + at;
  if (m > low)
    return m[-1]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

// A table read gives its initializer's range only when the table cannot
// change and its initializer is seen: not a writable table, a volatile one,
// or one declared without its initializer; and the greatest value counts,
// however wide.
static unsigned writable_table[4] = {0, 1, 2, 3};
static const volatile unsigned volatile_table[4] = {0, 1, 2, 3};
extern const unsigned elsewhere_table[4];
static const unsigned wide_table[4] = {0, 1, 2, 9};
static const unsigned long huge_table[2] = {~0UL, 1};

int table_reads(const unsigned char *__counted_by(n) p, unsigned long n, unsigned i) {
  if (i >= 4 || n < 8)
    return 0;
  return p[writable_table[i] + 4] // expected-error {{Safe C cannot prove}} expected-note {{}}
       + p[volatile_table[i] + 4] // expected-error {{Safe C cannot prove}} expected-note {{}}
       + p[elsewhere_table[i] + 4] // expected-error {{Safe C cannot prove}} expected-note {{}}
       + p[wide_table[i] + 4] // expected-error {{Safe C cannot prove}} expected-note {{}}
       + p[huge_table[i & 1] + 4]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int flag_set_without_the_fact(const unsigned char *__counted_by(n) p, unsigned long n, int c) {
  int found = 0;
  if (n >= 4)
    found = 1;
  if (c)
    found = 1;
  if (found)
    return p[3]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int flag_tested_the_other_way(const unsigned char *__counted_by(n) p, unsigned long n) {
  int found = 0;
  if (n >= 4)
    found = 1;
  if (!found)
    return p[3]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int flag_guarded_pointer_moves(const unsigned char *__counted_by(n) p, unsigned long n) {
  const unsigned char *q = p;
  int found = 0;
  if (n >= 4)
    found = 1;
  q = q + 1;
  if (found)
    return q[3]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

void set_flag(int *f);

int flag_written_by_call(const unsigned char *__counted_by(n) p, unsigned long n) {
  int found = 0;
  if (n >= 4)
    found = 1;
  set_flag(&found);
  if (found)
    return p[3]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int flag_outlives_the_pointer(const unsigned char *__counted_by(n) p, unsigned long n) {
  const unsigned char *q = p;
  int found = 0;
  int sum = 0;
  for (unsigned long i = 0; i < n; i++) {
    if (!found && n - i >= 4) {
      q = p + i;
      found = 1;
    }
    if (found) {
      sum += q[3]; // expected-error {{Safe C cannot prove}} expected-note {{}}
      q = q + 1;
    }
  }
  return sum;
}

int flag_by_comparison_on_a_path_without_the_fact(
    const unsigned char *__counted_by(n) p, unsigned long n,
    const unsigned char *__counted_by(m) d, unsigned long m, int c) {
  const unsigned char *q = p;
  int found = 0;
  if (m >= 4) {
    q = d;
    found = (d[0] == 1);
  } else {
    found = (c == 3);
  }
  if (found)
    return q[3]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 0;
}

int flag_tested_is_not_the_one_set(const unsigned char *__counted_by(n) p,
                                   unsigned long n, int c) {
  int a = 0, b = 0;
  if (n >= 4)
    a = 1;
  if (c)
    b = 1;
  if (b)
    return p[3]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  if (a)
    return p[3];
  return 0;
}

int flag_also_set_in_the_loop(const unsigned char *__counted_by(n) p,
                              unsigned long n, int c) {
  int f = 0, s = 0;
  if (n >= 4)
    f = 1;
  for (unsigned long i = 0; i < 2; i++) {
    if (c)
      f = 1;
    if (f)
      s += p[3]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  }
  return s;
}

int fact_on_star_q_outlives_q_increment(
    const unsigned char *__counted_by(n) p, unsigned long n,
    const unsigned long *__counted_by(m) v, unsigned long m) {
  if (m < 2)
    return 0;
  const unsigned long *q = v;
  if (*q < n) {
    q++;
    return p[*q]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  }
  return 0;
}

int fact_on_star_q_outlives_q_decrement(
    const unsigned char *__counted_by(n) p, unsigned long n,
    const unsigned long *__counted_by(m) v, unsigned long m) {
  if (m < 2)
    return 0;
  const unsigned long *q = v + 1;
  if (*q < n) {
    --q;
    return p[*q]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  }
  return 0;
}

struct span {
  unsigned long len;
  unsigned char *__counted_by(len) data;
};

int fact_on_a_field_outlives_q_increment(
    const struct span *__counted_by(m) s, unsigned long m, unsigned long i) {
  if (m < 2)
    return 0;
  const struct span *q = s;
  if (i < q->len) {
    q++;
    return q->data[i]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  }
  return 0;
}

// A field read through a pointer to a volatile struct may change between two
// reads: a test of one read proves nothing of the next.
struct vol_box { int n; };
int volatile_pointee(volatile struct vol_box *r) {
  int a[4] = {0, 0, 0, 0};
  if (r->n < 0 || r->n >= 4)
    return 0;
  return a[r->n]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

// A declaration run again after a backward goto rewrites a buffer a string
// pointer already points into: its strlen read before is no longer its length.
struct str4 { const char *__counted_by(len) p; size_t len; };
struct str4 whole_after_redeclaration(int k) {
  char b0[__null_terminated 3] = "ab";
  const char *__null_terminated a = b0;
  size_t n = strlen(a);
again:;
  char buf[__null_terminated 3] = {k ? 0 : 'x', 0, 0};
  if (k) {
    struct str4 s = {__null_terminated_to_indexable(a), n}; // expected-error {{Safe C cannot prove}} expected-note {{}}
    return s;
  }
  k = 1;
  a = buf;
  n = strlen(a);
  goto again;
}

// A compound literal run again after a backward goto rewrites the object a
// pointer already points to: a fact on '*q' from before ends there.
int deref_after_literal(int k) {
  int a[4] = {0, 0, 0, 0};
  int x0 = 1;
  int *q = &x0;
  if (*q < 0 || *q >= 4)
    return 0;
again:;
  int *t = &(int){9};
  if (k)
    return a[*q]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  k = 1;
  q = t;
  *q = 2;
  if (*q < 0 || *q >= 4)
    return 0;
  goto again;
}

// So does a declaration with an initializer of a local array that becomes a
// pointer: a fact on '*r' from before ends there.
int deref_after_redeclaration(int k) {
  int a[4] = {0, 0, 0, 0};
  int s0[2] = {0, 0};
  int *r = s0;
  if (*r < 0 || *r >= 4)
    return 0;
again:;
  int t[2] = {9, 9};
  if (k)
    return a[*r]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  k = 1;
  r = t;
  *r = 2;
  if (*r < 0 || *r >= 4)
    return 0;
  goto again;
}
union redeclared_union { int arr[2]; int x; };
int deref_after_union_redeclaration(int k) {
  int a[4] = {0, 0, 0, 0};
  union redeclared_union s0 = {{0, 0}};
  int *r = s0.arr;
  if (*r < 0 || *r >= 4)
    return 0;
again:;
  union redeclared_union t = {{9, 9}};
  if (k)
    return a[*r]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  k = 1;
  r = t.arr;
  *r = 2;
  if (*r < 0 || *r >= 4)
    return 0;
  goto again;
}
struct assigned_pair { int arr[2]; };
int deref_after_struct_assignment(struct assigned_pair o) {
  int a[4] = {0, 0, 0, 0};
  struct assigned_pair s = {{0, 0}};
  int *p = s.arr;
  if (*p < 0 || *p >= 4)
    return 0;
  s = o;
  return a[*p]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
#include <stdatomic.h>
struct atomic_box { int m; };
int read_after_atomic_store(struct atomic_box *r, _Atomic int *q) {
  int a[4] = {0, 0, 0, 0};
  if (r->m < 0 || r->m >= 4)
    return 0;
  atomic_store(q, 9);
  return a[r->m]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
struct boxed_count { int n; };
void set_count(struct boxed_count *b, int k);
int field_of_array_after_call(int k) {
  int a[4] = {0, 0, 0, 0};
  struct boxed_count t[2] = {{0}, {0}};
  if (t->n < 0 || t->n >= 4)
    return 0;
  set_count(t, k);
  return a[t->n]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
int field_of_array_after_store(int k) {
  int a[4] = {0, 0, 0, 0};
  struct boxed_count t[2] = {{0}, {0}};
  int *q = &t->n;
  if (t->n < 0 || t->n >= 4)
    return 0;
  *q = k;
  return a[t->n]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
int deref_after_decay_in_vla_sizeof(int k, int n) {
  int a[4] = {0, 0, 0, 0};
  int s0[2] = {0, 0};
  int *r = s0;
  if (n < 1 || n > 4)
    return 0;
  if (*r < 0 || *r >= 4)
    return 0;
again:;
  int t[2] = {9, 9};
  if (k)
    return a[*r]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  k = 1;
  unsigned long sz = sizeof(int[(r = t, n)]);
  (void)sz;
  *r = 2;
  if (*r < 0 || *r >= 4)
    return 0;
  goto again;
}
int deref_after_decay_in_vla_operand(int k, int n) {
  int a[4] = {0, 0, 0, 0};
  int s0[2] = {0, 0};
  int *r = s0;
  if (n < 1 || n > 4)
    return 0;
  if (*r < 0 || *r >= 4)
    return 0;
again:;
  int t[2] = {9, 9};
  if (k)
    return a[*r]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  k = 1;
  int vl[n][n];
  unsigned long sz = sizeof(*(r = t, vl)); // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
  (void)sz;
  *r = 2;
  if (*r < 0 || *r >= 4)
    return 0;
  goto again;
}
int deref_after_address_in_vla_operand(int k, int n) {
  int a[4] = {0, 0, 0, 0};
  int s0[2] = {0, 0};
  int *r = s0;
  if (n < 1 || n > 4)
    return 0;
  if (*r < 0 || *r >= 4)
    return 0;
again:;
  int t[2] = {9, 9};
  if (k)
    return a[*r]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  k = 1;
  int vl[n][n];
  unsigned long sz = sizeof(vl[(r = &t[0], 0)]); // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
  (void)sz;
  *r = 2;
  if (*r < 0 || *r >= 4)
    return 0;
  goto again;
}
int deref_after_store_in_vla_operand(int n, int *p) {
  int a[4] = {0, 0, 0, 0};
  if (n < 1 || n > 4)
    return 0;
  if (*p < 0 || *p >= 4)
    return 0;
  int vl[n][n];
  unsigned long sz = sizeof(vl[(*p = 9, 0)]); // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
  (void)sz;
  return a[*p]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
int deref_after_store_in_vla_typeof(int n, int *p) {
  int a[4] = {0, 0, 0, 0};
  if (n < 1 || n > 4)
    return 0;
  if (*p < 0 || *p >= 4)
    return 0;
  int vl[n][n];
  typeof(vl[(*p = 9, 0)]) row; // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
  (void)row;
  return a[*p]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
int deref_after_store_in_nested_vla_sizeof(int n, int *p) {
  int a[4] = {0, 0, 0, 0};
  if (n < 1 || n > 4)
    return 0;
  if (*p < 0 || *p >= 4)
    return 0;
  int vl[n][n];
  unsigned long sz = sizeof(vl[0 * sizeof(int[(*p = 9, n)])]); // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
  (void)sz;
  return a[*p]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
int deref_after_store_in_nested_vla_operand(int n, int *p) {
  int a[4] = {0, 0, 0, 0};
  if (n < 1 || n > 4)
    return 0;
  if (*p < 0 || *p >= 4)
    return 0;
  int vl[n][n];
  unsigned long sz = sizeof(vl[0 * sizeof(vl[(*p = 9, 0)])]); // expected-error 2 {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error 2 {{does not know the bounds of}} expected-note 2 {{knows the bounds of arrays}}
  (void)sz;
  return a[*p]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
int deref_after_asm_in_vla_operand(int n, int *p) {
  int a[4] = {0, 0, 0, 0};
  if (n < 1 || n > 4)
    return 0;
  if (*p < 0 || *p >= 4)
    return 0;
  int vl[n][n];
  unsigned long sz = sizeof(*({ __unsafe { __asm__("" : "=m"(*p)); } vl; })); // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
  (void)sz;
  return a[*p]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
