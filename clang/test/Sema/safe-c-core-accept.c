// Static bounds (the default under -fsafe-c): accesses the compiler proves in
// bounds, one group per source of the proof. Nothing is reported.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -isystem %S/Inputs/safe-c-static-bounds-stdio -verify %s
// expected-no-diagnostics

#include "Inputs/safe-c-static-bounds-libc-types.h"
#include <stdio.h>

typedef __SIZE_TYPE__ size_t;
int isalpha(int);
void *__sized_by(n) fill(void *__sized_by(n) dst, int c, size_t n);

// A constant index into a local array.
int constant(void) {
  int a[10] = {0};
  a[9] = 1;
  return a[0];
}

// A canonical for loop.
int for_loop(void) {
  int a[10] = {0}, s = 0;
  for (int i = 0; i < 10; i++)
    s += a[i];
  for (size_t i = 0; i < sizeof a / sizeof a[0]; ++i)
    s += a[i];
  return s;
}

// A guard that returns early.
int early_return(int i) {
  int a[10] = {0};
  if (i < 0 || i >= 10)
    return -1;
  return a[i];
}

// A guard with '&&'.
int and_guard(int i) {
  int a[10] = {0};
  if (i >= 0 && i < 10)
    return a[i];
  return 0;
}

// '%', '&' and a cast to unsigned char bound the index.
int remainder_and_mask(unsigned x, int c) {
  int a[10] = {0}, b[16] = {0}, t[256] = {0};
  return a[x % 10] + b[x & 15] + t[(unsigned char)c];
}

// A constant shifted by a bounded count, and a mask made from it.
int shifted_mask(long val, int need) {
  int t[8192] = {0};
  if (need < 0 || need > 13)
    return 0;
  return t[(1 << need) - 1] + t[(int)(val & ((1L << need) - 1))];
}

// A shift count with a constant offset, and an unsigned constant.
int shift_count_offset(int n) {
  int t[16] = {0};
  if (n < 1 || n > 4)
    return 0;
  return t[1 << (n - 1)] + t[(1U << n) - 1];
}

// Division of a bounded index.
int halves(int i) {
  int a[10] = {0};
  if (i >= 0 && i <= 19)
    return a[i / 2];
  return 0;
}

// A __counted_by parameter: its count is the bound.
int counted(const int *__counted_by(n) p, size_t n) {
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
int field(struct buf *b, size_t i) {
  if (i < b->len)
    return b->data[i];
  return 0;
}

// A local pointer into an array, at a known offset.
int local_pointer(int i) {
  int a[4] = {0};
  int *p = &a[1];
  p[2] = 1;
  if (i >= -1 && i < 3)
    return p[i];
  return *p;
}

// A row of a two-dimensional array.
int matrix(int i) {
  int m[3][4] = {{0}};
  if (i >= 0 && i < 3)
    return m[i][3];
  return 0;
}

// A case label is a fact.
int cases(int i) {
  int a[4] = {0};
  switch (i) {
  case 3:
    return a[i];
  }
  return 0;
}

// A loop with two conditions.
int two_conditions(size_t n) {
  char b[8] = {0};
  size_t k = 0;
  while (k < n && k < sizeof b) {
    b[k] = 1;
    k++;
  }
  return b[0];
}

// A variable-length array holds the elements its size said when declared.
int vla(unsigned n) {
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
int flexible(struct flex *p) { return p->n ? p->d[0] : 0; }

// A size passed with a buffer, checked first.
int sized(void) {
  char d[16];
  fill(d, 0, sizeof d);
  return d[3];
}

// A ctype argument converted to unsigned char.
int classify(int c) { return isalpha((unsigned char)c); }


// A string literal passed where an unannotated header's 'const char *' is
// taken as a terminated string (printf's format on glibc): the literal holds
// its terminator, so no search.
int literal(void) { return printf("%d\n", 1); }

// A struct passed by value: 's.p' and its count 's.len' are bound through an
// opaque copy of 's', and the guard on 's.len' still proves the index.
struct _View sv { const char *__counted_by(len) p; size_t len; };
char by_value(struct sv s, size_t i) {
  if (i < s.len)
    return s.p[i];
  return 0;
}
size_t by_value_loop(struct sv s, char c) {
  size_t i = 0;
  while (i < s.len && s.p[i] != c)
    i++;
  return i;
}

// An array passed with a count it holds: the pointer difference behind the
// count check is a constant number of bytes.
int sum_n(const int *__counted_by(n) v, size_t n);
int sum3(const int *__counted_by(3) v);
int array_argument(void) {
  int a[3] = {1, 2, 3};
  return sum_n(a, 3) + sum_n(a, 2) + sum3(a);
}

// Three values: 'cap - len' and 's.len - from' are derived variables, so the
// guard on one and the bounds of the other meet (G1, G10).
void tail_fill(char *__counted_by(cap) p, size_t cap, size_t len, size_t n) {
  if (len > cap || n > cap - len)
    return;
  libc_fill(p + len, 0, n);
}
struct sv tail(struct sv s, size_t from) {
  if (from > s.len)
    return s;
  struct sv r = {s.p + from, s.len - from};
  return r;
}
int one_before_end(int argc, const int *__counted_by(argc) argv, int i) {
  if (i < 0 || argc - i != 2)
    return 0;
  return argv[i];
}

// A multiple of a value is at least the value (G5).
struct grow { size_t cap, len; } _Invariant(len <= cap);
void grow_cap(struct grow *v) {
  if (v->len > 1000)
    return;
  size_t cap = v->len * 2 + 8;
  v->cap = cap;
}

// A count below the room left, the difference of two size_t fields, bounds
// the next read and the step past it.
struct cursor { const unsigned char *__counted_by(cap) buf; size_t cap, pos; } _Invariant(pos <= cap);
int take_within_room(struct cursor *c, size_t len) {
  if (c->cap - c->pos < len || len < 1)
    return -1;
  return c->buf[c->pos++];
}
int skip_within_room(struct cursor *c, size_t len) {
  if (c->cap - c->pos < len)
    return -1;
  if (len == 0)
    return 0;
  c->pos++;
  return 0;
}
unsigned sum_within_room(struct cursor *c, size_t len) {
  unsigned sum = 0;
  if (c->cap - c->pos < len)
    return 0;
  while (len--)
    sum += c->buf[c->pos++];
  return sum;
}

// A __single pointer made wide holds one element (G3).
struct handle { int fd; };
struct handle *_Nullable open_handle(void);
int handle_fd(struct handle *h);
int use_handle(void) {
  struct handle *_Nullable h = open_handle();
  if (!h)
    return -1;
  return handle_fd(h) + h[0].fd;
}

// calloc(n, size) returns null or n * size bytes: the product cannot wrap
// (G6).
int first_of(size_t n) {
  int *_Nullable p = calloc(n, sizeof(int));
  if (!p || n == 0)
    return 0;
  int x = p[0] + p[n - 1];
  free(p);
  return x;
}

// A field's facts last across calls that cannot write it: strlen writes
// nothing, and a byte store cannot reach a field an invariant names.
struct tbuf { size_t cap; char *_Owned _Nullable __counted_by(cap) p; size_t len; } _Invariant(len <= cap);
void buf_put(struct tbuf *b, const char *__null_terminated s, char c) {
  if (!b->p || b->len >= b->cap)
    return;
  (void)strlen(s);
  memset(b->p, 0, b->cap);
  b->p[b->len] = c;
}

// Copying into a fresh allocation leaves the old one's fields alone, and a
// sum of sizes that cannot wrap is the sum.
int buf_grow(struct tbuf *b, size_t n) {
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
int buf_splice(struct tbuf *b, size_t at, size_t n, struct str2 with) {
  if (at > b->len || n > b->len - at)
    return 0;
  size_t old = b->len, tail = old - at - n;
  if (!buf_add(b, with.p, with.len) || !b->p)
    return 0;
  if (b->len < old || b->len - old != with.len)
    return 0;
  memmove(b->p + at + with.len, b->p + at + n, tail);
  memcpy(b->p + at, with.p, with.len);
  b->len = old - n + with.len;
  return 1;
}

// getc returns an unsigned char's value or EOF.
int next_is_space(FILE *f) {
  int c = getc(f);
  return isspace(c);
}

// A ?: keeps what holds of both arms: the smaller size fits both buffers.
void min_copy(char *__counted_by(an) a, size_t an, const char *__counted_by(bn) b, size_t bn) {
  size_t n = an < bn ? an : bn;
  memcpy(a, b, n);
}

// A pointer ?: holds what both arms hold: 3 bytes here.
char pick(int c, size_t k) {
  const char *s = c ? "ab" : "abc";
  return k < 3 ? s[k] : 0;
}

// A step past an element known not to be the terminator stays in the string,
// across stores to locals no pointer reaches.
int count_flags(const char *__null_terminated a) {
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
struct str2 whole(const char *__null_terminated a) {
  size_t n = strlen(a);
  struct str2 s = {__null_terminated_to_indexable(a), n};
  return s;
}

// snprintf ends what it writes with a terminator unless it fails; closing a
// FILE cannot write a byte array.
int remove_tmp(const char *__null_terminated path, FILE *f) {
  char tmp[64];
  int n = snprintf(tmp, sizeof tmp, "%s.tmp", path);
  if (n < 0)
    return -1;
  fclose(f);
  return remove(tmp);
}

// A view whose last byte was checked to be 0 is a string.
int remove_view(struct str2 z) {
  if (z.len > 0 && z.p[z.len - 1] == 0)
    return remove(z.p);
  return -1;
}

// '&a[i]' takes an address in what a points to, not a's own: a's bounds
// stay known.
struct pair2 { size_t at, len; };
void fill_pair(size_t i, struct pair2 *out);
void fill_all(size_t n) {
  struct pair2 *_Nullable a = calloc(n, sizeof(struct pair2));
  if (!a)
    return;
  for (size_t i = 0; i < n; i++)
    fill_pair(i, &a[i]);
  free(a);
}

// *at, read through a local pointer, keeps what a check showed.
char at_index(struct str2 s, const size_t *at) {
  return *at < s.len ? s.p[*at] : 0;
}

// _Take sets the count to 0: len goes to 0 first, so len <= cap holds.
struct tv { size_t cap; char *_Owned _Nullable __counted_by(cap) p; size_t len; } _Invariant(len <= cap);
void tv_free(struct tv *v) {
  v->len = 0;
  free(_Take(v->p));
}

// A zero stored in a byte buffer ends every scan that starts before it.
int scan_after_fill(const char *__counted_by(n) src, size_t n) {
  char buf[16];
  size_t i = 0;
  for (; i < 15 && i < n; i++)
    buf[i] = src[i];
  if (i >= 16)
    return 0;
  buf[i] = 0;
  char *p = buf;
  while (*p && *p != ' ')
    p++;
  return *p;
}

// A zero stored before the known one keeps the farther one.
int split_at(const char *__counted_by(n) src, size_t n) {
  char buf[16];
  size_t i = 0;
  for (; i < 15 && i < n; i++)
    buf[i] = src[i];
  if (i >= 16)
    return 0;
  buf[i] = 0;
  char *end = buf;
  while (*end && *end != '=')
    end++;
  if (*end != '=')
    return 0;
  *end = 0;
  char *value = end + 1;
  while (*value)
    value++;
  return *value;
}

// _Terminated: the callee scans from a terminated argument and returns a
// pointer into it; a callee that stores only zeros keeps every terminator.
static char *__bidi_indexable skip_to(char *__bidi_indexable s, char c)
    _Pre(_Terminated(s)) _Post(_Terminated(return)) {
  char *__bidi_indexable p = s;
  while (*p && *p != c)
    p++;
  return p;
}
static size_t copy_name(char *__counted_by(size) dest _Noescape,
                        const char *__null_terminated src _Noescape, size_t size)
    _Pre(size >= 1) _Post(_Terminated(dest)) {
  size_t i;
  for (i = 0; i < size - 1 && *src; i++)
    dest[i] = *src++;
  dest[i] = '\0';
  return i;
}
int take_string(const char *s _Noescape);
int key_value(const char *__counted_by(n) in, size_t n) {
  char line[64];
  char key[16] = "";
  size_t i = 0;
  for (; i < 63 && i < n; i++)
    line[i] = in[i];
  if (i >= 64)
    return 0;
  line[i] = 0;
  char *eq = skip_to(line, '=');
  if (*eq != '=')
    return take_string(key);
  *eq = '\0';
  char *value = skip_to(eq + 1, ' ');
  int got = take_string(value);
  copy_name(key, "k", sizeof key);
  return got + take_string(key);
}

// A guarded post gives the fact where the result is not zero; strlen's
// result is at or before the terminator.
int read_into(char *__counted_by(n) s, int n)
    _Post(return == 0 || _Terminated(s));
int read_checked(void) {
  char a[8];
  if (read_into(a, 8))
    return take_string(a);
  return 0;
}
int last_byte(void) {
  char a[8] = "x";
  size_t len = strlen(a);
  return a[len];
}

// A scan by index stays within a terminated buffer.
size_t length_of(const char *__bidi_indexable src) _Pre(_Terminated(src)) {
  size_t i;
  for (i = 0; src[i]; i++)
    ;
  return i;
}

// A callee's post gives a terminator to a counted parameter passed on.
static int clear_first(char *__counted_by(n) d, size_t n) _Pre(n >= 1)
    _Post(_Terminated(d)) {
  d[0] = 0;
  return 1;
}
size_t cleared_length(char *__counted_by(n) s, size_t n) {
  if (n < 1)
    return 0;
  clear_first(s, n);
  return strlen(s);
}

// A loop bound the condition gives (i <= num - 1) holds after the loop,
// whatever bound holds at entry, also when the index is read through a cast.
int fill_and_end(char *__counted_by(num) str, int num) _Pre(num >= 2) {
  int i = 0;
  while (i < num - 1)
    str[i++] = 'a';
  str[i] = 0;
  return i;
}
int fill_until(char *__counted_by(num) str, int num, const char *__counted_by(m) src,
               int m) _Pre(num >= 2) {
  int i = 0;
  while (i < num - 1 && i < m) {
    str[i] = src[i];
    if (src[i] == '\n')
      break;
    i++;
  }
  str[i] = 0;
  return i;
}
size_t fill_through_cast(char *__counted_by(num) str, int num) _Pre(num >= 2) {
  size_t i = 0;
  while ((int)i < num - 1)
    str[i++] = 'a';
  str[i] = 0;
  return i;
}
int fill_from_far(char *__counted_by(num) str, int num) _Pre(num >= 100) {
  int i = 0;
  while (i < num - 1)
    str[i++] = 'a';
  str[i] = 0;
  return i;
}
size_t fill_after_guard(char *__counted_by(num) str, int num) {
  size_t i = 0;
  if (num < 512)
    return 0;
  while ((int)i < num - 1)
    str[i++] = 'a';
  str[i] = 0;
  return i;
}
int more(void);
void fill_do_while_and(void) {
  int a[10] = {0};
  int j = 0;
  do {
    a[j] = 1;
    j++;
  } while (more() && j < 10);
}
void store_after_do_while_or(int k) {
  int a[10] = {0};
  int j = 0;
  if (k > 9 || k < 0)
    return;
  do
    j++;
  while (j < 3 || k < 5);
  a[k - 5] = 1;
}
void fill_while_and(void) {
  int a[10] = {0};
  int j = 0;
  while (more() && j < 10) {
    a[j] = 1;
    j++;
  }
}
void fill_to_local_bound(long *__counted_by(8) a) {
  int i = 0, j = 7;
  while (i < j) {
    a[i] = 0;
    i++;
  }
}
void reverse_eight(long *__counted_by(8) a) {
  int i = 0, j = 7;
  while (i < j) {
    long t = a[i];
    a[i] = a[j];
    a[j] = t;
    i++;
    j--;
  }
}
void fill_to_guarded_count(int b) {
  long a[4] = {0};
  int j = -1;
  if (b > 2)
    return;
  while (j++ < b)
    a[j] = 1;
}
void fill_while_count_left(int *__counted_by(n) a, int n, int b) {
  int j = 0;
  if (b > n)
    return;
  while (j++ < b)
    a[j - 1] = 1;
}
void clear_post_in_condition(int *__counted_by(n) a, int n) _Pre(n >= 10) {
  int j = -1;
  while (j++ < n - 1)
    a[j] = 0;
}
void clear_pre_in_condition(int *__counted_by(n) a, int n) _Pre(n >= 10) {
  int j = -1;
  while (++j < n)
    a[j] = 0;
}
void clear_to_flag(_Bool b) {
  long a[4] = {0};
  long j = -1;
  while (j++ < (long)b)
    a[j] = 1;
}
size_t fill_whole_through_cast(char *__counted_by(num) str, int num) _Pre(num >= 1) {
  size_t i = 0;
  while ((int)i < num)
    str[i++] = 'a';
  return i;
}

void clear_array_from(size_t m) {
  unsigned char buf[512] = {0};
  if (m > 256)
    return;
  memset(&buf[m], 0, 256);
  memset(buf + m, 0, 512 - m);
}

struct window {
  unsigned char bytes[512];
};

void slide_window(struct window *w, unsigned m) {
  if (m > 256)
    return;
  memmove(w->bytes, &w->bytes[m], 512 - m);
}

void clear_array_room(size_t m) {
  unsigned char buf[512] = {0};
  if (m > 256)
    return;
  size_t room = 512 - m;
  memset(&buf[m], 0, room);
}

struct attached {
  int size;
  void *other;
};

int attached_size(struct attached *a) {
  const struct attached *_Nullable o = 0;
  __unsafe { o = __unsafe_forge_single(const struct attached *, a->other); }
  if (o == 0)
    return 0;
  const struct attached *ctx = o;
  return o->size + ctx->size;
}

struct history {
  const unsigned char *bytes;
  unsigned size;
};

void copy_history_tail(struct history *h, unsigned char *__counted_by(k) out,
                       unsigned k) {
  if (k > h->size)
    return;
  const unsigned char *all = 0;
  __unsafe { all = __unsafe_forge_bidi_indexable(const unsigned char *, h->bytes, h->size); }
  memmove(out, all + (h->size - k), k);
}

int last_word(const int *words) {
  const int *w = 0;
  __unsafe { w = __unsafe_forge_bidi_indexable(const int *, words, 8); }
  return w[1];
}

int first_byte_checked(char *__bidi_indexable p) {
  if (p < __builtin_get_pointer_lower_bound(p) ||
      p >= __builtin_get_pointer_upper_bound(p))
    return 0;
  p[0] = 1;
  return p[0];
}

int first_byte_negated(char *__bidi_indexable p) {
  if (!(p >= __builtin_get_pointer_lower_bound(p)) ||
      !(p < __builtin_get_pointer_upper_bound(p)))
    return 0;
  return p[0];
}

static const int steps[8] = {0, 1, 2, 1, 0, 4, 4, 4};

int step_unlikely(unsigned k) {
  if (__builtin_expect(k < 8, 0))
    return steps[k];
  return 0;
}

int step_unlikely_macro(unsigned k) {
  if (__builtin_expect((k < 8) != 0, 0))
    return steps[k];
  return 0;
}

int step_likely_negated(unsigned k) {
  if (__builtin_expect(!(k >= 8), 1))
    return steps[k];
  return 0;
}

void put_two(unsigned char *__counted_by(n) d, int n) {
  if (n < 2)
    return;
  unsigned char *op = d;
  *op++ = 1;
  *op++ = 2;
}

void put_token(unsigned char *__counted_by(n) d, int n) {
  if (n < 1)
    return;
  unsigned char *op = d;
  unsigned char *token = op++;
  *token = 1;
}

int back_one(const int *__counted_by(n) a, int n) {
  if (n < 2)
    return 0;
  const int *p = a + 1;
  const int *q = p--;
  return *q + *p;
}

int walk_to_end(const unsigned char *__counted_by(n) src, int n) {
  const unsigned char *ip = src;
  const unsigned char *const iend = src + n;
  int s = 0;
  while (ip < iend)
    s += *ip++;
  return s;
}

int walk_to_limit(const unsigned char *__counted_by(n) src, int n) {
  if (n < 16)
    return 0;
  const unsigned char *ip = src;
  const unsigned char *const lim = src + n - 4;
  int s = 0;
  while (ip < lim) {
    s += ip[3];
    ip++;
  }
  return s;
}

int walk_by_distance(const unsigned char *__counted_by(n) src, int n) {
  const unsigned char *ip = src;
  const unsigned char *const iend = src + n;
  int s = 0;
  while (ip < iend) {
    if (iend - ip >= 2)
      s += ip[1];
    ip++;
  }
  return s;
}

void clear_array_by_pointer(void) {
  int a[16];
  int *p = a;
  int *const e = a + 16;
  while (p < e)
    *p++ = 0;
}

int two_before_end(int argc, const int *__counted_by(argc) argv, int i) {
  if (i < 0 || argc - i != 2)
    return 0;
  return argv[i] + argv[i + 1];
}

int walk_to_negative_distance(const unsigned char *__counted_by(n) src, int n) {
  const unsigned char *ip = src;
  const unsigned char *const iend = src + n;
  int s = 0;
  while (ip < iend) {
    if (ip - iend <= -2)
      s += ip[1];
    ip++;
  }
  return s;
}

int two_before_end_mirrored(int argc, const int *__counted_by(argc) argv,
                            int i) {
  if (i < 0 || i - argc != -2)
    return 0;
  return argv[i] + argv[i + 1];
}

int last_byte_of_second_int(void) {
  int a[4] = {0};
  int *p = a + 1;
  unsigned char *c = (unsigned char *)p;
  return c[3];
}

void clear_array_expected(void) {
  int a[16];
  int *p = a;
  int *const e = a + 16;
  while (__builtin_expect(p < e, 1))
    *p++ = 0;
}

void clear_array_compared_to_zero(void) {
  int a[16];
  int *p = a;
  int *const e = a + 16;
  while ((p < e) != 0)
    *p++ = 0;
}

void step_by_flag(_Bool i) {
  char a[7] = {0};
  char *p = a;
  p = p + i;
  p[5] = 1;
}

void step_by_index(int i, int n, char *__counted_by(n) b) {
  if (i < 0 || i >= n)
    return;
  char *p = b;
  p += i;
  *p = 1;
}

void step_back_by_index(unsigned i) {
  char a[8] = {0};
  if (i > 7)
    return;
  char *p = a + 7;
  p -= i;
  *p = 1;
}

void step_from_offset_by_index(int i, int j, int n, char *__counted_by(n) b) {
  if (n < 4 || j < 0 || j > 3 || i < 0 || i >= n - 3)
    return;
  char *p = b + j;
  p += i;
  *p = 1;
}

int step_by_checked_room(const unsigned char *__counted_by(n) src, int n,
                         unsigned long ll) {
  const unsigned char *ip = src;
  const unsigned char *const iend = src + n;
  if ((unsigned long)(iend - ip) < ll)
    return -1;
  ip += ll;
  if (ip < iend)
    return *ip;
  return 0;
}

int walk_by_checked_steps(const unsigned char *__counted_by(n) src, int n) {
  const unsigned char *ip = src;
  const unsigned char *const iend = src + n;
  int s = 0;
  while (ip < iend) {
    unsigned token = *ip++;
    unsigned long ll = token >> 4;
    if ((unsigned long)(iend - ip) < ll)
      return -1;
    ip += ll;
    s += token;
  }
  return s;
}

int high_nibble(unsigned char t) {
  int a[16] = {0};
  return a[t >> 4];
}

int top_four_bits(unsigned t) {
  int a[16] = {0};
  unsigned ll = t >> 28;
  return a[ll];
}

int fill_runs(const unsigned char *__counted_by(n) src, int n,
              unsigned char *__counted_by(m) dst, int m) {
  if (n < 1 || m < 1)
    return -1;
  const unsigned char *ip = src;
  const unsigned char *const iend = src + n;
  unsigned char *op = dst;
  unsigned char *const oend = dst + m;
  while (ip < iend) {
    unsigned long ml = (*ip++ & 15) + 4;
    if ((unsigned long)(oend - op) < ml)
      return -1;
    for (unsigned long k = 0; k < ml; k++)
      op[k] = 1;
    op += ml;
  }
  return 0;
}

void copy_with_slack(unsigned char *__counted_by(n) d, unsigned long n,
                     unsigned long len) _Pre(len + 64 <= n);

void room_less_margin(unsigned char *__counted_by(m) dst, int m, unsigned long ll) {
  unsigned char *op = dst;
  unsigned char *const oend = dst + m;
  if ((unsigned long)(oend - op) < 64)
    return;
  if (ll > (unsigned long)(oend - op) - 64)
    return;
  copy_with_slack(op, ll + 64, ll);
}

int read_tokens_with_margin(const unsigned char *__counted_by(n) src, int n) {
  const unsigned char *ip = src;
  const unsigned char *const iend = src + n;
  int sum = 0;
  if (iend - ip < 17)
    return -1;
  while (1) {
    sum += *ip++;
    if (iend - ip < 17)
      break;
    sum += ip[16];
    ip += 1;
  }
  return sum;
}

int skip_runs_with_margin(const unsigned char *__counted_by(n) src, int n) {
  const unsigned char *ip = src;
  const unsigned char *const iend = src + n;
  int sum = 0;
  if (iend - ip < 17)
    return -1;
  while (1) {
    unsigned token = *ip++;
    if (iend - ip < 17)
      break;
    sum += ip[0];
    ip += token & 15;
  }
  return sum;
}

void fill_after_prefix(unsigned char *__counted_by(total) base, unsigned long total, unsigned long prefixSize, unsigned k) _Pre(prefixSize <= total) {
  unsigned char *op = base + prefixSize;
  unsigned char *const oend = base + total;
  if (oend - op < 64)
    return;
  while (1) {
    unsigned long ml = k & 255;
    op[63] = 0;
    if ((unsigned long)(oend - op) < 65 || ml > (unsigned long)(oend - op) - 65)
      break;
    op += ml;
  }
}

int read_match_either_bound(unsigned char *__counted_by(n) base, unsigned long n, unsigned long prefixSize, unsigned long offset, int mode) _Pre(prefixSize <= n) {
  unsigned char *op = base + prefixSize;
  const unsigned char *const lowPrefix = base;
  unsigned long reach = 0;
  if (mode == 1 && prefixSize >= 65535)
    reach = 65535;
  if (prefixSize == n)
    return 0;
  if (offset <= reach || offset <= (unsigned long)(op - lowPrefix))
    return (op - offset)[0];
  return 0;
}

int both_rooms_bitand(const unsigned char *__counted_by(n) ip, unsigned long n, unsigned char *__counted_by(m) op, unsigned long m) {
  if (__builtin_expect((((n > 16) & (m >= 32))) != 0, 1)) {
    op[31] = ip[16];
    return 1;
  }
  return 0;
}

int neither_room_bitor(const unsigned char *__counted_by(n) ip, unsigned long n) {
  if ((n <= 16) | (n == 0))
    return 0;
  return ip[16];
}

int copy_runs_until_bitor(const unsigned char *__counted_by(n) src, int n, unsigned char *__counted_by(m) dst, int m) {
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
    op[15] = ip[15];
    ip += t & 15;
    op += t & 15;
  }
  return 0;
}

int room_less_a_length(unsigned char *__counted_by(cap) dest, unsigned long cap, unsigned len, unsigned long at) {
  unsigned char *op;
  unsigned char *const end = dest + cap;
  if (at > cap)
    return 0;
  op = dest + at;
  if ((unsigned long)(end - op) < (unsigned long)len + 9)
    return 0;
  *op = 1;
  op[(unsigned long)len + 8] = 2;
  return 1;
}

int step_into_a_second_pointer(const unsigned char *__counted_by(total) buf, unsigned long total, unsigned long step) {
  const unsigned char *const iend = buf + total;
  const unsigned char *ip = buf, *fwd = buf;
  do {
    ip = fwd;
    if ((unsigned long)(iend - ip) < 8 || step > (unsigned long)(iend - ip) - 8)
      return 0;
    fwd = ip + step;
  } while (fwd[7] != 0);
  return (int)(ip - buf);
}

int step_into_a_second_pointer_then_a_new_step(const unsigned char *__counted_by(total) buf, unsigned long total, unsigned long step, unsigned long next) {
  const unsigned char *const iend = buf + total;
  const unsigned char *ip = buf, *fwd = buf;
  do {
    ip = fwd;
    if ((unsigned long)(iend - ip) < 8 || step > (unsigned long)(iend - ip) - 8)
      return 0;
    fwd = ip + step;
    step = next;
  } while (fwd[7] != 0);
  return (int)(ip - buf);
}

int unsigned_test_after_the_pointer(const unsigned char *__counted_by(n) buf, unsigned long n, unsigned long a) {
  const unsigned char *q = buf + a;
  if (a > n || n - a < 12)
    return 0;
  return q[11];
}

int lower_limit_from_a_conditional(const unsigned char *__counted_by(n) buf, unsigned long n, unsigned long pre, int whole, unsigned long at) {
  const unsigned char *const src = buf + (pre <= n ? pre : n);
  const unsigned char *const low = whole ? buf : src;
  const unsigned char *m;
  if (at >= n)
    return 0;
  m = buf + at;
  if (m > low)
    return m[-1];
  return 0;
}

// A read of a const table with static storage lies between the least and the
// greatest value its initializer gives; elements it leaves out are 0.
static const unsigned step_table[8] = {0, 1, 2, 1, 0, 4, 4, 4};
static const int back_table[8] = {0, 0, 0, -1, -4, 1, 2, 3};
static const unsigned char short_table[16] = {3, 9};

int const_table_value(const unsigned char *__counted_by(n) p, unsigned long n, unsigned long offset) {
  if (offset >= 8 || n < 13)
    return 0;
  unsigned long s = step_table[offset];
  return p[s + 8] + p[back_table[offset] + 4] + p[short_table[offset] + 3];
}

int flag_guards_count(const unsigned char *__counted_by(n) p, unsigned long n) {
  int found = 0;
  if (n >= 4)
    found = 1;
  if (found)
    return p[3];
  return 0;
}

int flag_guards_pointer(const unsigned char *__counted_by(n) a, unsigned long n,
                        const unsigned char *__counted_by(m) b, unsigned long m, int pick) {
  const unsigned char *p = a;
  int found = 0;
  if (pick && m >= 4) {
    p = b;
    found = 1;
  }
  if (found)
    return p[3];
  return 0;
}

int flag_set_at_loop_exit(const unsigned char *__counted_by(n) p, unsigned long n) {
  unsigned long i = 0;
  int found = 0;
  while (i < n) {
    if (p[i] == 0 && n - i >= 4) {
      found = 1;
      break;
    }
    i++;
  }
  if (found)
    return p[i + 3];
  return 0;
}

int flag_in_loop_body(const unsigned char *__counted_by(n) p, unsigned long n) {
  const unsigned char *cand = p;
  unsigned long i = 0;
  int sum = 0;
  while (i < n) {
    int found = 0;
    if (n - i >= 4) {
      cand = p + i;
      found = 1;
    }
    if (found)
      goto use;
    i++;
    continue;
  use:
    sum += cand[3];
    i++;
  }
  return sum;
}

int flag_set_by_comparison(const unsigned char *__counted_by(n) p, unsigned long n,
                           const unsigned char *__counted_by(m) d, unsigned long m) {
  const unsigned char *q = p;
  int found = 0;
  if (m >= 4) {
    q = d;
    found = (d[0] == 1);
  }
  if (found)
    return q[3];
  return 0;
}

int flag_tested_twice(const unsigned char *__counted_by(n) p, unsigned long n, int mode) {
  if (n < 1)
    return 0;
  const int ext = (mode == 2);
  if (ext && n < 8)
    return 0;
  int s = p[0];
  if (ext)
    s += p[7];
  return s;
}

int many_independent_flags(const unsigned char *__counted_by(n) p, unsigned long n,
                           const int *__counted_by(16) c) {
  if (n < 4)
    return 0;
  int a0 = 0, a1 = 0, a2 = 0, a3 = 0, a4 = 0, a5 = 0, a6 = 0, a7 = 0;
  int a8 = 0, a9 = 0, a10 = 0, a11 = 0, a12 = 0, a13 = 0, a14 = 0, a15 = 0;
  int wide = 0;
  if (c[0])
    a0 = 1;
  if (c[1])
    a1 = 1;
  if (c[2])
    a2 = 1;
  if (c[3])
    a3 = 1;
  if (c[4])
    a4 = 1;
  if (c[5])
    a5 = 1;
  if (c[6])
    a6 = 1;
  if (c[7])
    a7 = 1;
  if (c[8])
    a8 = 1;
  if (c[9])
    a9 = 1;
  if (c[10])
    a10 = 1;
  if (c[11])
    a11 = 1;
  if (c[12])
    a12 = 1;
  if (c[13])
    a13 = 1;
  if (c[14])
    a14 = 1;
  if (c[15])
    a15 = 1;
  if (n >= 8)
    wide = 1;
  int s = p[3];
  if (a0)
    s += p[0];
  if (a1)
    s += p[1];
  if (a2)
    s += p[2];
  if (a3)
    s += p[3];
  if (a4)
    s += p[0];
  if (a5)
    s += p[1];
  if (a6)
    s += p[2];
  if (a7)
    s += p[3];
  if (a8)
    s += p[0];
  if (a9)
    s += p[1];
  if (a10)
    s += p[2];
  if (a11)
    s += p[3];
  if (a12)
    s += p[0];
  if (a13)
    s += p[1];
  if (a14)
    s += p[2];
  if (a15)
    s += p[3];
  if (wide)
    s += p[7];
  return s;
}

// Only a sizeof of an array type evaluates its sizes: the sizes in a
// pointer to one, or in _Alignof's operand, never run.
unsigned long size_of_vla_type(void) {
  int m[4] = {1, 2, 3, 4};
  return sizeof(int[m[0]]) + sizeof(int(*)[m[0]]) + _Alignof(int[m[0]]);
}

// A variable-length array whose size writes nothing keeps the facts on
// memory.
struct vla_box { int n; int k; };
int vla_box_a[4];
int field_after_vla_declaration(struct vla_box *r, int m) {
  if (m < 1 || m > 4)
    return 0;
  if (r->k < 0 || r->k >= 4)
    return 0;
  int vl[m];
  return vla_box_a[r->k] + (int)sizeof vl;
}
