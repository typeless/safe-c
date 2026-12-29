// 'p->f[lo ... hi]' in a _Pre, a _Post, a loop's _Invariant or a _Writes is
// each element of the array field from index lo to index hi. Each function that
// passes has a twin one past what it may do.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s

struct heap {
  int len;
  int top;
  int a[10];
  int other[10];
} _Invariant(0 <= len && len <= 9 && 0 <= top && top <= 9 && 0 <= a[] && a[] <= 9); // expected-note 0+ {{}}

int read_in(const struct heap *s, const int *__counted_by(n) t, int n, int i)
    _Pre(1 <= i && i <= s->len && s->a[1 ... s->len] < n) {
  return t[s->a[i]];
}
int read_past(const struct heap *s, const int *__counted_by(n) t, int n, int i)
    _Pre(1 <= i && i <= s->len && s->len < 9 && s->a[1 ... s->len] < n) {
  return t[s->a[i + 1]]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
int read_before(const struct heap *s, const int *__counted_by(n) t, int n, int i)
    _Pre(0 <= i && i <= s->len && s->a[1 ... s->len] < n) {
  return t[s->a[i]]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
int read_one(const struct heap *s, const int *__counted_by(n) t, int n)
    _Pre(1 <= s->len && n > s->a[1 ... s->len]) {
  return t[s->a[1]];
}
int read_loose(const struct heap *s, const int *__counted_by(n) t, int n)
    _Pre(1 <= s->len && s->a[1 ... s->len] <= n) {
  return t[s->a[1]]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}

void store_in(struct heap *s, int n, int i, int v)
    _Pre(0 <= i && i <= 9 && 0 <= v && v <= 9 && v < n && s->a[1 ... s->len] < n)
    _Post(s->a[1 ... s->len] < n) {
  s->a[i] = v;
}
void store_large(struct heap *s, int n, int i, int v)
    _Pre(0 <= i && i <= 9 && 0 <= v && v <= 9 && v <= n && s->a[1 ... s->len] < n)
    _Post(s->a[1 ... s->len] < n) { // expected-note 0+ {{}}
  s->a[i] = v;
} // expected-error {{can reach the end of its body without a return, where its _Post is not proven}}
void store_outside(struct heap *s, int n)
    _Pre(s->len < 9 && s->a[1 ... s->len] < n)
    _Post(s->a[1 ... s->len] < n) {
  s->a[s->len + 1] = 9;
  s->a[0] = 9;
}
void store_inside(struct heap *s, int n)
    _Pre(1 <= s->len && s->a[1 ... s->len] < n)
    _Post(s->a[1 ... s->len] < n) { // expected-note 0+ {{}}
  s->a[s->len] = 9;
} // expected-error {{can reach the end of its body without a return, where its _Post is not proven}}
void store_alias(struct heap *s, struct heap *q, int n)
    _Pre(1 <= s->len && s->a[1 ... s->len] < n)
    _Post(s->a[1 ... s->len] < n) { // expected-note 0+ {{}}
  q->a[1] = 9;
} // expected-error {{can reach the end of its body without a return, where its _Post is not proven}}
void store_alias_outside(struct heap *s, struct heap *q, int n)
    _Pre(1 <= s->len && s->a[1 ... s->len] < n)
    _Post(s->a[1 ... s->len] < n) {
  q->a[0] = 9;
}
void store_elsewhere(struct heap *s, struct heap *q, int *p, int n)
    _Pre(s->a[1 ... 4] < n)
    _Post(s->a[1 ... 4] < n) {
  s->other[2] = 100;
  q->len = 3;
  *p = 100;
  s->other[3]++;
}
void copy_struct(struct heap *s, const struct heap *q, int n)
    _Pre(s->a[1 ... 4] < n)
    _Post(s->a[1 ... 4] < n) { // expected-note 0+ {{}}
  *s = *q;
} // expected-error {{can reach the end of its body without a return, where its _Post is not proven}}
void raise_len(struct heap *s, int n)
    _Pre(s->len < 9 && s->a[1 ... s->len] < n)
    _Post(s->a[1 ... s->len] < n) { // expected-note 0+ {{}}
  s->len++;
} // expected-error {{can reach the end of its body without a return, where its _Post is not proven}}
void lower_len(struct heap *s, int n)
    _Pre(1 <= s->len && s->a[1 ... s->len] < n)
    _Post(s->a[1 ... s->len] < n) {
  s->len--;
}
void grow_up(struct heap *s, int n, int v)
    _Pre(s->len < 9 && 0 <= v && v <= 9 && v < n && s->a[1 ... s->len] < n)
    _Post(s->a[1 ... s->len] < n) {
  s->a[++s->len] = v;
}
void grow_down(struct heap *s, int n, int v)
    _Pre(1 <= s->top && 0 <= v && v <= 9 && v < n && s->a[s->top ... 9] < n)
    _Post(s->a[s->top ... 9] < n) {
  s->a[--s->top] = v;
}
void grow_two(struct heap *s, int n, int v)
    _Pre(s->len < 8 && 0 <= v && v <= 9 && v < n && s->a[1 ... s->len] < n)
    _Post(s->a[1 ... s->len] < n) { // expected-note 0+ {{}}
  s->len += 2;
  s->a[s->len] = v;
} // expected-error {{can reach the end of its body without a return, where its _Post is not proven}}

void from_empty(struct heap *s, int n) _Pre(1 <= n && n <= 9)
    _Post(s->a[1 ... s->len] < n) {
  int k = 0;
  for (int i = 0; i < n; i++) {
    _Invariant(0 <= k && k <= i && s->a[1 ... k] < n);
    if (s->other[i])
      s->a[++k] = i;
  }
  s->len = k;
}
void from_nothing(struct heap *s, int n) _Pre(1 <= n && n <= 9)
    _Post(s->a[0 ... s->len] < n) { // expected-note 0+ {{}}
  s->len = 0;
} // expected-error {{can reach the end of its body without a return, where its _Post is not proven}}
void from_empty_past(struct heap *s, int n) _Pre(1 <= n && n <= 9) {
  int k = 0;
  for (int i = 0; i < n; i++) {
    _Invariant(0 <= k && k <= i && s->a[1 ... k + 1] < n); // expected-error {{cannot prove}} expected-note 0+ {{}}
    if (s->other[i])
      s->a[++k] = i;
  }
}

void sift(struct heap *s, int n) _Pre(s->a[1 ... s->len] < n)
    _Post(s->a[1 ... s->len] < n) _Writes(s->a[1 ... s->len]);
int call_keeps(struct heap *s, const int *__counted_by(n) t, int n)
    _Pre(1 <= s->len && s->len < s->top && s->a[1 ... s->len] < n && s->a[s->top ... 9] < n) {
  sift(s, n);
  return t[s->a[s->len]] + t[s->a[s->top]];
}
int call_past(struct heap *s, const int *__counted_by(n) t, int n)
    _Pre(1 <= s->len && s->len < 9 && s->a[1 ... s->len] < n) {
  sift(s, n);
  return t[s->a[s->len + 1]]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
void call_unproven(struct heap *s, int n) {
  sift(s, n); // expected-error {{cannot prove 's->a[1 ... s->len] < n'}} expected-note 0+ {{}}
}
void spoil(struct heap *s) _Writes(s->a[1 ... s->len]);
int call_apart(struct heap *s, const int *__counted_by(n) t, int n)
    _Pre(s->len < s->top && s->a[s->top ... 9] < n) {
  spoil(s);
  return t[s->a[s->top]];
}
int call_overlaps(struct heap *s, const int *__counted_by(n) t, int n)
    _Pre(1 <= s->len && s->len <= s->top && s->a[s->top ... 9] < n) {
  spoil(s);
  return t[s->a[s->top]]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
void set_len(struct heap *s) _Writes(s);
int call_moves_end(struct heap *s, const int *__counted_by(n) t, int n)
    _Pre(1 <= s->len && s->a[1 ... s->len] < n) {
  set_len(s);
  return s->len < 1 ? 0 : t[s->a[1]]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
void touch(int *p) _Writes(p);
int call_elsewhere(struct heap *s, int *p, const int *__counted_by(n) t, int n)
    _Pre(1 <= s->len && s->a[1 ... s->len] < n) {
  touch(p);
  return s->len < 1 ? 0 : t[s->a[1]];
}
int call_overlaps_kept(struct heap *s, const int *__counted_by(n) t, int n)
    _Pre(s->a[1 ... s->len] < n && s->a[s->top ... 9] < n) {
  sift(s, n);
  return t[s->a[s->top]];
}
int call_overlaps_less(struct heap *s, const int *__counted_by(n) t, int n)
    _Pre(n <= 9 && s->a[1 ... s->len] < n + 1 && s->a[s->top ... 9] < n) {
  sift(s, n + 1);
  return t[s->a[s->top]]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
int call_overlaps_alias(struct heap *s, struct heap *q, const int *__counted_by(n) t, int n)
    _Pre(s->a[1 ... s->len] < n && q->a[q->top ... 9] < n) {
  sift(s, n);
  return t[q->a[q->top]];
}
void anything(void);
int call_anything(struct heap *s, const int *__counted_by(n) t, int n)
    _Pre(1 <= s->len && s->a[1 ... s->len] < n) {
  anything();
  return t[s->a[1]]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}

void writes_in(struct heap *s) _Writes(s->a[1 ... s->len]) {
  for (int i = 1; i <= s->len; i++)
    s->a[i] = 0;
}
void writes_past(struct heap *s) _Writes(s->a[1 ... s->len]) { // expected-note 0+ {{}}
  for (int i = 0; i <= s->len; i++)
    s->a[i] = 0; // expected-error {{_Writes}}
}
void writes_len(struct heap *s) _Writes(s->a[1 ... s->len]) {
  s->len = 3; // expected-error {{may store through memory its _Writes does not list}}
}
void writes_calls(struct heap *s) _Pre(s->len < 9) _Writes(s->a[1 ... s->len + 1]) {
  spoil(s);
  s->a[s->len + 1] = 0;
}
void writes_calls_past(struct heap *s) _Pre(1 <= s->len) _Writes(s->a[2 ... s->len]) { // expected-note 0+ {{}}
  spoil(s); // expected-error {{_Writes}}
}
void writes_calls_all(struct heap *s) _Writes(s->a[1 ... s->len]) {
  set_len(s); // expected-error {{may store through memory its _Writes does not list}}
}
void writes_other(struct heap *s, struct heap *q) _Writes(s->a[1 ... s->len]) {
  q->a[1] = 0; // expected-error {{may store through memory its _Writes does not list}}
}

int joined(struct heap *s, const int *__counted_by(n) t, int n, int c)
    _Pre(1 <= s->len && 1 <= n && s->a[1 ... s->len] < n) {
  if (c)
    s->a[1] = 0;
  else
    s->other[1] = 4;
  return t[s->a[s->len]];
}
int joined_one(struct heap *s, const int *__counted_by(n) t, int n, int c)
    _Pre(1 <= s->len && 1 <= n && s->a[1 ... s->len] < n) {
  if (c)
    s->a[1] = 9;
  return t[s->a[1]]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
int loop_reads(const struct heap *s, const int *__counted_by(n) t, int n)
    _Pre(s->a[1 ... s->len] < n) {
  int sum = 0;
  for (int i = 1; i <= s->len; i++)
    sum += t[s->a[i]] & 1;
  return sum;
}
int loop_reads_past(const struct heap *s, const int *__counted_by(n) t, int n)
    _Pre(s->len < 9 && s->a[1 ... s->len] < n) {
  int sum = 0;
  for (int i = 1; i <= s->len + 1; i++)
    sum += t[s->a[i]] & 1; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
  return sum;
}
int local_struct(const int *__counted_by(n) t, int n, int c) _Pre(1 <= n) {
  struct heap h = {2, 0, {9}, {0}};
  h.a[1] = 0;
  h.a[2] = 0;
  sift(&h, n);
  if (c)
    return t[h.a[h.len]];
  return t[h.a[0]]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
void unsafe_store(struct heap *s, int *p, int n)
    _Pre(1 <= s->len && s->a[1 ... s->len] < n)
    _Post(s->a[1 ... s->len] < n) { // expected-note 0+ {{}}
  __unsafe { *p = 100; }
} // expected-error {{can reach the end of its body without a return, where its _Post is not proven}}

struct bytes {
  int len;
  unsigned char c[10];
} _Invariant(0 <= len && len <= 9 && c[] <= 255);
void compound_float(struct bytes *s) _Writes(s->c[1 ... 3]) {
  s->c[2] += 2.0f;
}
void compound_float_past(struct bytes *s) _Writes(s->c[1 ... 3]) {
  s->c[7] += 2.0f; // expected-error {{each element this store may change is in 's->c[1 ... 3]'}}
}
void compound_complex_past(struct bytes *s) _Writes(s->c[1 ... 3]) {
  s->c[7] += 1.0i; // expected-error {{each element this store may change is in 's->c[1 ... 3]'}}
}
void bytes_kept(struct bytes *s, const int *__counted_by(n) t, int n)
    _Pre(1 <= n && s->c[0 ... 9] < n) {
  s->c[1] = 0;
  (void)t[s->c[2]];
  s->c[1] = 255;
  (void)t[s->c[2]];
  (void)t[s->c[1]]; // expected-error {{Safe C cannot prove 's->c[1] < n'}} expected-note 0+ {{}}
}

void writes_wide(struct heap *x) _Writes(x->a[0 ... 9]);
void writes_wide_array(struct heap x[1]) _Writes(x->a[0 ... 9]);
void writes_wide_read(struct heap *x, const int *__counted_by(1) k) _Writes(x->a[0 ... *k]);
void calls_wide(struct heap *s) _Writes(s->a[1 ... 3]) {
  writes_wide(s); // expected-error {{each element this call may change is in 's->a[1 ... 3]'}}
}
void calls_wide_array(struct heap *s) _Writes(s->a[1 ... 3]) {
  writes_wide_array(s); // expected-error {{each element this call may change is in 's->a[1 ... 3]'}}
}
void calls_wide_read(struct heap *s, const int *__counted_by(1) k) _Writes(s->a[1 ... 3]) {
  writes_wide_read(s, k); // expected-error {{each element this call may change is in 's->a[1 ... 3]'}}
}
void array_param_writes(struct heap s[1]) _Writes(s->a[1 ... 3]) {
  s->a[7] = 9; // expected-error {{each element this store may change is in 's->a[1 ... 3]'}}
}
