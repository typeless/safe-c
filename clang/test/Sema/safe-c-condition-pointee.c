// A _Pre or _Post may name what a pointer parameter leads to: '*p' or 'p->f'.
// A _Pre is about the value at the call, a _Post about the value at the return.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -mllvm -safe-c-ownership=false -verify %s

typedef __SIZE_TYPE__ size_t;

struct parser { unsigned next; int other; };

int reads(const struct parser *p, const char *__counted_by(n) s, unsigned n)
    _Pre(p->next < n) { // expected-note 0+ {{the '_Pre' is here}}
  return s[p->next];
}
int reads_past(const struct parser *p, const char *__counted_by(n) s,
               unsigned n) _Pre(p->next <= n) {
  return s[p->next]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
void opaque(struct parser *p);
int reads_late(struct parser *p, const char *__counted_by(n) s, unsigned n)
    _Pre(p->next < n) {
  opaque(p);
  return s[p->next]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
int proves(struct parser *p, const char *__counted_by(n) s, unsigned n) {
  return p->next < n ? reads(p, s, n) : 0;
}
int proves_local(const char *__counted_by(n) s, unsigned n) {
  struct parser p = {0, 0};
  return n > 0 ? reads(&p, s, n) : 0;
}
int not_proven(struct parser *p, const char *__counted_by(n) s, unsigned n) {
  return reads(p, s, n); // expected-error {{Safe C cannot prove 'p->next < n', which 'reads' requires}} expected-note {{check it before the call}}
}
int changed(struct parser *p, const char *__counted_by(n) s, unsigned n) {
  if (p->next >= n)
    return 0;
  p->next++;
  return reads(p, s, n); // expected-error {{Safe C cannot prove 'p->next < n', which 'reads' requires}} expected-note {{check it before the call}}
}

void begins(struct parser *p) _Post(p->next == 0) { p->next = 0; }
void begins_not(struct parser *p) _Post(p->next == 0) {
  p->next = 1;
} // expected-error {{'begins_not' can reach the end}}
int after(struct parser *p, const char *__counted_by(n) s, unsigned n) {
  begins(p);
  return n > 0 ? s[p->next] : 0;
}
int after_past(struct parser *p, const char *__counted_by(n) s, unsigned n) {
  begins(p);
  return s[p->next]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
int after_other(struct parser *p, struct parser *q,
                const char *__counted_by(n) s, unsigned n) {
  begins(p);
  return n > 0 ? s[q->next] : 0; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}

void moves(size_t *at, size_t n) _Pre(*at + 4 <= n) _Post(*at <= n) {
  *at += 4;
}
void moves_past(size_t *at, size_t n) _Pre(*at + 4 <= n) _Post(*at <= n) {
  *at += 5;
} // expected-error {{'moves_past' can reach the end}}
char at_end(const char *__counted_by(n) s, size_t n) {
  size_t i = 0;
  if (n < 5)
    return 0;
  moves(&i, n);
  return i < n ? s[i] : 0;
}
char at_end_past(const char *__counted_by(n) s, size_t n) {
  size_t i = 0;
  if (n < 5)
    return 0;
  moves(&i, n);
  return s[i]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}

int keeps(struct parser *p, unsigned n) _Pre(p->next <= n)
    _Post(p->next + return <= n) {
  unsigned left = n - p->next;
  if (left > 100)
    left = 100;
  return (int)left;
}

void wild(struct parser *p) _Post(p->next == 0) {
  static _Thread_local struct parser q;
  p = &q; // expected-error {{'p' is named in the _Post of 'wild', a promise about the value the caller passed, so the body may not assign it}}
  p->next = 0;
}

extern void (*_Nonnull fp)(struct parser *p, unsigned n) _Pre(p->next < n); // expected-note {{the '_Pre' is here}}
void through(struct parser *p, unsigned n) {
  if (p->next < n)
    fp(p, n);
  fp(p, n); // expected-error {{Safe C cannot prove 'p->next < n', which 'fp' requires}} expected-note {{check it before the call}}
}

struct out { unsigned used, room; };
int grows(struct out *z, unsigned n)
    _Post(return == 0 || z->used + n <= z->room) { // expected-note {{the function promises it here}}
  if (n > z->room)
    return 0;
  if (z->used > z->room - n)
    return n == 7; // expected-error {{Safe C cannot prove}} expected-note {{}}
  return 1;
}
int grows_always(struct out *z, unsigned n) _Post(return == 0 || z->used + n <= z->room);
void puts1(struct out *z, char *__counted_by(room) to, unsigned room, unsigned n)
    _Pre(room == z->room) {
  if (n == 0)
    return;
  if (grows_always(z, n) && room == z->room)
    to[z->used] = 0;
}
void puts_untested(struct out *z, char *__counted_by(room) to, unsigned room, unsigned n)
    _Pre(room == z->room) {
  if (n == 0)
    return;
  grows_always(z, n);
  if (room == z->room)
    to[z->used] = 0; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
void puts_past(struct out *z, char *__counted_by(room) to, unsigned room, unsigned n)
    _Pre(room == z->room) {
  if (grows_always(z, n) && room == z->room)
    to[z->used] = 0; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
void puts_stale(struct out *z, char *__counted_by(room) to, unsigned room, unsigned n)
    _Pre(room == z->room) {
  if (n == 0)
    return;
  int ok = grows_always(z, n);
  z->used++;
  if (ok && room == z->room)
    to[z->used] = 0; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}

struct bits { unsigned f : 3; volatile unsigned v; _Atomic unsigned a; int *q; struct parser in; struct parser *to; union { int u; int w; } un; };
void b1(struct bits *b) _Pre(b->f < 3); // expected-error {{it is a bit-field}}
void b2(struct bits *b) _Pre(b->v < 3); // expected-error {{it is volatile or atomic}}
void b3(struct bits *b) _Pre(b->a < 3); // expected-error {{it is volatile or atomic}}
void b4(struct bits *b) _Pre(b->q < 3); // expected-error {{'b->q' is not an integer}} expected-warning 0+ {{}}
void b5(struct bits *b) _Pre(b->to->next < 3); // expected-error {{cannot be in a '_Pre'}}
void b6(struct bits *b) _Pre(b->un.u < 3); // expected-error {{cannot be in a '_Pre'}}
void b7(struct parser *_Nullable p) _Pre(p->next < 3); // expected-error {{'p->next' cannot be in a '_Pre': its pointer may be null}} expected-error 0+ {{}}
void b8(volatile int *p) _Pre(*p < 3); // expected-error {{it is volatile or atomic}}
void b9(volatile struct parser *p) _Pre(p->next < 3); // expected-error {{it is volatile or atomic}}
void b10(int **p) _Pre(**p < 3); // expected-error {{cannot be in a '_Pre'}}
struct held { int *p; int lock; int g; } _Invariant(p->x < 3); // expected-error 1+ {{}}

void agree(struct parser *p, unsigned *n) _Pre(p->next < *n);
void agree(struct parser *q, unsigned *m) _Pre(*m > q->next);
void differ(struct parser *p, unsigned *n) _Pre(p->next < *n); // expected-note {{previous}}
void differ(struct parser *p, unsigned *n) _Pre(p->other < *n); // expected-error {{conflicting types for 'differ'}} expected-warning 0+ {{}}
struct _Capability("mutex") mtx { int state; };
struct shared { struct mtx m; unsigned n _Guarded_by(m); };
void held(struct shared *s) _Post(s->n == 0); // expected-error {{'s->n' cannot be in a '_Post': it is held under a lock}}

// What a pointer leads to may be the memory another parameter leads to.
void both(unsigned *a, unsigned *b) _Pre(*a < 4) _Post(*a < 4) {
  *b = 7;
} // expected-error {{'both' can reach the end}}
void takes_address(unsigned *a) _Post(*a == 0) {
  unsigned **pp = &a; // expected-error {{'a' is named in the _Post of 'takes_address'}}
  (void)pp;
  *a = 0;
}

// Room made only where there is too little is room after the branches meet.
struct text {
  char *_Nullable __counted_by_or_null(size) p;
  int size;
  int used;
} _Invariant(0 <= used && 0 <= size);
int more(struct text *t, int n) _Post(return == 0 || t->used + n <= t->size);
int append(struct text *t, char c) {
  if (t->used >= t->size)
    if (!more(t, 1))
      return 0;
  if (!t->p)
    return 0;
  t->p[t->used++] = c;
  return 1;
}
int append_all(struct text *t, int used, int n) _Pre(0 <= used && 0 < n) {
  if (n > t->size - used) {
    t->used = used;
    if (!more(t, n))
      return 0;
    used = t->used;
  }
  char *_Nullable p = t->p;
  if (!p)
    return 0;
  p[used + n - 1] = 0;
  t->used = used + n;
  return 1;
}
int append_past(struct text *t, int used, int n) _Pre(0 <= used && 0 < n) {
  if (n > t->size - used) {
    t->used = used;
    if (!more(t, n))
      return 0;
    used = t->used;
  }
  char *_Nullable p = t->p;
  if (!p)
    return 0;
  p[used + n] = 0; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
  return 1;
}
int append_unasked(struct text *t, int used, int n) _Pre(0 <= used && 0 < n) {
  if (n > t->size - used) {
    t->used = used;
    more(t, n);
    used = t->used;
  }
  char *_Nullable p = t->p;
  if (!p)
    return 0;
  p[used + n - 1] = 0; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
  return 1;
}
int append_less(struct text *t, int used, int n) _Pre(0 <= used && 0 < n) {
  if (n > t->size - used + 1) {
    t->used = used;
    if (!more(t, n))
      return 0;
    used = t->used;
  }
  char *_Nullable p = t->p;
  if (!p)
    return 0;
  p[used + n - 1] = 0; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
  return 1;
}
int append_stale(struct text *t, int used, int n) _Pre(0 <= used && 0 < n) {
  int was = used;
  if (n > t->size - used) {
    t->used = 0;
    if (!more(t, n))
      return 0;
    used = t->used;
  }
  char *_Nullable p = t->p;
  if (!p)
    return 0;
  p[was + n - 1] = 0; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
  return 1;
}
int append_at_size(struct text *t, int used) _Pre(0 <= used) {
  if (used > t->size) {
    t->used = used;
    if (!more(t, 1))
      return 0;
    used = t->used;
  }
  char *_Nullable p = t->p;
  if (!p)
    return 0;
  p[used] = 0; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
  return 1;
}
int has(struct text *t, int n) _Post(return == 0 || t->used + n <= t->size);
int nearly(struct text *t, int n) _Post(return == 0 || t->used + n <= t->size + 1);
int append_checked(struct text *t, int n) _Pre(0 < n) {
  if (!has(t, n))
    if (!more(t, n))
      return 0;
  char *_Nullable p = t->p;
  if (!p)
    return 0;
  p[t->used + n - 1] = 0;
  return 1;
}
int append_nearly(struct text *t, int n) _Pre(0 < n) {
  if (!nearly(t, n))
    if (!more(t, n))
      return 0;
  char *_Nullable p = t->p;
  if (!p)
    return 0;
  p[t->used + n - 1] = 0; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
  return 1;
}
int read_code(const char *__null_terminated s, unsigned long *code);
int put_code(char *__counted_by(size) out, unsigned long size, unsigned long *pos) _Pre(*pos + 2 <= size) {
  unsigned long code = 0;
  char *__bidi_indexable p = out + *pos;
  if (!read_code("1", &code))
    return 0;
  p[1] = (char)code;
  return 1;
}
int put_code_past(char *__counted_by(size) out, unsigned long size, unsigned long *pos) _Pre(*pos + 2 <= size) {
  unsigned long code = 0;
  char *__bidi_indexable p = out + *pos;
  if (!read_code("1", &code))
    return 0;
  p[2] = (char)code; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
  return 1;
}
int put_code_late(char *__counted_by(size) out, unsigned long size, unsigned long *pos) _Pre(*pos + 2 <= size) {
  unsigned long code = 0;
  if (!read_code("1", &code))
    return 0;
  out[*pos] = (char)code; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
  return 1;
}
int put_either(char *__counted_by(size) out, unsigned long size, unsigned long *pos, unsigned long n) {
  unsigned long local = 0;
  unsigned long *q = n ? pos : &local;
  if (*q >= size)
    return 0;
  local = n;
  out[*q] = 1; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
  return 1;
}
