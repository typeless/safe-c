// Writes in a row to one struct are checked against its _Invariant after the
// last of them. Until then nothing is known from the invariant of that type,
// and a call, a copy, a branch, a return, an atomic or volatile access and
// another pointer to the type end the row.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -Wno-unused-value -verify %s

struct ring {
  unsigned pos, len;
  char buf[64];
} _Invariant(pos + len <= 63); // expected-note 0+{{the invariant is written here}}

struct window {
  unsigned start, ahead, used;
  unsigned half;
  unsigned long size;
  unsigned char *__counted_by(size) data;
} _Invariant(start + ahead <= size && size == 2 * half && half <= 32768); // expected-note 0+{{the invariant is written here}}

void other(void);

void step(struct ring *r) {
  if (r->len > 0) {
    r->pos++;
    r->len--;
  }
}
unsigned halve(struct ring *r) {
  if (r->pos <= r->len) {
    r->len -= r->pos;
    r->pos += r->pos;
  }
  return r->pos;
}
struct holder {
  struct ring r;
  long count;
};
void count_around(struct ring *r, struct holder *h) {
  r->pos = 0;
  h->count = 1;
  r->pos = 0;
}
void count_beside(struct holder *h) {
  if (h->r.len > 0) {
    h->r.pos++;
    h->count = 1;
    h->r.len--;
  }
}
void step_past(struct ring *r) {
  if (r->len > 0) {
    r->pos += 2;
    r->len--; // expected-error {{cannot prove 'r->pos + (r->len - 1) <= 63'}} expected-note {{check the new value first}}
  }
}
void step_twice(struct ring *r) {
  if (r->len > 1) {
    r->pos++;
    r->pos++;
    r->len -= 2;
  }
}
void step_twice_past(struct ring *r) {
  if (r->len > 1) {
    r->pos++;
    r->pos += 2;
    r->len -= 2; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  }
}
void step_empty(struct ring *r) {
  r->pos++;
  r->len--; // expected-error {{cannot prove}} expected-note {{check the new value first}}
}
void step_in_one(struct ring *r) {
  if (r->len > 0)
    r->pos++, r->len--;
}
void step_each(struct ring *r) {
  for (; r->len > 0; r->pos++, r->len--)
    r->buf[r->pos] = 0;
}
void step_local(void) {
  struct ring r = {3, 60, {0}};
  r.pos = 60;
  r.len = 3;
  r.buf[r.pos + r.len] = 0;
}
void step_local_past(void) {
  struct ring r = {3, 60, {0}};
  r.pos = 60;
  r.len = 4; // expected-error {{cannot prove}} expected-note {{check the new value first}}
}

void slide(struct window *w) {
  if (w->ahead > 0) {
    w->start++;
    w->used = 0;
    w->ahead--;
  }
}
void empty(struct window *w) {
  w->start += w->ahead;
  w->used = w->start;
  w->ahead = 0;
}
void empty_past(struct window *w) {
  w->start += w->ahead;
  w->used = w->start;
  w->ahead = 1; // expected-error {{cannot prove}} expected-note {{check the new value first}}
}

void read_after(struct ring *r) {
  r->pos = 0;
  r->len = 1;
  r->buf[r->pos + r->len] = 0;
}
void read_between(struct ring *r) {
  r->pos = 100;
  r->buf[r->pos] = 0; // expected-error {{cannot prove}} expected-note 0+{{}}
  r->pos = 0;
  r->len = 0;
}
void second_write(struct ring *r) {
  r->pos = 100;
  r->len = 0;
  r->buf[r->pos] = 0; // expected-error {{cannot prove}} expected-note 0+{{}}
  r->pos = 0;
}
void second_write_right(struct ring *r) {
  r->pos = 100;
  r->len = r->buf[r->pos]; // expected-error 2 {{cannot prove}} expected-note 0+{{}}
}

void copy(struct ring *to, struct ring *from) {
  from->pos = 100; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  *to = *from;
  from->pos = 0;
  from->len = 0;
}
void call(struct ring *r) {
  r->pos = 100; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  other();
  r->len = 0;
  r->pos = 0;
}
unsigned give(struct ring *r);
void call_right(struct ring *r) {
  r->pos = 100; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  r->len = give(r); // expected-error {{cannot prove}} expected-note {{check the new value first}}
}
void leave(struct ring *r, int c) {
  r->pos = 100; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  if (c)
    return;
  r->pos = 0;
}
void branch(struct ring *r, int c) {
  r->pos = 100; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  r->len = c ? 0 : 1;
}
char alias(struct ring *r, struct ring *q) {
  char c;
  r->pos = 100; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  c = q->buf[q->pos];
  r->pos = 0;
  return c;
}
void alias_write(struct ring *r, struct ring *q) {
  r->pos = 100; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  q->len = 0;
  r->pos = 0;
}
void moved(struct ring *r, struct ring *q) {
  r->pos = 100; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  r = q;
  r->pos = 0;
  r->len = 0;
}
void moved_by_address(struct ring *r, struct ring *q) {
  struct ring **at = &r;
  r->pos = 100; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  *at = q;
  r->pos = 0;
}
void ready(struct ring *r, _Atomic int *flag) {
  r->pos = 100; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  *flag = 1;
  r->pos = 0;
}
void device(struct ring *r, volatile int *port) {
  r->pos = 100; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  *port = 1;
  r->pos = 0;
}
void nested(struct ring *r) {
  r->pos = 100; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  r->len = r->pos = 0;
}
void statement(struct ring *r) {
  r->pos = 100; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  r->len = ({ other(); 0; });
}
struct two {
  struct ring a, b;
};
void parts(struct two *t) {
  t->a.pos = 100; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  t->b.len = 0;
  t->a.pos = 0;
  t->a.len = 0;
}
void part(struct two *t) {
  if (t->a.len > 0) {
    t->a.pos++;
    t->a.len--;
  }
}

struct bag {
  unsigned size, used, half;
  char *__counted_by(size) data;
} _Invariant(used <= size && size == 2 * half); // expected-note 0+{{the invariant is written here}}
void refill(struct bag *b, char *__counted_by(2 * n) data, unsigned n) _Pre(n <= 100);
void refill(struct bag *b, char *__counted_by(2 * n) data, unsigned n) {
  b->used = 0;
  b->half = n;
  b->data = data;
  b->size = 2 * n;
}
void refill_past(struct bag *b, char *__counted_by(2 * n) data, unsigned n) _Pre(1 <= n && n <= 100);
void refill_past(struct bag *b, char *__counted_by(2 * n) data, unsigned n) {
  b->used = 0;
  b->half = n;
  b->data = data;
  b->size = n; // expected-error {{cannot prove}} expected-note {{check the new value first}}
}
char *__counted_by(200) room(void);
void refill_call(struct bag *b) {
  b->used = 0;
  b->half = 1; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  b->data = room();
  b->size = 200; // expected-error {{cannot prove}} expected-note {{check the new value first}}
}

void labelled(struct ring *r, int c) {
  switch (c) {
  case 0:
    r->pos = 60;
    r->len = 3;
    break;
  case 1:
    r->pos = 60; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  case 2:
    r->len = 3;
    r->pos = 0;
  }
}
static struct ring shared;
void named(void) {
  shared.pos = 60;
  shared.len = 3;
}
void named_past(void) {
  shared.pos = 60;
  shared.len = 4; // expected-error {{cannot prove}} expected-note {{check the new value first}}
}
char named_alias(struct ring *r) {
  char c;
  shared.pos = 100; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  c = r->buf[r->pos];
  shared.pos = 0;
  return c;
}
void element(struct ring *__counted_by(2) r, int i) {
  r[0].pos = 100; // expected-error {{cannot prove}} expected-note {{check the new value first}}
  r[1].len = 0;
  r[0].pos = 0;
}
void size_only(struct ring *r, struct ring *q) {
  if (r->len > 0) {
    r->pos++;
    r->buf[0] = sizeof(q->pos);
    r->len--;
  }
}
