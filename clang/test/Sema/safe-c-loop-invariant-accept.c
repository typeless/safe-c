// Facts a loop keeps because the user states them with '_Invariant(cond);' at
// the top level of its body, proven there on each arrival. Nothing is reported.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s
// expected-no-diagnostics

typedef __SIZE_TYPE__ size_t;

struct state {
  const unsigned char *__counted_by(inlen) in;
  size_t inlen;
  size_t incnt;
} _Invariant(incnt <= inlen);

// A field stored with a value from a range, which no test in the loop names.
struct ring { int slots[16]; unsigned head; };
int next_step(void);
int ring_jump(struct ring *r, unsigned n) {
  int sum = 0;
  r->head = 0;
  while (n--) {
    _Invariant(r->head <= 15);
    sum += r->slots[r->head];
    r->head = (unsigned)(next_step() & 7) + 8;
  }
  return sum;
}

int next_chunk(void);
int chunk_len(void);

// A bound set on an earlier pass of the loop.
int palette_alpha(void) {
  unsigned char palette[1024] = {0};
  unsigned pal_len = 0;
  for (;;) {
    _Invariant(pal_len <= 256);
    int type = next_chunk();
    unsigned length = (unsigned)chunk_len();
    if (type == 0) {
      if (length > 768)
        return -1;
      pal_len = length / 3;
    } else if (type == 1) {
      if (length > pal_len)
        return -1;
      for (unsigned i = 0; i < length; ++i)
        palette[i * 4 + 3] = 255;
    } else
      return palette[3];
  }
}

// After an exit test written before it, as in R7's example.
int next_char(void);
int scan_until_nul(const char *__counted_by(len) buf, int len) {
  int i = 0;
  if (len < 1)
    return 0;
  for (;;) {
    int c = next_char();
    if (!c)
      break;
    _Invariant(0 <= i && i < len);
    if (buf[i] == c)
      return i;
    if (i + 1 >= len)
      break;
    i++;
  }
  return -1;
}

// A do-while and a switch in the body, each keeping the bound.
int do_while_wrap(unsigned k) {
  int a[4] = {0};
  unsigned i = 0;
  int s = 0;
  do {
    _Invariant(i <= 3);
    s += a[i];
    i = i + 1;
    if (i > 3)
      i = 0;
  } while (k--);
  return s;
}

int case_reset(unsigned k) {
  int a[4] = {0};
  unsigned i = 0;
  int s = 0;
  while (k--) {
    switch (k & 3) {
    case 1:
      i = 3;
      break;
    default:
      i = 0;
      break;
    }
    _Invariant(i <= 3);
    s += a[i];
  }
  return s;
}

// An atom '!=' bounds the head's join as '<' does.
int skip_four(unsigned k) {
  int a[4] = {0};
  unsigned i = 0;
  int s = 0;
  while (k--) {
    _Invariant(i != 4 && i <= 4);
    s += a[i];
    i = 1;
  }
  return s;
}

// In __unsafe code the invariant is trusted, as the other contracts are.
int trusted(unsigned i) {
  int a[4] = {0};
  __unsafe {
    for (;;) {
      _Invariant(i <= 3);
      break;
    }
  }
  return a[i];
}

struct slots {
  int len;
  int a[573];
} _Invariant(0 <= len);
int odd(int n) _Writes();
int stated_bound_after_loop(struct slots *s, int n) _Pre(3 < n) {
  int last = -1, count = 0, top = 573;
  for (int i = 0; i < n; i++)
    if (odd(i)) {
      ++count;
      last = i;
    }
  s->len = count;
  while (s->len > 0 && top > 2) {
    _Invariant(0 < top);
    s->len--;
    top -= 2;
  }
  s->a[--top] = 1;
  return last;
}
