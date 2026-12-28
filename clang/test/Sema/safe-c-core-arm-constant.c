// Where branches meet, a value that one branch tested to be a constant is
// compared with a limit that the constant is within on that branch.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

typedef unsigned char u8;
typedef __SIZE_TYPE__ size_t;

struct buffer {
  u8 *__counted_by(size) at;
  size_t size;
  size_t used;
} _Invariant(used <= size && 0 < size);

void flush(struct buffer *b);
size_t input(void);

void put(struct buffer *b, u8 c) {
  if (b->used == b->size) {
    flush(b);
    if (b->used != 0)
      return;
  }
  b->at[b->used++] = c;
}

void put_each(struct buffer *b) {
  do {
    if (b->used == b->size) {
      flush(b);
      if (b->used != 0)
        return;
    }
    b->at[b->used++] = 1;
  } while (input());
}

void local(u8 *__counted_by(n) p, size_t n, size_t i) {
  if (n < 4 || i > n)
    return;
  if (i == n) {
    i = input();
    if (i != 3)
      return;
  }
  p[i] = 1;
}

void too_large(u8 *__counted_by(n) p, size_t n, size_t i) {
  if (n < 4 || i > n)
    return;
  if (i == n) {
    i = input();
    if (i != 4)
      return;
  }
  p[i] = 1; // expected-error {{cannot prove}} expected-note 0+{{}}
}

void not_constant(u8 *__counted_by(n) p, size_t n, size_t i) {
  if (n < 4 || i > n)
    return;
  if (i == n) {
    i = input();
    if (i > 4)
      return;
  }
  p[i] = 1; // expected-error {{cannot prove}} expected-note 0+{{}}
}

void may_be_empty(u8 *__counted_by(n) p, size_t n, size_t i) {
  if (i > n)
    return;
  if (i == n) {
    i = input();
    if (i != 0)
      return;
  }
  p[i] = 1; // expected-error {{cannot prove}} expected-note 0+{{}}
}
