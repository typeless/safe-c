// _Take of a counted owner: the place holds null after it, a nullable place's
// count stays as it was, and the result has the bounds the count gave.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -mllvm -safe-c-ownership=false -verify %s

typedef __SIZE_TYPE__ size_t;
void release(void *_Owned _Nullable __sized_by_or_null(0) p);
void release_one(void *_Owned _Nullable p);

struct buf {
  size_t cap;
  size_t len;
  char *_Owned _Nullable __counted_by(cap) data;
} _Invariant(len <= cap);

void count_stays(struct buf *b) { release(_Take(b->data)); }

int count_is_not_zero(struct buf *b) {
  int one[1] = {0};
  release(_Take(b->data));
  return one[b->cap]; // expected-error {{Safe C cannot prove 'b->cap < 1'}} expected-note {{}}
}

char first(struct buf *b) {
  if (b->cap < 1)
    return 0;
  char *_Owned _Nullable __bidi_indexable p = _Take(b->data);
  return p ? p[0] : 0;
}

char past(struct buf *b) {
  if (b->cap != 1)
    return 0;
  char *_Owned _Nullable __bidi_indexable p = _Take(b->data);
  return p ? p[1] : 0; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

void one_element(struct buf *b) {
  if (b->cap)
    release_one(_Take(b->data));
}

void no_element(struct buf *b) {
  release_one(_Take(b->data)); // expected-error {{points to a whole element}} expected-note {{}}
}
