// A buffer that may be null has, where it is not, the size it was allocated
// with, also where that size is computed again and may wrap: both computations
// are one value of the same operands. An operand that changes between them is
// another.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

typedef __SIZE_TYPE__ size_t;
__attribute__((alloc_size(1))) void *_Nullable get(size_t n) _Writes();
void clear(void *__sized_by(n) p, size_t n);
struct grid {
  int w, h;
};

int params(int w, int h, int k) {
  short *_Nullable __indexable m = 0;
  if (k)
    m = get(w * h * sizeof(short));
  if (m == 0)
    return 0;
  clear(m, w * h * sizeof(short));
  return 1;
}

int fields(struct grid *g, int k) {
  if (g->w < 0 || g->h < 0)
    return 0;
  short *_Nullable __indexable m = 0;
  if (k)
    m = get(g->w * g->h * sizeof(short));
  if (m == 0)
    return 0;
  clear(m, g->w * g->h * sizeof(short));
  return 1;
}

int changed(int w, int h, int k) {
  short *_Nullable __indexable m = 0;
  if (k)
    m = get(w * h * sizeof(short));
  if (m == 0)
    return 0;
  ++h;
  clear(m, w * h * sizeof(short)); // expected-error {{holds as much as the size or count passed with it}} expected-note {{compare the size}}
  return 1;
}

int other_arm(int w, int h, int k) {
  short *_Nullable __indexable m = 0;
  if (k)
    m = get(w * h * sizeof(short));
  else
    ++w;
  if (m == 0)
    return 0;
  clear(m, w * h * sizeof(short)); // expected-error {{holds as much as the size or count passed with it}} expected-note {{compare the size}}
  return 1;
}
