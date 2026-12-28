// A sum or a conversion that may wrap is one value of its operands, and
// wrapping it again to as many bits or fewer is wrapping once: (int)(x - 1u) is
// x - 1 where x is at least 1 and x - 1 fits. A wider result is not.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

typedef unsigned char u8;
void need(int m, int e) _Pre(m < e); // expected-note 0+{{'_Pre' is here}}

void fill(u8 *__counted_by(x) d, unsigned x) {
  if (x > 1000)
    return;
  for (int i = x - 1; i >= 0; --i)
    d[i] = 1;
}

void back(int x) {
  int i = x - 1u;
  if (x >= 1)
    need(i, x);
}

void unchecked(int x) {
  int i = x - 1u;
  need(i, x); // expected-error {{cannot prove 'i < x'}} expected-note {{check it before the call}}
}

int wider(const u8 *__counted_by(4) d, unsigned x) {
  if (x > 4)
    return 0;
  unsigned long long i = x - 1u;
  return d[i]; // expected-error {{cannot prove 'i < 4'}} expected-note 0+{{}}
}

int narrower_between(const u8 *__counted_by(1000) d, unsigned x) {
  if (x < 1 || x > 1000)
    return 0;
  unsigned i = (u8)(x + 255u);
  return i < x ? d[i] : d[x - 1];
}

int lost_bits(const u8 *__counted_by(x) d, unsigned x) {
  if (x < 1 || x > 1000)
    return 0;
  int i = (u8)(x - 1u);
  return d[i + 1]; // expected-error {{cannot prove}} expected-note 0+{{}}
}

int truth(const u8 *__counted_by(x) d, int x) {
  if (x < 1)
    return 0;
  int i = (_Bool)(x - 1u);
  return d[i]; // expected-error {{cannot prove}} expected-note 0+{{}}
}

int input(void);
char *_Nullable __sized_by_or_null(rows * width) grid(int rows, int width);
void each_row(void) {
  unsigned w = input(), h = input();
  if (w < 1 || h < 1 || w > 6 || h > 5) return;
  char *b = grid(h, w + 1);
  if (!b) return;
  for (int j = 0; j < h; ++j)
    for (int k = 0; k < w; ++k) b[(w + 1) * j + k] = 1;
}
void past_the_rows(void) {
  unsigned w = input(), h = input();
  if (w < 1 || h < 1 || w > 6 || h > 5) return;
  char *b = grid(h, w + 1);
  if (!b) return;
  for (int j = 0; j <= h; ++j)
    for (int k = 0; k < w; ++k)
      b[(w + 1) * j + k] = 1; // expected-error {{SC0031}} expected-note {{}}
}
