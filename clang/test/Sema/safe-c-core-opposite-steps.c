// A loop that adds a variable step to a pointer or an index and takes the same
// step from what is left keeps their sum, so the pointer stays in the buffer.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

typedef unsigned char u8;
typedef __SIZE_TYPE__ size_t;

void fill(u8 *__counted_by(n) p, size_t n) _Writes(p);

void whole(u8 *__counted_by(n) p, size_t n) {
  u8 *__indexable q = p;
  size_t left = n;
  while (left) {
    size_t k = left < 2048 ? left : 2048;
    fill(q, k);
    q += k;
    left -= k;
  }
}

void from(u8 *__counted_by(n) p, size_t n, size_t at, size_t b)
    _Pre(n <= 100000 && at <= n && b <= n - at) {
  u8 *__indexable q = p + at;
  size_t left = b;
  while (left) {
    size_t k = left < 2048 ? left : 2048;
    fill(q, k);
    q += k;
    left -= k;
  }
}

void index_kept(u8 *__counted_by(n) p, size_t n) {
  size_t i = 0, left = n;
  while (left) {
    size_t k = left < 64 ? left : 64;
    fill(p + i, k);
    i += k;
    left -= k;
  }
}

void row(u8 *__counted_by(w * h) p, int w, int h)
    _Pre(0 <= w && w <= 4096 && 0 <= h && h <= 4096) {
  size_t b = w;
  for (int r = 0; r < h; r++) {
    u8 *__indexable q = p + (h - r - 1) * b;
    size_t left = b;
    while (left) {
      size_t k = left < 2048 ? left : 2048;
      fill(q, k);
      q += k;
      left -= k;
    }
  }
}

void one_short(u8 *__counted_by(n) p, size_t n) {
  u8 *__indexable q = p;
  size_t left = n;
  while (left) {
    size_t k = left < 2048 ? left : 2048;
    fill(q, k + 1); // expected-error {{cannot prove}} expected-note 0+{{}}
    q += k;
    left -= k;
  }
}

void starts_past(u8 *__counted_by(n) p, size_t n) {
  if (n < 1 || n > 100000)
    return;
  u8 *__indexable q = p + 1;
  size_t left = n;
  while (left) {
    size_t k = left < 2048 ? left : 2048;
    fill(q, k); // expected-error {{cannot prove}} expected-note 0+{{}}
    q += k;
    left -= k;
  }
}

void other_step(u8 *__counted_by(n) p, size_t n) {
  u8 *__indexable q = p;
  size_t left = n;
  while (left) {
    size_t k = left < 2048 ? left : 2048;
    size_t less = k / 2;
    fill(q, k); // expected-error {{cannot prove}} expected-note 0+{{}}
    q += k;
    left -= less;
  }
}

void step_may_wrap(u8 *__counted_by(n) p, size_t n, size_t k) {
  u8 *__indexable q = p;
  size_t left = n;
  while (left) {
    fill(q, 1); // expected-error {{cannot prove}} expected-note 0+{{}}
    q += k; // expected-error {{cannot prove}} expected-note 0+{{}}
    left -= k;
  }
}

void one_arm_differs(u8 *__counted_by(n) p, size_t n, int c) {
  u8 *__indexable q = p;
  size_t left = n;
  while (left) {
    size_t k = left < 2048 ? left : 2048;
    fill(q, k); // expected-error {{cannot prove}} expected-note 0+{{}}
    q += k;
    if (c)
      left -= k;
    else
      left -= 1;
  }
}

void one_way_round_differs(u8 *__counted_by(n) p, size_t n, int c) {
  u8 *__indexable q = p;
  size_t left = n;
  while (left) {
    size_t k = left < 2048 ? left : 2048;
    fill(q, k); // expected-error {{cannot prove}} expected-note 0+{{}}
    q += k;
    if (c) {
      left -= k;
      continue;
    }
    left -= 1;
  }
}
