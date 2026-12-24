// Indexes by a constant times a variable: the product is followed through a constant added to it, and through a bound
// stated as a product.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

typedef __SIZE_TYPE__ size_t;

void odd(char *__counted_by(2 * m) q, size_t m, size_t i) {
  if (m > 1000)
    return;
  if (i < m)
    q[2 * i + 1] = 0;
}

void odd_past(char *__counted_by(2 * m) q, size_t m, size_t i) {
  if (m > 1000)
    return;
  if (i < m)
    q[2 * i + 2] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void room(char *__counted_by(n) q, size_t n, size_t m, size_t i) {
  if (m > 1000 || n < 2 * m)
    return;
  if (i < m) {
    q[2 * i] = 0;
    q[2 * i + 1] = 0;
  }
}

void room_past(char *__counted_by(n) q, size_t n, size_t m, size_t i) {
  if (m > 1000 || n < 2 * m)
    return;
  if (i <= m)
    q[2 * i] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void room_wraps(char *__counted_by(n) q, size_t n, size_t m, size_t i) {
  if (n < 2 * m)
    return;
  if (i < m)
    q[2 * i] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void room_loop(char *__counted_by(n) q, size_t n, size_t m) {
  if (m > 1000 || n < 3 * m)
    return;
  for (size_t i = 0; i < m; i++)
    q[3 * i + 2] = 0;
}

void row(char *__counted_by(n) q, size_t n, size_t h, size_t j) {
  if (h > 1000 || n < 7 * h || j >= h)
    return;
  for (size_t i = 0; i < 7; i++)
    q[j * 7 + i] = 0;
}

void row_past(char *__counted_by(n) q, size_t n, size_t h, size_t j) {
  if (h > 1000 || n < 7 * h || j >= h)
    return;
  for (size_t i = 0; i < 8; i++)
    q[j * 7 + i] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

void too_wide_a_factor(char *__counted_by(4) q, unsigned __int128 x) {
  q[10] = 0; // expected-error {{cannot prove}} expected-note 0+ {{}}
  unsigned __int128 y = x * ~(unsigned __int128)0;
}
