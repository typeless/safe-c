// With -safe-c-refuse-hard-index an index that a mask, a shift, a division or a
// remainder by a variable computes is in bounds only where constant ranges or a
// test of the index say so; without it, what the operation says of its operands
// is enough.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify=off %s
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -mllvm -safe-c-refuse-hard-index=true \
// RUN:   -DREFUSE -verify=refused %s
// off-no-diagnostics

int mask(int *__counted_by(n) p, unsigned n, unsigned x) {
  if (!n)
    return 0;
  unsigned i = x & (n - 1); // refused-note {{'x & (n - 1)' is a mask by a variable}}
  return p[i]; // refused-error {{Safe C cannot prove 'i < n' for 'p[i]'}}
}
int mask_direct(int *__counted_by(n) p, unsigned n, unsigned x) {
  if (!n)
    return 0;
  return p[x & (n - 1)]; // refused-error {{Safe C cannot prove '(x & (n - 1)) < n'}} refused-note {{is a mask by a variable}}
}
int remainder_by(int *__counted_by(n) p, unsigned n, unsigned x) {
  if (!n)
    return 0;
  return p[x % n]; // refused-error {{Safe C cannot prove 'x % n < n'}} refused-note {{'x % n' is a remainder by a variable}}
}
int quotient(int *__counted_by(n) p, unsigned n, unsigned x, unsigned k) {
  if (!k || x >= n)
    return 0;
  return p[x / k]; // refused-error {{Safe C cannot prove 'x / k < n'}} refused-note {{'x / k' is a division by a variable}}
}
int shifted(int *__counted_by(n) p, unsigned n, unsigned x, unsigned k) {
  if (k > 31 || x >= n)
    return 0;
  return p[x >> k]; // refused-error {{Safe C cannot prove 'x >> k < n'}} refused-note {{'x >> k' is a shift by a variable}}
}
int step(int *__counted_by(n) p, unsigned n, unsigned x) {
  if (!n)
    return 0;
  unsigned i = x;
  i &= n - 1; // refused-note {{'i &= n - 1' is a mask by a variable}}
  return p[i]; // refused-error {{Safe C cannot prove 'i < n' for 'p[i]'}}
}
int through_pointer(int *__counted_by(n) p, unsigned n, unsigned x) {
  if (!n)
    return 0;
  return *(p + x % n); // refused-error {{Safe C cannot prove}} refused-note {{is a remainder by a variable}}
}

int mask_tested(int *__counted_by(n) p, unsigned n, unsigned x) {
  unsigned i = x & (n - 1);
  if (i >= n)
    return -1;
  return p[i];
}
int tested_against_a_quotient(int *__counted_by(n) p, unsigned n, unsigned x,
                              unsigned m, unsigned k) {
  if (!k)
    return 0;
  unsigned lim = n / k, i = x & m;
  if (i < lim)
    return p[i];
  return 0;
}
int constant_mask(unsigned x) {
  int t[256] = {0};
  return t[x & 255];
}
int constant_in_a_variable(unsigned x) {
  int t[256] = {0};
  unsigned m = 255;
  return t[x & m];
}
int narrow_operand(unsigned char c, unsigned m, unsigned k) {
  int t[256] = {0};
  if (k > 7)
    return 0;
  return t[c & m] + t[c >> k] + t[1u << k];
}
int narrow_divisor(unsigned x, unsigned base) {
  int t[16] = {0};
  if (base < 2 || base > 16)
    return 0;
  return t[x % base];
}
int counter_used_again(int *__counted_by(n) p, unsigned n, unsigned k,
                       unsigned x) {
  if (k > 7 || n < 256)
    return 0;
  int s = 0;
  unsigned i;
  for (i = 0; i < (1u << k); i++)
    s += p[i];
  i = x % n; // refused-note {{'x % n' is a remainder by a variable}}
  return s + p[i]; // refused-error {{Safe C cannot prove 'i < n' for 'p[i]'}}
}
int probe(int *__counted_by(n) p, unsigned n, unsigned x) {
  if (!n)
    return 0;
  unsigned i = x & (n - 1); // refused-note 2{{'x & (n - 1)' is a mask by a variable}}
  if (i >= n)
    return 0;
  while (p[i])            // refused-error {{Safe C cannot prove 'i < n' for 'p[i]'}}
    i = (i + 1) & (n - 1); // refused-note 2{{'(i + 1) & (n - 1)' is a mask by a variable}}
  return p[i];             // refused-error {{Safe C cannot prove 'i < n' for 'p[i]'}}
}
int probe_tested(int *__counted_by(n) p, unsigned n, unsigned x) {
  unsigned i = x & (n - 1);
  while (i < n && p[i])
    i = (i + 1) & (n - 1);
  return i < n ? p[i] : 0;
}
int beside_a_quotient(int *__counted_by(n) p, unsigned n, unsigned x,
                      unsigned m, unsigned k) {
  if (!k)
    return 0;
  unsigned lim = n / k, i = x & m; // refused-note {{'n / k' is a division by a variable}}
  int s = 0;
  if (i < lim)
    s = p[i];
  if (lim)
    s += p[lim - 1]; // refused-error {{Safe C cannot prove}}
  return s;
}
void take(int *__counted_by(1) p);
void argument(int *__counted_by(n) p, unsigned n, unsigned x) {
  if (!n)
    return;
  take(p + x % n); // refused-error {{Safe C cannot prove}} refused-note {{compare the size or count}} refused-note {{'x % n' is a remainder by a variable}}
}
int in_unsafe(int *__counted_by(n) p, unsigned n, unsigned x) {
  if (!n)
    return 0;
  int s;
#ifdef REFUSE
  __unsafe { s = p[x % n]; }
#else
  s = p[x % n];
#endif
  return s;
}
