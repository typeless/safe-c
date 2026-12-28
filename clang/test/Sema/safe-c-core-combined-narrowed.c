// `a | b` is 0 only where both are, but a narrower conversion of it may be 0
// where it is not. It is below each power of two that both are below.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -mllvm \
// RUN:   -safe-c-ownership=false -verify -verify-ignore-unexpected=note %s

int narrowed(int a, int b, const char *__counted_by(4) p) {
  unsigned char either = a | b;
  if (!either)
    return p[a]; // expected-error {{Safe C cannot prove '0 <= a && a < 4' for 'p[a]'}}
  return 0;
}
int narrowed_at_test(long a, long b, const char *__counted_by(4) p) {
  if (!(int)(a | b))
    return p[a]; // expected-error {{Safe C cannot prove '0 <= a && a < 4' for 'p[a]'}}
  return 0;
}
int not_narrowed(int a, int b, const char *__counted_by(4) p) {
  long either = a | b;
  if (!either)
    return p[a];
  return 0;
}
int of_bytes(unsigned char a, unsigned char b, const char *__counted_by(4) p) {
  unsigned char either = a | b;
  if (!either)
    return p[a];
  return 0;
}
int range(unsigned char a, unsigned char b, const char *__counted_by(256) p) {
  return p[a | b];
}
int range_past(unsigned char a, short b, const char *__counted_by(256) p) {
  return p[a | b]; // expected-error {{Safe C cannot prove '0 <= (a | b) && (a | b) < 256' for 'p[a | b]'}}
}
int range_signed(signed char a, signed char b, const char *__counted_by(256) p) {
  return p[128 + (a | b)];
}
