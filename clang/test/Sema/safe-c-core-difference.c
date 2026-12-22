// What a comparison says of a difference it says of the difference's operands,
// and a loop keeps the bound its comparison names on a counter that starts at
// a constant.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare -mllvm -safe-c-ownership=false %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

struct input {
  const unsigned char *__counted_by(length) bytes;
  unsigned long length, used;
} _Invariant(used <= length);

int room_for_four(struct input *s) {
  if (s->length - s->used < 4)
    return 0;
  int first = s->bytes[s->used++];
  return first + s->bytes[s->used++];
}

int below_last(const char *__counted_by(n) a, unsigned long n) {
  if (n < 1)
    return 0;
  unsigned long i = 0;
  while (i < n - 1)
    i++;
  return a[i];
}

int next_below(const char *__counted_by(n) a, unsigned long n) {
  unsigned long i = 0;
  if (i >= n)
    return 0;
  while (i + 1 < n)
    i++;
  return a[i];
}

int before_end(const char *__counted_by(n) a, unsigned long n) {
  if (n < 1)
    return 0;
  unsigned long i = 0;
  while (i < n)
    i++;
  return a[i - 1];
}

int may_wrap(const char *__counted_by(n) a, unsigned long n, unsigned long k) {
  if (n - k < 4)
    return 0;
  return a[k];
}
// CHECK: [[@LINE-2]]:10: error: Safe C cannot prove 'k < n'

int one_too_few(const char *__counted_by(n) a, unsigned long n,
                unsigned long k) {
  if (k > n || n - k < 4)
    return 0;
  return a[k + 4];
}
// CHECK: [[@LINE-2]]:10: error: Safe C cannot prove 'k + 4 < n'

int counted_past(const char *__counted_by(n) a, unsigned long n) {
  if (n < 1)
    return 0;
  unsigned long i = 0;
  while (i < n)
    i++;
  return a[i];
}
// CHECK: [[@LINE-2]]:10: error: Safe C cannot prove 'i < n'

int skipped_by_two(const char *__counted_by(n) a, unsigned long n) {
  if (n < 1)
    return 0;
  unsigned long i = 0;
  while (i < n - 1)
    i += 2;
  return a[i];
}
// CHECK: [[@LINE-2]]:10: error: Safe C cannot prove 'i < n'
