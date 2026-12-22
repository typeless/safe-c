// Two pointers that count from one address compare and subtract as their
// offsets do, where each is within its bounds. A pointer that may be null, or
// may be from another buffer, counts from no such address.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare -mllvm -safe-c-ownership=false %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;
typedef unsigned char u8;
int go(void);
size_t some(void);
unsigned read13(const u8 *__counted_by(13) p);
const u8 *__counted_by(16) fresh(size_t *k);
static u8 table[16];

unsigned walk(const u8 *__counted_by(n) b, size_t n) {
  const u8 *p = b, *end = b + n;
  unsigned sum = 0;
  while (p < end)
    sum += *p++;
  return sum;
}

unsigned walk_ints(const int *__counted_by(n) b, int n) {
  const int *p = b, *end = b + n;
  unsigned sum = 0;
  while (end - p >= 2) {
    sum += p[0] + p[1];
    p += 2;
  }
  return sum;
}

unsigned walk_until_equal(const u8 *__counted_by(n) b, int n) {
  const u8 *p = b, *end = b + n;
  unsigned sum = 0;
  while (p != end)
    sum += *p++;
  return sum;
}

unsigned walk_back(const u8 *__counted_by(n) b, int n) {
  const u8 *p = b + n;
  unsigned sum = 0;
  while (p > b) {
    p--;
    sum += *p;
  }
  return sum;
}

unsigned global_array(void) {
  const u8 *p = table, *end = table + 16;
  unsigned sum = 0;
  while (p < end)
    sum += *p++;
  return sum;
}

unsigned local_array(void) {
  u8 a[8] = {0};
  u8 *p = a, *end = a + 8;
  while (p < end)
    *p++ = 1;
  return a[0];
}

unsigned room_left(const u8 *__counted_by(n) b, size_t n, size_t skip)
    _Pre(skip <= n) {
  const u8 *p = b + skip, *end = b + n;
  if ((size_t)(end - p) < 13)
    return 0;
  return read13(p);
}

unsigned step_by_a_length(const u8 *__counted_by(n) b, size_t n) {
  const u8 *p = b, *end = b + n;
  unsigned sum = 0;
  while (p < end) {
    size_t len = *p++;
    if ((size_t)(end - p) < len)
      break;
    p += len;
    sum++;
  }
  return sum;
}

unsigned two_lengths(const u8 *__counted_by(n) b, int n) {
  const u8 *p = b, *end = b + n;
  if (n <= 0)
    return 0;
  while (1) {
    size_t len = *p++;
    len >>= 4;
    if (end - p < 17)
      break;
    if (len == 15) {
      len = some();
      if ((size_t)(end - p) < 32 || len > (size_t)(end - p) - 32)
        break;
      p += len;
    } else {
      p += len;
    }
  }
  return 1;
}

unsigned match(const u8 *__counted_by(n) b, int n, size_t back) {
  const u8 *p = b, *end = b + n;
  while (p < end) {
    p++;
    const u8 *from = p - back;
    if (back > 0 && back <= (size_t)(p - b))
      return *from;
  }
  return 0;
}

unsigned null_arm(const u8 *__counted_by(n) b, int n, int c) {
  const u8 *_Nullable p = 0;
  if (n < 4)
    return 0;
  if (c)
    p = b + 4;
  const u8 *end = b + n;
  if (p < end)
    // CHECK: :[[#@LINE+1]]:12: error: Safe C cannot prove '4 < n' for 'b[4]'
    return b[4];
  return 0;
}

unsigned pointer_of_an_earlier_buffer(int n) {
  const u8 *_Nullable p = 0;
  unsigned sum = 0;
  while (n--) {
    size_t k;
    const u8 *b = fresh(&k);
    if (k > 16)
      return sum;
    const u8 *end = b + 16;
    if (p && p < end)
      // CHECK: :[[#@LINE+1]]:14: error: Safe C cannot prove '*p' is in bounds
      sum += *p;
    p = b + k;
  }
  return sum;
}

unsigned another_buffer(const u8 *__counted_by(n) a,
                        const u8 *__counted_by(n) b, int n, int c) {
  const u8 *end = c ? a + n : b + n;
  const u8 *p = a;
  // CHECK: :[[#@LINE+1]]:20: error: Safe C cannot prove '*p' is in bounds
  return p < end ? *p : 0;
}

unsigned rebound(const u8 *__counted_by(16) a, const u8 *__counted_by(16) z,
                 size_t k) {
  if (k > 16)
    return 0;
  const u8 *b = a, *p = b + k;
  for (int i = 0; i < 2; i++) {
    const u8 *end = b + 16;
    if (p < end)
      // CHECK: :[[#@LINE+1]]:14: error: Safe C cannot prove '*p' is in bounds
      return *p;
    b = z;
  }
  return 0;
}

unsigned step_past(const u8 *__counted_by(n) b, size_t n, size_t len) {
  const u8 *p = b, *end = b + n;
  p += len;
  if (p < end)
    // CHECK: :[[#@LINE+1]]:12: error: Safe C cannot prove '*p' is in bounds
    return *p;
  return 0;
}

unsigned at_the_end(const u8 *__counted_by(n) b, size_t n) {
  const u8 *p = b, *end = b + n;
  if (p <= end)
    // CHECK: :[[#@LINE+1]]:12: error: Safe C cannot prove '*p' is in bounds
    return *p;
  return 0;
}
