// A forge gives its pointer bounds and writes nothing, and va_start only names
// the last parameter.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare -mllvm -safe-c-ownership=false %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

typedef long unsigned int size_t;
typedef unsigned char B8;
typedef unsigned U;
U cnt(void);
int cs(const B8 *__counted_by(n) p, size_t n);
void c2(B8 *__counted_by(n) p, const B8 *__counted_by(n) q, size_t n);
struct T {
  const B8 *__unsafe_indexable d;
  const struct T *__unsafe_indexable x;
  U n;
  size_t m;
};
typedef struct {
  int a, b;
} tk;

int forge_dbi_g1(struct T *s, int z) {
  U k = 0;
  if (z) {
    const struct T *_Nullable c = 0;
    __unsafe { c = __unsafe_forge_single(const struct T *, s->x); }
    if (c == 0)
      return 0;
    k = c->n;
  }
  return k;
}

int forge_dbi_g2(struct T *s, int z) {
  const B8 *e = 0;
  __unsafe { e = __unsafe_forge_bidi_indexable(const B8 *, s->d, s->m); }
  return cs(e, s->m);
}

int forge_dbi_g3(struct T *s, B8 *_Nullable __counted_by(mx) b, int mx) {
  int k = mx;
  if (k < 0)
    k = 0;
  if ((U)k > 65536)
    k = 65536;
  if ((U)k > s->n)
    k = (int)s->n;
  if (b == 0)
    k = 0;
  if (k > 0 && k <= mx && (U)k <= s->n && b != 0) {
    const B8 *e = 0;
    __unsafe { e = __unsafe_forge_bidi_indexable(const B8 *, s->d, s->n); }
    c2(b, e + (s->n - (U)k), (size_t)k);
  }
  return 0;
}

int forge_dbi_g4(struct T *s, int z) {
  const B8 *e = 0;
  s->m = s->n;
  __unsafe {
    s->d = s->d + 1;
    e = __unsafe_forge_bidi_indexable(const B8 *, s->d, s->m);
  }
  return cs(e, s->m);
}

int forge_dbi_g5(struct T *s, int z) {
  const struct T *_Nullable c = 0;
  __unsafe { c = __unsafe_forge_single(const struct T *, s->x); }
  if (c == 0)
    return 0;
  return c->n;
}

int forge_dbi_g6(struct T *s) {
  const struct T *c;
  __unsafe { c = __unsafe_forge_single(const struct T *, s->x); }
  return c->n;
}

int forge_dbi_n1(struct T *s) {
  const struct T *c;
  __unsafe { c = __unsafe_forge_single(const struct T *, s->x); }
  return c[1].n;
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove
}

int forge_dbi_n2(struct T *s) {
  int x = 3;
  int *c;
  __unsafe { c = __unsafe_forge_bidi_indexable(int *, &x, 4); }
  *c = 9;
  int a[4] = {0};
  return a[x];
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove
}

int forge_dbi_n3(struct T *s) {
  int x = 3;
  int *c;
  __unsafe { c = __unsafe_forge_single(int *, &x); }
  *c = 9;
  int a[4] = {0};
  return a[x];
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove
}

__unsafe static int unsafe_count(const char *_Nullable s, tk *__counted_by(n) t,
                                 size_t n, __builtin_va_list ap) {
  return n > 0 ? t[n - 1].a : 0;
}

__unsafe static int forge_dbo_f(const char *_Nullable s, tk *__counted_by(n) t,
                                size_t n, ...) {
  int ok;
  __builtin_va_list a;
  __builtin_va_start(a, n);
  ok = unsafe_count(s, t, n, a);
  __builtin_va_end(a);
  return ok;
}
