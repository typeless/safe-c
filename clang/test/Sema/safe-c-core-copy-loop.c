// A cursor that a copy loop moves by a variable count stays within its buffer:
// behind a test of the room left, back by an offset that was tested, and over
// counts that two blocks join.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare -mllvm -safe-c-ownership=false %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

typedef long unsigned int size_t;
typedef unsigned char B8;
typedef unsigned U;
int bits(void);
size_t some(void);
void c16(const B8 *__counted_by(16) p);
unsigned r16(const B8 *__counted_by(2) p);
void c8(const B8 *__counted_by(8) p);
void h(const B8 *__counted_by(1) p);
void cp(const B8 *__counted_by(16) q);
unsigned bits_do(void);
void cp_do(const B8 *__counted_by(8) q);
unsigned bits_dp(void);
void cp_dp(const B8 *__counted_by(8) q);
unsigned rd(const B8 *__counted_by(8) p);
void put(const B8 *__counted_by(sizeof(size_t)) p,
         const B8 *__bidi_indexable b);
static const int ML = 13;
enum { E13 = 13 };
unsigned rd16(const B8 *__counted_by(2) p);
void cp16(B8 *__counted_by(16) d, const B8 *__counted_by(16) s);
size_t rvl(const B8 *__counted_by(n) ip, size_t n, size_t *add)
    _Post(return <= n);
void wc(B8 *__counted_by(c) d, const B8 *__counted_by(c) s, size_t c, size_t l)
    _Pre(l + 32 <= c);

int step_dd_g1(B8 *__counted_by(m) d, size_t m, size_t pre, int z)
    _Pre(pre <= m) {
  B8 *op = d + pre, *oe = d + m;
  while (1) {
    if ((size_t)(oe - op) >= 32)
      c16(op);
    size_t ml = some();
    if ((size_t)(oe - op) < 5 || ml > 5) {
      if (z) {
        if (ml > (size_t)(oe - op))
          ml = (size_t)(oe - op);
      } else
        return 0;
    }
    op += ml;
  }
}

int step_dd_g2(B8 *__counted_by(m) d, size_t m, size_t pre, int z)
    _Pre(pre <= m) {
  B8 *op = d + pre, *oe = d + m;
  while (1) {
    if ((size_t)(oe - op) >= 32)
      c16(op);
    size_t ml = some();
    if ((size_t)(oe - op) < 5 || ml > 5) {
      if (ml > (size_t)(oe - op))
        ml = (size_t)(oe - op);
    }
    op += ml;
  }
}

int step_dd_g3(B8 *__counted_by(m) d, size_t m, size_t pre, int z)
    _Pre(pre <= m) {
  B8 *op = d + pre, *oe = d + m;
  while (1) {
    if ((size_t)(oe - op) >= 32)
      c16(op);
    size_t ml = some();
    if (ml > 5) {
      if (ml > (size_t)(oe - op))
        ml = (size_t)(oe - op);
    } else if ((size_t)(oe - op) < 5)
      return 0;
    op += ml;
  }
}

int step_dd_g5(B8 *__counted_by(m) d, size_t m, size_t pre, int z)
    _Pre(pre <= m) {
  B8 *op = d + pre, *oe = d + m;
  {
    size_t ml = some();
    if ((size_t)(oe - op) < 5 || ml > 5) {
      if (ml > (size_t)(oe - op))
        ml = (size_t)(oe - op);
    }
    op += ml;
    if ((size_t)(oe - op) >= 32)
      c16(op);
  }
  return 0;
}

int step_dd_g8(B8 *__counted_by(m) d, size_t m, size_t pre, int z)
    _Pre(pre <= m) {
  B8 *op = d + pre, *oe = d + m;
  size_t ml = some();
  if ((__builtin_expect(((size_t)(oe - op) < 5 || ml > 5) != 0, 1)))
    return 0;
  return op[4];
}

int step_dd_h2(B8 *__counted_by(m) d, size_t m, size_t pre, int z)
    _Pre(pre <= m) {
  B8 *op = d + pre, *oe = d + m;
  size_t ml = some();
  if ((__builtin_expect(((size_t)(oe - op) < 5 || ml >= (size_t)(oe - op)) != 0,
                        1)))
    return 0;
  return op[ml];
}

int step_dd_h4(B8 *__counted_by(m) d, size_t m, size_t pre, int z)
    _Pre(pre <= m) {
  B8 *op = d + pre, *oe = d + m;
  while (1) {
    if ((size_t)(oe - op) >= 32)
      c16(op);
    size_t ml = some();
    if ((__builtin_expect(
            ((size_t)(oe - op) < 5 || ml > (size_t)(oe - op) - 5) != 0, 1)))
      return 0;
    op += ml;
  }
}

int step_de_g6(char *__counted_by(n) s, B8 *__counted_by(m) d, int n, size_t m,
               size_t pre, int z) _Pre(pre <= m) {
  B8 *ip = (B8 *)s, *e = (B8 *)s + n, *op = d + pre, *oe = d + m, *low = d, *t;
  if (n <= 0)
    return -1;
  size_t off;
  if (z)
    goto mid;
  while (1) {
    off = some();
    t = op - off;
    if (off >= 8 && off <= (size_t)(op - low))
      c8(t);
  mid:
    if (((size_t)((oe) - (op)) < (size_t)(5) ||
         (size_t)(3) > (size_t)((oe) - (op)) - (size_t)(5)))
      return 0;
    op += 3;
  }
  return 0;
}

int step_df_g5(char *__counted_by(n) s, B8 *__counted_by(m) d, int n, size_t m,
               size_t pre, int z) _Pre(pre <= m) {
  B8 *ip = (B8 *)s, *e = (B8 *)s + n, *op = d + pre, *oe = d + m, *low = d, *t;
  if (n <= 0)
    return -1;
  while (1) {
    size_t off = some();
    t = op - off;
    if (off >= 8 && off <= (size_t)(op - low))
      c8(t);
    size_t ml = 15;
    if (((size_t)((oe) - (op)) < (size_t)(5) ||
         (size_t)(ml) > (size_t)((oe) - (op)) - (size_t)(5)))
      ml = 0;
    op += ml;
  }
  return 0;
}

int step_dg_g1(B8 *__counted_by(n) b, int n) {
  B8 *ip = b, *e = b + n;
  size_t ll = bits() & 15;
  if (e - ip < 17)
    return 1;
  if (bits()) {
    ll = bits();
    if (((size_t)((e) - (ip)) < (size_t)(32) ||
         (size_t)(ll) > (size_t)((e) - (ip)) - (size_t)(32)))
      return 1;
  }
  ip += ll;
  return *ip;
}

int step_dg_g3(B8 *__counted_by(n) b, int n) {
  B8 *ip = b, *e = b + n;
  while (1) {
    if (ip >= e)
      return 0;
    size_t ll = *ip++;
    ll >>= 4;
    if (e - ip < 17)
      return 1;
    if (bits()) {
      ll = bits();
      if (ll > (size_t)(e - ip) - 1)
        return 1;
    }
    ip += ll;
  }
}

int step_dg_g5(B8 *__counted_by(n) b, int n) {
  B8 *ip = b, *e = b + n;
  if (n <= 0)
    return 1;
  while (1) {
    size_t ll = *ip++;
    ll >>= 4;
    if (e - ip < 17)
      return 1;
    if (bits()) {
      ll = bits();
      if (((size_t)((e) - (ip)) < (size_t)(32) ||
           (size_t)(ll) > (size_t)((e) - (ip)) - (size_t)(32)))
        return 1;
    }
    ip += ll;
  }
}

int step_dh_g2(B8 *__counted_by(n) b, int n, B8 *__bidi_indexable p,
               B8 *__bidi_indexable q) {
  size_t l = 0;
  if (l > (size_t)(p - q))
    return b[n + 5];
  return 0;
}

int step_dh_g4(B8 *__counted_by(m) d, int m) {
  B8 *op = d, *oe = d + m;
  long k = 0;
  for (;;) {
    U l = (U)k;
    B8 *tk = op;
    if ((size_t)(oe - op) < (size_t)l + 9)
      return 0;
    op += l;
    *tk += 1;
    k++;
  }
}

int step_di_g1(B8 *__counted_by(1) base, char *__counted_by(n) s, int n,
               size_t total, size_t pre, int z) {
  B8 *ip = (B8 *)s, *e = (B8 *)s + n, *op = base + pre, *oe = base + total;
  if (n <= 0)
    return 1;
  while (1) {
    U t = *ip++;
    size_t ll = 0;
    if (ll > (size_t)(oe - op))
      ll = 1;
    ip += ll;
    if ((size_t)(e - ip) <= 2)
      break;
  }
  return 0;
}

int step_di_g6(B8 *__counted_by(m) d, int m, B8 *__counted_by(n) b, size_t n,
               size_t pre) _Pre(pre <= n) {
  B8 *op = d, *oe = d + m, *ip = b + pre, *a = ip;
  for (;;) {
    U l = (U)(ip - a);
    B8 *tk = op;
    if ((size_t)(oe - op) < (size_t)l + 9)
      return 0;
    op += l;
    *tk += 1;
    h(++ip);
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove
  }
}

int step_di_g8(B8 *__counted_by(1) s, B8 *__counted_by(total) b, size_t total,
               size_t pre) _Pre(pre <= total) {
  B8 *op = b + pre, *oe = b + total;
  while (1) {
    if ((size_t)(oe - op) >= 32)
      cp(op);
    size_t ml = bits() & 1;
    if ((size_t)(oe - op) < 1 || ml > 1)
      ml = (size_t)(oe - op);
    op += ml;
  }
}

int step_dm_g1(const B8 *__counted_by(n) b, size_t n, size_t m) {
  if ((n >= 16) & (m > 3))
    cp(b);
  return 0;
}

int step_dm_g4(const B8 *__counted_by(n) b, size_t n, size_t m) {
  if ((m != 3) && (__builtin_expect(((m > 3) & (n >= 16)) != 0, 1)))
    cp(b);
  return 0;
}

int step_dm_g6(const B8 *__counted_by(n) b, int n) {
  const B8 *p = b, *e = b + n;
  while (1) {
    if (p >= e)
      return 1;
    p++;
    if ((__builtin_expect((((size_t)(e - p) > 16) & (n > 3)) != 0, 1)))
      cp(p);
  }
  return 0;
}

int step_dm_h1(const B8 *__counted_by(n) b, size_t n, int d) {
  size_t r = 0;
  if (d == 1 && n >= 100)
    r = 100;
  size_t o = some();
  if (o < r)
    return b[o];
  return 0;
}

int step_dn_f2(B8 *__counted_by(total) base, size_t total, size_t pre)
    _Pre(pre <= total) {
  B8 *op = base + pre;
  size_t off = some();
  if (off >= 8 && off <= pre) {
    return *(op - off);
  }
  return 0;
}

int step_dn_f5(B8 *__counted_by(total) base, size_t total, size_t pre)
    _Pre(pre <= total) {
  B8 *op = base + pre;
  if (pre < 8)
    return 0;
  return *(op - 8);
}

int step_dn_f7(B8 *__counted_by(total) base, size_t total, size_t pre)
    _Pre(pre <= total) {
  B8 *op = base + pre;
  int off = bits();
  if (off >= 8 && (size_t)off <= pre) {
    return *(op - off);
  }
  return 0;
}

int step_do_d1(B8 *__counted_by(total) const base, size_t total, size_t pre,
               size_t reach) _Pre(pre <= total) {
  B8 *op = base + pre;
  const B8 *const low = base;
  const B8 *m;
  if (total - pre < 8)
    return 0;
  size_t off = bits_do();
  m = op - off;
  if (off >= 8 && off <= (size_t)(op - low))
    cp_do(m);
  return 0;
}

int step_do_d3(B8 *__counted_by(total) const base, size_t total, size_t pre,
               size_t reach) _Pre(pre <= total) {
  B8 *op = base + pre;
  const B8 *m;
  size_t off = bits_do();
  m = op - off;
  if (off >= 8 && off <= pre)
    return *m;
  return 0;
}

int step_do_d6(B8 *__counted_by(total) const base, size_t total, size_t pre,
               size_t reach) _Pre(pre <= total) {
  B8 *op = base + pre;
  const B8 *m;
  size_t off = bits_do();
  if (off >= 8 && off <= pre) {
    m = op - off;
    return m[7];
  }
  return 0;
}

int step_dp_c1(B8 *__counted_by(total) const base, size_t total, size_t pre,
               size_t reach) _Pre(pre <= total) {
  B8 *op = base + pre;
  const B8 *const low = base;
  const B8 *m;
  size_t off = bits_dp();
  m = op - off;
  if (off >= 8 && off <= (size_t)(op - low))
    cp_dp(m);
  return 0;
}

int step_dp_c3(B8 *__counted_by(total) const base, size_t total, size_t pre,
               size_t reach) _Pre(pre <= total) {
  B8 *op = base + pre;
  const B8 *const low = base;
  const B8 *m;
  size_t off = bits_dp();
  m = op - off;
  size_t pr = reach <= pre ? reach : 0;
  if (off >= 8 && (off <= pr || off <= (size_t)(op - low)))
    cp_dp(m);
  return 0;
}

int step_dp_c5(B8 *__counted_by(total) const base, size_t total, size_t pre,
               size_t reach) _Pre(pre <= total) {
  B8 *op = base + pre;
  const B8 *const low = base;
  const B8 *m;
  unsigned t;
  while (1) {
    t = bits_dp();
    size_t off = bits_dp();
    m = op - off;
    if ((t & 15) != 15 && off >= 8 && off <= (size_t)(op - low))
      cp_dp(m);
  }
  return 0;
}

int step_dq_a1(const B8 *__counted_by(total) const buf, size_t total,
               size_t pre, int r) _Pre(pre <= total) {
  const B8 *const s = buf + pre;
  const B8 *ip = s;
  const B8 *const e = buf + total;
  if ((size_t)(e - ip) < ML)
    return 0;
  return rd(ip);
}

int step_dq_a5(const B8 *__counted_by(total) const buf, size_t total,
               size_t pre, int r) _Pre(pre <= total) {
  const B8 *const s = buf + pre;
  const B8 *ip = s;
  U st = r ? 3 : 7;
  const B8 *base = s - st;
  const B8 *const e = buf + total;
  if ((size_t)(e - ip) < ML)
    return 0;
  put(ip, base);
  return 0;
}

int step_dr_b5(const B8 *__counted_by(total) buf, size_t total, size_t pre,
               int r, const B8 *__counted_by(ds) dict, unsigned ds)
    _Pre(pre <= total) {
  const B8 *m;
  unsigned o = bits();
  if (r) {
    if (o < 4 || o > ds)
      return 0;
    m = dict + (ds - o);
  } else {
    if (total < 4 || o > total - 4)
      return 0;
    m = buf + o;
  }
  return m[3];
}

int step_ds_b1(const B8 *__counted_by(total) buf, size_t total, size_t pre,
               int r, const B8 *__counted_by(ds) dict, unsigned ds)
    _Pre(pre <= total) {
  const B8 *ip = buf + pre;
  const B8 *const iend = buf + total;
  const B8 *m;
  if ((size_t)(iend - ip) < 12)
    return 0;
  unsigned o = bits();
  if (r) {
    if (o < 4 || o > ds)
      return 0;
    m = dict + (ds - o);
  } else {
    if ((size_t)o >= (size_t)(ip - buf))
      return 0;
    m = buf + o;
  }
  return m[3];
}

int step_ds_b3(const B8 *__counted_by(total) buf, size_t total, size_t pre,
               int r, const B8 *__counted_by(ds) dict, unsigned ds)
    _Pre(pre <= total) {
  const B8 *m;
  unsigned o = bits();
  if (r) {
    if (o < 4 || o > ds)
      return 0;
    m = dict + (ds - o);
  } else {
    if (o >= total || total - o < 4)
      return 0;
    m = buf + o;
  }
  return m[3];
}

int step_dt_a6(const B8 *__counted_by(total) buf, size_t total, size_t pre,
               int r, const B8 *__counted_by(ds) dict, unsigned ds)
    _Pre(pre <= total) {
  const B8 *const source = buf + pre;
  const B8 *ip = source;
  const B8 *const iend = buf + total;
  const B8 *m = buf;
  if ((size_t)(iend - ip) < 13)
    return 0;
  ip++;
  while (1) {
    if ((size_t)(iend - ip) < 12)
      return 0;
    ip++;
    unsigned o = bits();
    if (r) {
      if (o < 4 || o > ds)
        continue;
      m = dict + (ds - o);
    } else {
      if ((size_t)o >= (size_t)(ip - buf))
        continue;
      m = buf + o;
    }
    if (m[3] == ip[3])
      break;
  }
  return rd(ip);
}

int step_du_e1(const char *_Nullable __counted_by(srcSize) src,
               B8 *__counted_by(total) base, int srcSize, size_t total,
               size_t pre) _Pre(pre <= total) {
  if (!src)
    return -1;
  const B8 *ip = (const B8 *)src;
  const B8 *const iend = (const B8 *)src + srcSize;
  B8 *op = base + pre;
  B8 *const oend = base + total;
  const B8 *const low = base;
  const B8 *m;
  size_t off, ml;
  if (total - pre == 0)
    return 0;
  if (srcSize <= 0)
    return -1;
  if ((oend - op) < 64)
    return 0;
  off = bits();
  m = op - off;
  if (off >= 16 && off <= (size_t)(op - low)) {
    cp16(op, m);
  }
  return 1;
}

int step_du_e3(const char *_Nullable __counted_by(srcSize) src,
               B8 *__counted_by(total) base, int srcSize, size_t total,
               size_t pre) _Pre(pre <= total) {
  if (!src)
    return -1;
  const B8 *ip = (const B8 *)src;
  const B8 *const iend = (const B8 *)src + srcSize;
  B8 *op = base + pre;
  B8 *const oend = base + total;
  const B8 *const low = base;
  const B8 *m;
  size_t off, ml;
  if (total - pre == 0)
    return 0;
  if (srcSize <= 0)
    return -1;
  while (1) {
    if ((oend - op) < 64)
      return 0;
    off = bits();
    m = op - off;
    ml = bits();
    if (((size_t)((oend) - (op)) < (size_t)(65) ||
         (size_t)(ml) > (size_t)((oend) - (op)) - (size_t)(65)))
      break;
    if (off >= 16 && off <= (size_t)(op - low)) {
      cp16(op, m);
      op += ml;
      continue;
    }
    op += ml;
  }
  return 1;
}

int step_du_e5(const char *_Nullable __counted_by(srcSize) src,
               B8 *__counted_by(total) base, int srcSize, size_t total,
               size_t pre) _Pre(pre <= total) {
  if (!src)
    return -1;
  const B8 *ip = (const B8 *)src;
  const B8 *const iend = (const B8 *)src + srcSize;
  B8 *op = base + pre;
  B8 *const oend = base + total;
  const B8 *const low = base;
  const B8 *m;
  size_t off, ml;
  if (total - pre == 0)
    return 0;
  if (srcSize <= 0)
    return -1;
  if ((oend - op) < 64)
    return 0;
  {
    size_t ll = bits() & 15;
    op += ll;
    off = bits();
    m = op - off;
    if (off >= 16 && off <= (size_t)(op - low)) {
      cp16(op, m);
    }
  }
  return 1;
}

int step_du_e7(const char *_Nullable __counted_by(srcSize) src,
               B8 *__counted_by(total) base, int srcSize, size_t total,
               size_t pre) _Pre(pre <= total) {
  if (!src)
    return -1;
  const B8 *ip = (const B8 *)src;
  const B8 *const iend = (const B8 *)src + srcSize;
  B8 *op = base + pre;
  B8 *const oend = base + total;
  const B8 *const low = base;
  const B8 *m;
  size_t off, ml;
  if (total - pre == 0)
    return 0;
  if (srcSize <= 0)
    return -1;
  if ((oend - op) < 64)
    return 0;
  {
    if (bits())
      op += bits() & 3;
    else
      op += bits() & 15;
    off = bits();
    m = op - off;
    if (off >= 16 && off <= (size_t)(op - low)) {
      cp16(op, m);
    }
  }
  return 1;
}

int step_dv_c9(const char *_Nullable __counted_by(srcSize) src,
               B8 *__counted_by(total) base, int srcSize, size_t total,
               size_t pre) _Pre(pre <= total) {
  if (!src)
    return -1;
  const B8 *ip = (const B8 *)src;
  const B8 *const iend = (const B8 *)src + srcSize;
  B8 *op = base + pre;
  B8 *const oend = base + total;
  const B8 *const low = base;
  const B8 *m;
  size_t off, ml;
  if (total - pre == 0)
    return 0;
  if (srcSize <= 0)
    return -1;
  while (1) {
    size_t ll = *ip++;
    ll >>= 4;
    if (iend - ip < 17)
      break;
    if (bits()) {
      ll = bits();
      if (((size_t)((iend) - (ip)) < (size_t)(32) ||
           (size_t)(ll) > (size_t)((iend) - (ip)) - (size_t)(32)))
        break;
    }
    ip += ll;
  }
  return 1;
}

int step_dy_g6(const char *_Nullable __counted_by(srcSize) src,
               B8 *__counted_by(total) base, int srcSize, size_t total,
               size_t pre) _Pre(pre <= total) {
  if (!src)
    return -1;
  const B8 *ip = (const B8 *)src;
  const B8 *const iend = (const B8 *)src + srcSize;
  B8 *op = base + pre;
  B8 *const oend = base + total;
  const B8 *const low = base;
  const B8 *m;
  size_t off, ml;
  if (total - pre == 0)
    return 0;
  if (srcSize <= 0)
    return -1;
  if ((oend - op) < 64)
    return 0;
  while (1) {
    size_t ll = *ip++;
    ll >>= 4;
    if (iend - ip < 17)
      break;
    if (ll == 15) {
      ll = (size_t)bits();
      if (((size_t)((iend) - (ip)) < (size_t)(32) ||
           (size_t)(ll) > (size_t)((iend) - (ip)) - (size_t)(32)) ||
          ((size_t)((oend) - (op)) < (size_t)(64) ||
           (size_t)(ll) > (size_t)((oend) - (op)) - (size_t)(64)))
        break;
      wc(op, ip, ll + 32, ll);
      ip += ll;
      op += ll;
    } else {
      ip += ll;
      op += ll;
    }
    off = rd16(ip);
    ip += 2;
    m = op - off;
    ml = bits();
    if (((size_t)((oend) - (op)) < (size_t)(65) ||
         (size_t)(ml) > (size_t)((oend) - (op)) - (size_t)(65)))
      break;
    if (off >= 16 && off <= (size_t)(op - low)) {
      cp16(op, m);
      op += ml;
      continue;
    }
    op += ml;
  }
  return 1;
}
