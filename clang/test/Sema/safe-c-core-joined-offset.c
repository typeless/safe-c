// Where blocks join, a pointer keeps what its offset is to the values the
// blocks bring: a difference, a sum with a value held unchanged, the start of
// the one buffer it is in, and a bound that one block shows by a constant.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare -mllvm -safe-c-ownership=false %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

typedef long unsigned int size_t;
typedef unsigned char B8;
typedef unsigned U;
size_t some(void);
U cnt(void);
void rd(const B8 *__counted_by(4) p);
int c2(const B8 *p);
int cs(const B8 *__counted_by(n) p, size_t n);
void nop(void);
U cs_dbd(const B8 *__counted_by(n) p, size_t n);
void of(B8 *__counted_by(r) d, const B8 *__counted_by(r) s, size_t r, size_t ml)
    _Pre(16 <= r) _Pre(ml + 8 <= r);
typedef unsigned char B;
typedef unsigned short H;
H rh(void);
size_t cnt_dbl(void);
void u2(B *__counted_by(r) d, B *__counted_by(r) s, size_t r);
void u1(B *__counted_by(r) s, size_t r);
size_t cnt_dbm(void);

int join_db_g1(B8 *__counted_by(m) d, int m, int z) {
  B8 *op = d, *oe = d + m;
  for (;;) {
    B8 *token = op;
    U l = cnt();
    if ((size_t)(oe - op) < (size_t)l + 9)
      return 0;
    if (l >= 256) {
      size_t f = 255;
      op += f;
      if ((size_t)(oe - op) < (size_t)l + 8)
        return 0;
    }
    op += l;
    *token += 1;
  }
}

int join_db_g4(B8 *__counted_by(m) d, int m, int z) {
  B8 *op = d, *oe = d + m;
  for (;;) {
    B8 *token = op;
    U l = cnt();
    if ((size_t)(oe - op) < (size_t)l + 9)
      return 0;
    if (l >= 256) {
      op += 1;
    }
    op += l;
    *token += 1;
  }
}

int join_db_g5(B8 *__counted_by(m) d, int m, int z) {
  B8 *op = d, *oe = d + m;
  for (;;) {
    B8 *token = op;
    U l = cnt();
    if ((size_t)(oe - op) < (size_t)l + 9)
      return 0;
    if (l >= 256) {
      size_t f = 255;
      op += f;
      if ((size_t)(oe - op) < (size_t)l + 8)
        return 0;
    }
    *token += 1;
    op += l;
  }
}

int join_dbb_g3(B8 *__counted_by(m) d, int m, int z, B8 *__counted_by(t) b,
                size_t t) {
  B8 *op = d, *oe = d + m;
  for (;;) {
    B8 *token = op;
    U l = cnt();
    if ((size_t)(oe - op) < (size_t)l + 9)
      return 0;
    if (l >= 256) {
      size_t f = 255;
      op += f;
      if ((size_t)(oe - op) < (size_t)l + 8)
        return 0;
    }
    op += l;
    U mc = cnt();
    *token += mc;
  }
}

int join_dbb_h2(B8 *__counted_by(m) d, int m, int z, B8 *__counted_by(t) b,
                size_t t) {
  B8 *ip = b, *ie = b + t;
  if (t < 13)
    return 0;
  B8 *mf = ie - 12 + 1, *ml = ie - 5;
  for (;;) {
    U mc = cnt();
    cs(ip + 4, (size_t)(ml - (ip + 4)));
    if ((size_t)(ml - (ip + 4)) < (size_t)mc)
      return 0;
    ip += (size_t)mc + 4;
    if (ip >= mf)
      break;
  }
  return 0;
}

int join_dbb_h3(B8 *__counted_by(m) d, int m, int z, B8 *__counted_by(t) b,
                size_t t) {
  B8 *ip = b, *ie = b + t;
  if (t < 13)
    return 0;
  B8 *mf = ie - 12 + 1, *ml = ie - 5;
  for (;;) {
    U mc = cnt();
    B8 *ms = ip;
    cs(ip + 4, (size_t)(ml - (ip + 4)));
    if ((size_t)(ml - (ip + 4)) < (size_t)mc)
      return 0;
    ip += (size_t)mc + 4;
    if (z) {
      U nm = 255;
      U rw = mc - nm;
      if ((size_t)(ip - ms) < (size_t)rw + 4)
        return 0;
      ip -= rw;
    }
    if (ip >= mf)
      break;
  }
  return 0;
}

int join_dbb_h4(B8 *__counted_by(m) d, int m, int z, B8 *__counted_by(t) b,
                size_t t) {
  B8 *ip = b, *ie = b + t;
  if (t < 13)
    return 0;
  B8 *mf = ie - 12 + 1, *ml = ie - 5;
  for (;;) {
    U mc = cnt();
    B8 *ms = ip;
    cs(ip + 4, (size_t)(ml - (ip + 4)));
    if ((size_t)(ml - (ip + 4)) < (size_t)mc)
      return 0;
    ip += (size_t)mc + 4;
    if (z) {
      U rw = cnt();
      if ((size_t)(ip - ms) < (size_t)rw)
        return 0;
      ip -= rw;
    }
    if (ip >= mf)
      break;
  }
  return 0;
}

int join_dbc_k2(B8 *__counted_by(m) d, int m, int z, B8 *__counted_by(t) b,
                size_t t) {
  if (t < 4)
    return 0;
  B8 *ip = b, *ie = b + t;
  for (;;) {
    B8 *ms = ip;
    rd(ip);
    U mc = cnt();
    if ((size_t)(ie - ip) < (size_t)mc)
      return 0;
    ip += (size_t)mc;
    if (z) {
      U rw = cnt();
      if ((size_t)(ip - ms) < (size_t)rw)
        return 0;
      ip -= rw;
    }
    if ((size_t)(ie - ip) < 4)
      return 0;
  }
  return 0;
}

int join_dbc_k3(B8 *__counted_by(m) d, int m, int z, B8 *__counted_by(t) b,
                size_t t) {
  if (t < 4)
    return 0;
  B8 *ip = b, *ie = b + t;
  for (;;) {
    B8 *ms = ip;
    rd(ip);
    U mc = cnt();
    if ((size_t)(ie - ip) < (size_t)mc)
      return 0;
    ip += (size_t)mc;
    {
      U rw = cnt();
      if ((size_t)(ip - ms) < (size_t)rw)
        return 0;
      ip -= rw;
    }
    if ((size_t)(ie - ip) < 4)
      return 0;
  }
  return 0;
}

int join_dbc_k5(B8 *__counted_by(m) d, int m, int z, B8 *__counted_by(t) b,
                size_t t) {
  if (t < 4)
    return 0;
  B8 *ip = b, *ie = b + t, *mf = ie - 4;
  for (;;) {
    B8 *ms = ip;
    rd(ip);
    U mc = cnt();
    if ((size_t)(ie - ip) < (size_t)mc)
      return 0;
    ip += (size_t)mc;
    if (z) {
      U rw = cnt();
      if ((size_t)(ip - ms) < (size_t)rw)
        return 0;
      ip -= rw;
    }
    if (ip > mf)
      return 0;
  }
  return 0;
}

int join_dbd_g1(B8 *__counted_by(m) d, int m, B8 *__counted_by(t) b, size_t t,
                size_t pre) {
  B8 *op = d, *oe = d + m;
  B8 *ip = b + pre;
  B8 *an = ip;
  for (;;) {
    B8 *token;
    U l = (U)(ip - an);
    token = op;
    if ((size_t)(oe - op) < (size_t)l + 9)
      return 0;
    if (l >= 256) {
      size_t f = 255;
      op += f;
      if ((size_t)(oe - op) < (size_t)l + 8)
        return 0;
    }
    op += l;
    *token += 1;
  }
}

int join_dbd_g3(B8 *__counted_by(m) d, int m, B8 *__counted_by(t) b, size_t t,
                size_t pre) {
  B8 *op = d, *oe = d + m;
  B8 *ip = b;
  for (;;) {
    B8 *token;
    U l = (U)cnt();
    token = op;
    if ((size_t)(oe - op) < (size_t)l + 9)
      return 0;
    if (l >= (1U << 8)) {
      size_t f = 255;
      op += f;
      if ((size_t)(oe - op) < (size_t)l + 8)
        return 0;
    }
    op += l;
    U mc = cs_dbd(b + 4, t);
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove
    *token += (B8)mc;
  }
}

int join_dbe_g1(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (t < 8)
    return 0;
  B8 *ip = b + 4, *an = b + 1;
  if (k < 4)
    return 0;
  size_t o = cnt();
  if (o > k - 4)
    return 0;
  B8 *ma = q + o;
  size_t r = (size_t)(ma - q);
  if (r > 0 && ip[-1] == ma[-1]) {
    do {
      ip--;
      ma--;
      r--;
    } while (((ip > an) & (r > 0)) && ip[-1] == ma[-1]);
  }
  rd(ip);
  rd(ma);
  return 0;
}

int join_dbe_g3(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (t < 8)
    return 0;
  B8 *ip = b + 4, *an = b + 1;
  if (k < 4)
    return 0;
  B8 *ma;
  size_t r;
  if (z) {
    size_t o = cnt();
    if (o > k - 4)
      return 0;
    ma = q + o;
    r = (size_t)(ma - q);
  } else {
    size_t o = cnt();
    if (o >= (size_t)(ip - b))
      return 0;
    ma = b + o;
    r = 0;
    if (ma > b)
      r = (size_t)(ma - b);
  }
  if (r > 0 && ip[-1] == ma[-1]) {
    do {
      ip--;
      ma--;
      r--;
    } while (((ip > an) & (r > 0)) && ip[-1] == ma[-1]);
  }
  rd(ip);
  rd(ma);
  return 0;
}

int join_dbe_g5(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (t < 8 || pre > t)
    return 0;
  B8 *lo = z > 4 ? b : b + pre;
  B8 *ip = b + pre, *an = ip, *ie = b + t;
  if ((size_t)(ie - ip) < 13)
    return 0;
  ip++;
  for (;;) {
    U s = cnt();
    if ((size_t)(ie - ip) < 11 || s > (size_t)(ie - ip) - 11)
      return 0;
    ip += s;
    B8 *ma;
    size_t r;
    {
      size_t o = cnt();
      if (o >= (size_t)(ip - b))
        return 0;
      ma = b + o;
      r = 0;
      if (ma > lo)
        r = (size_t)(ma - lo);
    }
    if (r > 0 && ip[-1] == ma[-1]) {
      do {
        ip--;
        ma--;
        r--;
      } while (((ip > an) & (r > 0)) && ip[-1] == ma[-1]);
    }
    rd(ip);
    rd(ma);
    an = ip;
    if ((size_t)(ie - ip) < 16)
      return 0;
    ip += 4;
  }
  return 0;
}

int join_dbf_a3(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (t < 8)
    return 0;
  B8 *ip = b + 4, *an = b + 1;
  if (z)
    do {
      ip--;
    } while ((ip > an) & (cnt() > 0));
  rd(ip);
  return 0;
}

int join_dbf_a5(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (t < 8)
    return 0;
  B8 *ip = b + 4, *an = b + 1;
  if (z)
    do {
      ip--;
    } while (((ip > an) & (cnt() > 0)) && ip[-1] == 3);
  rd(ip);
  return 0;
}

int join_dbf_a6(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (t < 8)
    return 0;
  B8 *ip = b + 4, *an = b + 1;
  if (ip[-1] == 3)
    do {
      ip--;
    } while (((ip > an) & (cnt() > 0)) && ip[-1] == 3);
  rd(ip);
  return 0;
}

int join_dbf_a7(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (t < 8)
    return 0;
  B8 *ip = b + 4, *an = b + 1;
  size_t r = cnt();
  if (r > 0 && z)
    do {
      ip--;
      r--;
    } while (((ip > an) & (r > 0)) && z);
  rd(ip);
  return 0;
}

int join_dbf_a8(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (t < 8)
    return 0;
  B8 *ip = b + 4, *an = b + 1;
  if (k < 4)
    return 0;
  size_t o = cnt();
  if (o > k - 4)
    return 0;
  B8 *ma = q + o;
  size_t r = (size_t)(ma - q);
  if (r > 0 && z)
    do {
      ip--;
      r--;
    } while (((ip > an) & (r > 0)) && z);
  rd(ip);
  return 0;
}

int join_dbg_c1(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (t < 8 || pre > t)
    return 0;
  B8 *lo = z > 4 ? b : b + pre;
  B8 *ip = b + 4;
  if (k < 4)
    return 0;
  B8 *ma;
  size_t r;
  if (z) {
    size_t o = cnt();
    if (o > k - 4)
      return 0;
    ma = q + o;
    r = (size_t)(ma - q);
  } else {
    size_t o = cnt();
    if (o >= (size_t)(ip - b))
      return 0;
    ma = b + o;
    r = 0;
    if (ma > lo)
      r = (size_t)(ma - lo);
  }
  if (r > 0)
    return ma[-1];
  return 0;
}

int join_dbg_c3(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (t < 8 || pre > t)
    return 0;
  B8 *lo = z > 4 ? b : b + pre;
  B8 *ip = b + 4;
  B8 *ma;
  size_t r;
  {
    size_t o = cnt();
    if (o >= (size_t)(ip - b))
      return 0;
    ma = b + o;
    r = 0;
    if (ma > lo)
      r = (size_t)(ma - lo);
  }
  while (r > 0) {
    ma--;
    r--;
  }
  rd(ma);
  return 0;
}

int join_dbh_g1(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (t < 8 || k < 4)
    return 0;
  B8 *ma, *me;
  if (z) {
    size_t o = cnt();
    if (o > k - 4)
      return 0;
    ma = q + o;
    me = q + k;
  } else {
    size_t o = cnt();
    if (o >= 4)
      return 0;
    ma = b + o;
    me = b + t;
  }
  cs(ma + 4, (size_t)(me - (ma + 4)));
  return 0;
}

int join_dbh_g2(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (t < 8 || k < 4)
    return 0;
  B8 *ma, *me;
  if (z) {
    ma = q;
    me = q + k;
  } else {
    ma = b;
    me = b + t;
  }
  cs(ma, (size_t)(me - ma));
  return 0;
}

int join_dbh_g3(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (t < 8 || k < 4)
    return 0;
  B8 *ma, *me;
  if (z) {
    ma = q;
    me = q + k;
  } else {
    ma = b;
    me = b + t;
  }
  while (ma < me) {
    if (*ma == 3)
      return 1;
    ma++;
  }
  return 0;
}

int join_dbh_g4(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  for (;;) {
    if (t < 8 || k < 4)
      return 0;
    B8 *ma, *me;
    if (z) {
      ma = q;
      me = q + k;
    } else {
      ma = b;
      me = b + t;
    }
    if (cnt()) {
      ma = b + 1;
      me = b + t;
    }
    if (cnt())
      break;
    if ((size_t)(me - ma) < 5)
      return 0;
    ma++;
    cs(ma, (size_t)(me - ma));
  }
  return 0;
}

int join_dbh_n1(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (t < 8 || k < 4)
    return 0;
  B8 *ma, *me;
  if (z) {
    ma = q;
    me = b + t;
  } else {
    ma = b;
    me = q + k;
  }
  cs(ma, (size_t)(me - ma));
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove
  return 0;
}

int join_dbh_n2(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (t < 8 || k < 4)
    return 0;
  B8 *ma, *me;
  if (z) {
    ma = q;
    me = q + k;
  } else {
    ma = b;
    me = b + t;
  }
  if (cnt())
    ma = b;
  cs(ma, (size_t)(me - ma));
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove
  return 0;
}

int join_dbh_n3(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (t < 8 || k < 4)
    return 0;
  B8 *ma = b, *me = b + t, *om = b;
  for (;;) {
    if (cnt()) {
      om = ma;
    }
    if (z++) {
      ma = q;
      me = q + k;
    } else {
      ma = b;
      me = b + t;
    }
    cs(om, (size_t)(me - om));
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove
  }
  return 0;
}

int join_dbh_n4(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (t < 8 || k < 4)
    return 0;
  B8 *ma, *me;
  if (z) {
    ma = q;
    me = q + k;
  } else {
    ma = b;
    me = b + t;
  }
  while (ma < me) {
    if (*ma == 3)
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove
      return 1;
    ma++;
    if (cnt())
      me = b + t;
  }
  return 0;
}

int join_dbh_n5(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (t < 8 || k < 4)
    return 0;
  B8 *ma, *me, *na, *ne;
  if (z) {
    ma = q;
    me = q + k;
    na = b;
    ne = b + t;
  } else {
    ma = b;
    me = b + t;
    na = q;
    ne = q + k;
  }
  while (ma < me) {
    if (*ma == 3)
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove
      return 1;
    if (cnt())
      ma++;
    else {
      B8 *x = ma;
      ma = na;
      na = x;
    }
  }
  return 0;
}

int join_dbh_g5(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (t < 8 || k < 4)
    return 0;
  B8 *ma, *me, *na, *ne;
  if (z) {
    ma = q;
    me = q + k;
    na = b;
    ne = b + t;
  } else {
    ma = b;
    me = b + t;
    na = q;
    ne = q + k;
  }
  while (ma < me) {
    if (*ma == 3)
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: Safe C cannot prove
      return 1;
    if (cnt())
      ma++;
    else {
      B8 *x = ma;
      ma = na;
      na = x;
      x = me;
      me = ne;
      ne = x;
    }
  }
  return 0;
}

int join_dbj_m1(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (pre > t)
    return 0;
  B8 *op = b + pre, *oe = b + t;
  while (1) {
    size_t o = cnt(), ml = cnt();
    if (o == 0 || o > (size_t)(op - b))
      return 0;
    B8 *ma = op - o;
    if ((size_t)(oe - op) < 16 || ml > (size_t)(oe - op) - 12) {
      return 0;
    }
    of(op, ma, (size_t)(oe - op), ml);
    op += ml;
  }
}

int join_dbj_m2(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (pre > t)
    return 0;
  B8 *op = b + pre, *oe = b + t;
  while (1) {
    size_t o = cnt(), ml = cnt();
    if (o > (size_t)(op - b))
      return 0;
    B8 *ma = op - o;
    if ((size_t)(oe - op) < 16 || ml > (size_t)(oe - op) - 12) {
      return 0;
    }
    of(op, ma, (size_t)(oe - op), ml);
    op += ml;
  }
}

int join_dbj_m3(B8 *__counted_by(t) b, size_t t, B8 *__counted_by(k) q,
                size_t k, int z, size_t pre) {
  if (pre > t)
    return 0;
  B8 *op = b + pre, *oe = b + t;
  {
    size_t o = cnt(), ml = cnt();
    if (o > (size_t)(op - b))
      return 0;
    B8 *ma = op - o;
    if ((size_t)(oe - op) < 16 || ml > (size_t)(oe - op) - 12) {
      return 0;
    }
    of(op, ma, (size_t)(oe - op), ml);
    op += ml;
  }
  return 0;
}

void join_dbl_g1(B *__counted_by(t) b, size_t t, size_t p, size_t pr)
    _Pre(p <= t) {
  B *op = b + p, *e = b + t, *lo = b;
  size_t o = rh();
  B *m = op - o;
  if (o > 0 && o > (size_t)(op - lo))
    return;
  u1(m, (size_t)(e - op));
}

void join_dbl_g2(B *__counted_by(t) b, size_t t, size_t p, size_t pr)
    _Pre(p <= t) {
  B *op = b + p, *e = b + t, *lo = b;
  size_t o = rh();
  B *m = op - o;
  if (o > (size_t)(op - lo))
    return;
  u1(m, (size_t)(e - op));
}

void join_dbl_g3(B *__counted_by(t) b, size_t t, size_t p, size_t pr)
    _Pre(p <= t) {
  B *op = b + p, *e = b + t, *lo = b;
  size_t o = rh();
  if (o > 0 && o > (size_t)(op - lo))
    return;
  B *m = op - o;
  u1(m, (size_t)(e - op));
}

void join_dbl_g5(B *__counted_by(t) b, size_t t, size_t p, size_t pr)
    _Pre(p <= t) {
  B *op = b + p, *e = b + t, *lo = b;
  size_t pf = 0;
  while (cnt_dbl()) {
    size_t o = rh();
    B *m = op - o;
    if (o > pf && o > (size_t)(op - lo))
      continue;
    u1(m, (size_t)(e - op));
  }
}

void join_dbl_g7(B *__counted_by(t) b, size_t t, size_t p, size_t pr)
    _Pre(p <= t) {
  B *op = b + p, *e = b + t, *lo = b + p - pr;
  if (pr > p)
    return;
  lo = b;
  while (cnt_dbl()) {
    size_t o = rh();
    B *m = op - o;
    if (o > pr && o > (size_t)(op - lo))
      continue;
    u1(m, (size_t)(e - op));
  }
}

void join_dbl_g8(B *__counted_by(t) b, size_t t, size_t p, size_t pr)
    _Pre(p <= t) {
  B *op = b + p, *e = b + t, *lo = b;
  while (cnt_dbl()) {
    size_t o = rh();
    B *m = op - o;
    if (o > 0 && o > (size_t)(op - lo))
      continue;
    u2(op, m, (size_t)(e - op));
    size_t l = cnt_dbl();
    if (l > (size_t)(e - op))
      return;
    op += l;
  }
}

void join_dbm_g2(B *__counted_by(t) b, size_t t, size_t p, int z) _Pre(p <= t) {
  B *op = b + p, *e = b + t, *lo = b;
  size_t o;
  B *m;
  if (z) {
    o = rh();
    m = op - o;
  } else {
    o = rh();
    m = op - o;
  }
  if (o > (size_t)(op - lo))
    return;
  u1(m, (size_t)(e - op));
}

void join_dbm_g3(B *__counted_by(t) b, size_t t, size_t p, int z) _Pre(p <= t) {
  B *op = b + p, *e = b + t, *lo = b;
  size_t o;
  B *m;
  while (cnt_dbm()) {
    o = rh();
    m = op - o;
    if (o > 7)
      goto in;
  }
  while (1) {
    o = rh();
    m = op - o;
  in:
    if (o > (size_t)(op - lo))
      continue;
    u1(m, (size_t)(e - op));
  }
}

void join_dbm_g4(B *__counted_by(t) b, size_t t, size_t p, int z) _Pre(p <= t) {
  B *op = b + p, *e = b + t, *lo = b;
  size_t o;
  B *m;
  while (cnt_dbm()) {
    o = rh();
    m = op - o;
    if (o > 7)
      goto in;
    if (op < e)
      op++;
  }
  while (1) {
    o = rh();
    m = op - o;
  in:
    if (o > (size_t)(op - lo))
      continue;
    u1(m, (size_t)(e - op));
    if (op < e)
      op++;
  }
}
