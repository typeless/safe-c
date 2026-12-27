/* The Safe C deflate (deflate.c, trees.c) against stock zlib, built as in
   diff.c. Plain C.
     deflate            round trips: inputs from empty to 1.2 MB, every level
                        and strategy, zlib, raw and gzip wrappers, small
                        windows and memLevels, input and output in chunks of
                        random size with flushes between them. The port must
                        write the same bytes and return the same codes as stock
                        zlib, and stock inflate must give back the input. Then
                        the rest of the API (deflateParams, dictionaries,
                        deflateCopy, deflatePrime, deflateBound, ...) and gzip
                        headers written through a small pending buffer.
     deflate bench FILE MB/s of each at levels 1, 6 and 9, median of 5 runs
     deflate trap WHAT  a gzip header whose extra field (WHAT = extra) or name
                        (WHAT = name) runs past the size given in extra_max or
                        name_max. The Safe C port must stop the program there;
                        the runner checks it does. */
#define Z_PREFIX
#define ZLIB_CONST
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "zlib.h"
#undef deflateInit2_
#undef deflate
#undef deflateEnd
#undef deflateReset
#undef deflateResetKeep
#undef deflateParams
#undef deflateTune
#undef deflateBound
#undef deflatePending
#undef deflatePrime
#undef deflateSetDictionary
#undef deflateGetDictionary
#undef deflateSetHeader
#undef deflateCopy
int deflateInit2_(z_streamp, int, int, int, int, int, const char *, int);
int deflate(z_streamp, int);
int deflateEnd(z_streamp);
int deflateReset(z_streamp);
int deflateResetKeep(z_streamp);
int deflateParams(z_streamp, int, int);
int deflateTune(z_streamp, int, int, int, int);
uLong deflateBound(z_streamp, uLong);
int deflatePending(z_streamp, unsigned *, int *);
int deflatePrime(z_streamp, int, int);
int deflateSetDictionary(z_streamp, const Bytef *, uInt);
int deflateGetDictionary(z_streamp, Bytef *, uInt *);
int deflateSetHeader(z_streamp, gz_headerp);
int deflateCopy(z_streamp, z_streamp);

typedef struct {
  int (*init2)(z_streamp, int, int, int, int, int, const char *, int);
  int (*def)(z_streamp, int);
  int (*end)(z_streamp);
  int (*reset)(z_streamp);
  int (*keep)(z_streamp);
  int (*params)(z_streamp, int, int);
  int (*tune)(z_streamp, int, int, int, int);
  uLong (*bound)(z_streamp, uLong);
  int (*pending)(z_streamp, unsigned *, int *);
  int (*prime)(z_streamp, int, int);
  int (*setdict)(z_streamp, const Bytef *, uInt);
  int (*getdict)(z_streamp, Bytef *, uInt *);
  int (*sethdr)(z_streamp, gz_headerp);
  int (*copy)(z_streamp, z_streamp);
} api;
static const api safe = {deflateInit2_, deflate, deflateEnd, deflateReset, deflateResetKeep, deflateParams,
                         deflateTune, deflateBound, deflatePending, deflatePrime,
                         deflateSetDictionary, deflateGetDictionary, deflateSetHeader, deflateCopy};
static const api stock = {z_deflateInit2_, z_deflate, z_deflateEnd, z_deflateReset, z_deflateResetKeep, z_deflateParams,
                          z_deflateTune, z_deflateBound, z_deflatePending, z_deflatePrime,
                          z_deflateSetDictionary, z_deflateGetDictionary, z_deflateSetHeader,
                          z_deflateCopy};

static unsigned long long rs;
static unsigned rnd(void) { rs = rs * 6364136223846793005ULL + 1442695040888963407ULL; return (unsigned)(rs >> 33); }

static unsigned long long h;
static void mix(const void *p, size_t n) {
  const unsigned char *b = p;
  for (size_t i = 0; i < n; i++) h = (h ^ b[i]) * 1099511628211ULL;
}
static void mixi(long v) { mix(&v, sizeof v); }

#define BIG (1200 * 1024)
static unsigned char *data, *comp, *back;
static size_t comp_cap;

/* Text, runs, random bytes and copies from up to 60 KB back (past a 32 KB
   window), in stretches of a few KB. */
static void make_mixed(unsigned char *p, size_t n) {
  size_t i = 0;
  while (i < n) {
    unsigned kind = rnd() % 4, len = 500 + rnd() % 6000;
    for (unsigned k = 0; k < len && i < n; k++, i++) {
      if (kind == 0) p[i] = "the quick brown fox jumps over the lazy dog "[rnd() % 44];
      else if (kind == 1) p[i] = (unsigned char)(k / 300);
      else if (kind == 2) p[i] = (unsigned char)rnd();
      else p[i] = i > 61440 ? p[i - 1 - rnd() % 61440] : (unsigned char)rnd();
    }
  }
}

/* Deflates in[0..n) with a schedule drawn from seed: input in chunks, room for
   output in chunks, a flush between input chunks now and then. Folds every
   return code and output byte into h; returns the bytes written to comp. */
static size_t run(const api *a, unsigned long long seed, const unsigned char *in, size_t n,
                  int level, int wbits, int mem, int strategy) {
  z_stream z; memset(&z, 0, sizeof z);
  rs = seed;
  int r = a->init2(&z, level, Z_DEFLATED, wbits, mem, strategy, ZLIB_VERSION, (int)sizeof z);
  mixi(r);
  if (r != Z_OK) return 0;
  int whole = rnd() % 3 == 0;
  size_t at = 0;
  do {
    size_t ic = whole ? n - at : 1 + rnd() % (rnd() % 4 ? 70000 : 300);
    if (ic > n - at) ic = n - at;
    z.next_in = in + at; z.avail_in = (uInt)ic;
    int flush = at + ic == n ? Z_FINISH :
                rnd() % 8 ? Z_NO_FLUSH : (int[]){Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_BLOCK}[rnd() % 4];
    do {
      size_t oc = whole ? comp_cap - z.total_out : 1 + rnd() % (rnd() % 4 ? 40000 : 50);
      if (oc > comp_cap - z.total_out) oc = comp_cap - z.total_out;
      z.next_out = comp + z.total_out; z.avail_out = (uInt)oc;
      r = a->def(&z, flush);
      mixi(r); mixi((long)z.avail_in);
    } while (z.avail_out == 0 && r != Z_STREAM_END && z.total_out < comp_cap);
    at += ic - z.avail_in;
  } while (r != Z_STREAM_END && r >= 0 && at <= n && z.total_out < comp_cap);
  mixi((long)z.total_in); mixi((long)z.total_out); mixi((long)z.adler); mixi(z.data_type);
  mix(comp, z.total_out);
  mixi(a->end(&z));
  return r == Z_STREAM_END ? (size_t)z.total_out : 0;
}

/* stock inflate of comp[0..m) must give in[0..n) */
static int inflates_to(const unsigned char *in, size_t n, size_t m, int wbits) {
  z_stream z; memset(&z, 0, sizeof z);
  if (wbits > 0 && wbits < 16) wbits = 15;  /* zlib and gzip headers carry the window */
  if (wbits < 0) wbits = -15;
  if (wbits > 16) wbits = 31;
  if (z_inflateInit2_(&z, wbits, ZLIB_VERSION, (int)sizeof z) != Z_OK) return 0;
  z.next_in = comp; z.avail_in = (uInt)m;
  z.next_out = back; z.avail_out = BIG;
  int r = z_inflate(&z, Z_FINISH);
  size_t got = z.total_out;
  z_inflateEnd(&z);
  return r == Z_STREAM_END && got == n && memcmp(back, in, n) == 0;
}

static long trips;

/* one configuration, stock then the port with the same schedule */
static int check(const char *what, const unsigned char *in, size_t n, int level, int wbits, int mem,
                 int strategy, unsigned long long seed) {
  unsigned long long hs, hp;
  h = 14695981039346656037ULL; run(&stock, seed, in, n, level, wbits, mem, strategy); hs = h;
  h = 14695981039346656037ULL; size_t m = run(&safe, seed, in, n, level, wbits, mem, strategy); hp = h;
  if (hs != hp) {
    printf("deflate: %s, level %d, windowBits %d, memLevel %d, strategy %d, seed %llu: differs from stock zlib\n",
           what, level, wbits, mem, strategy, seed);
    return 1;
  }
  if (!inflates_to(in, n, m, wbits)) {
    printf("deflate: %s, level %d, windowBits %d, strategy %d: does not inflate back to the input\n",
           what, level, wbits, strategy);
    return 1;
  }
  trips++;
  return 0;
}

static int t_roundtrip(void) {
  static const char *const names[] = {"empty", "1 byte", "100 KB of one byte", "64 KB random",
                                      "200 KB text", "1.2 MB mixed"};
  size_t sizes[] = {0, 1, 100000, 65536, 200000, BIG};
  unsigned char *in[6];
  for (int k = 0; k < 6; k++) in[k] = malloc(sizes[k] ? sizes[k] : 1);
  rs = 7;
  in[1][0] = 'x';
  memset(in[2], 'a', sizes[2]);
  for (size_t i = 0; i < sizes[3]; i++) in[3][i] = (unsigned char)rnd();
  for (size_t i = 0; i < sizes[4]; i++) in[4][i] = "the quick brown fox jumps over the lazy dog\n"[rnd() % 44];
  make_mixed(in[5], sizes[5]);
  static const int wbits[] = {15, -15, 31, 9, -10, 25};
  int bad = 0;
  unsigned long long seed = 1;
  for (int k = 0; k < 6; k++)
    for (int level = 0; level <= 9; level++)
      for (int strategy = 0; strategy <= Z_FIXED; strategy++, seed++) {
        int w = wbits[seed % 6], mem = k == 5 ? 8 : 1 + (int)(seed % 9);
        bad |= check(names[k], in[k], sizes[k], level, w, mem, strategy, seed);
        if (bad) goto out;
      }
out:
  for (int k = 0; k < 6; k++) free(in[k]);
  return bad;
}

/* deflateParams between chunks, deflateTune, deflateReset, deflateBound,
   deflatePending, deflatePrime */
static void t_api(const api *a) {
  size_t n = 300000;
  for (int raw = 0; raw < 2; raw++) {
    z_stream z; memset(&z, 0, sizeof z);
    mixi(a->init2(&z, 1, Z_DEFLATED, raw ? -15 : 15, 8, Z_DEFAULT_STRATEGY, ZLIB_VERSION, (int)sizeof z));
    mixi((long)a->bound(&z, (uLong)n));
    if (raw) mixi(a->prime(&z, 5, 0x15));
    z.next_out = comp; z.avail_out = (uInt)comp_cap;
    static const int lv[] = {1, 9, 0, 4, 6, 0, 2, 9};
    for (int i = 0; i < 8; i++) {
      z.next_in = data + i * (n / 8); z.avail_in = (uInt)(n / 8);
      mixi(a->def(&z, i % 3 ? Z_NO_FLUSH : Z_BLOCK));
      unsigned pend = 0; int bits = 0;
      mixi(a->pending(&z, &pend, &bits)); mixi(pend); mixi(bits);
      mixi(a->params(&z, lv[i], i % 5));
      if (i == 4) mixi(a->tune(&z, 8, 16, 128, 512));
    }
    z.avail_in = 0;
    mixi(a->def(&z, Z_FINISH));
    mixi((long)z.total_out); mix(comp, z.total_out);
    mixi(a->reset(&z));
    z.next_in = data; z.avail_in = 5000; z.next_out = comp; z.avail_out = (uInt)comp_cap;
    mixi(a->def(&z, Z_FINISH));
    mixi((long)z.total_out); mix(comp, z.total_out);
    mixi(a->end(&z));
  }
}

/* deflateSetDictionary (zlib and raw, short and longer than the window),
   deflateGetDictionary into a buffer of exactly the size it reports */
static void t_dict(const api *a) {
  static const int wb[] = {15, -15, 9};
  static const size_t dl[] = {60, 70000, 600};
  for (int t = 0; t < 3; t++) {
    z_stream z; memset(&z, 0, sizeof z);
    mixi(a->init2(&z, 6, Z_DEFLATED, wb[t], 8, Z_DEFAULT_STRATEGY, ZLIB_VERSION, (int)sizeof z));
    mixi(a->setdict(&z, data + 1000, (uInt)dl[t]));
    mixi((long)z.adler);
    uInt len = 0;
    mixi(a->getdict(&z, NULL, &len)); mixi(len);
    unsigned char *d = malloc(len ? len : 1);  /* exact size, so ASan sees an overrun */
    mixi(a->getdict(&z, d, &len)); mix(d, len);
    free(d);
    z.next_in = data; z.avail_in = 40000; z.next_out = comp; z.avail_out = (uInt)comp_cap;
    mixi(a->def(&z, Z_FINISH));
    mixi((long)z.total_out); mix(comp, z.total_out);
    mixi(a->getdict(&z, NULL, &len)); mixi(len);
    mixi(a->end(&z));
  }
}

static void *dirty_alloc(void *opaque, uInt items, uInt size) {
  (void)opaque;
  void *p = malloc((size_t)items * size);
  if (p) memset(p, 0xa5, (size_t)items * size);
  return p;
}
static void plain_free(void *opaque, void *p) { (void)opaque; free(p); }

/* deflateCopy mid-stream, with pending output and symbols buffered; both
   streams then finish the same input and must write the same bytes */
static void t_copy(const api *a) {
  for (int level = 0; level <= 9; level += 3) {
    z_stream z, c; memset(&z, 0, sizeof z);
    z.zalloc = dirty_alloc; z.zfree = plain_free;
    mixi(a->init2(&z, level, Z_DEFLATED, 31, 8, Z_DEFAULT_STRATEGY, ZLIB_VERSION, (int)sizeof z));
    z.next_in = data; z.avail_in = 150000; z.next_out = comp; z.avail_out = 999;
    mixi(a->def(&z, Z_NO_FLUSH));
    mixi(a->copy(&c, &z));
    unsigned char *o1 = comp + 1000, *o2 = comp + 400000;
    z.next_out = o1; z.avail_out = 300000; c.next_out = o2; c.avail_out = 300000;
    mixi(a->def(&z, Z_FINISH)); mixi(a->def(&c, Z_FINISH));
    mixi((long)z.total_out); mixi((long)c.total_out);
    mix(o1, (size_t)(z.next_out - o1)); mix(o2, (size_t)(c.next_out - o2));
    if (z.total_out != c.total_out || memcmp(o1, o2, (size_t)(z.next_out - o1))) mixi(-1);
    mixi(a->end(&z)); mixi(a->end(&c));
  }
}

/* deflateResetKeep with input still in the window, then level 0: the new stream
   holds only what is given after the reset. */
static void t_keep(const api *a) {
  for (int level = 1; level <= 9; level++)
    for (unsigned n = 1; n < 70000; n = n * 3 + 1) {
      z_stream z; memset(&z, 0, sizeof z);
      z.zalloc = dirty_alloc; z.zfree = plain_free;
      mixi(a->init2(&z, level, Z_DEFLATED, -15, 8, 0, ZLIB_VERSION, (int)sizeof z));
      z.next_in = data; z.avail_in = 200; z.next_out = comp; z.avail_out = 300000;
      mixi(a->def(&z, Z_NO_FLUSH));
      unsigned char *start = z.next_out;
      mixi(a->keep(&z)); mixi(a->params(&z, 0, 0));
      z.next_in = data + 200; z.avail_in = n;
      mixi(a->def(&z, Z_FINISH));
      mix(start, (size_t)(z.next_out - start)); mixi(a->end(&z));
    }
}

/* Random calls on one stream: input and output in small chunks with flushes,
   deflateParams to any level and strategy, dictionaries, and deflateCopy at any
   point, after which the copy goes on and the original is dropped. */
static void t_random(const api *a) {
  rs = 77;
  for (int t = 0; t < 1500; t++) {
    z_stream both[2], *z = both; memset(both, 0, sizeof both);
    z->zalloc = dirty_alloc; z->zfree = plain_free;
    int wbits = 9 + (int)(rnd() % 7), raw = rnd() % 3 == 0;
    size_t at = rnd() % (BIG - 200000), left = rnd() % (t % 8 ? 30000 : 200000), cap = 600000;
    mixi(a->init2(z, (int)(rnd() % 10), Z_DEFLATED, raw ? -wbits : wbits, 1 + (int)(rnd() % 9),
                  (int)(rnd() % 5), ZLIB_VERSION, (int)sizeof *z));
    unsigned step = 1 + rnd() % (rnd() % 2 ? 300 : 40000);
    if (rnd() % 4 == 0) mixi(a->setdict(z, data + rnd() % 1000, rnd() % 70000));
    z->next_in = data + at; z->next_out = comp; z->avail_out = 0;
    int r = Z_OK;
    for (int calls = 0; calls < 100000 && r != Z_STREAM_END; calls++) {
      if (z->avail_in == 0) { unsigned n = 1 + rnd() % step; if (n > left) n = (unsigned)left; z->avail_in = n; left -= n; }
      if (z->avail_out == 0) { unsigned n = 1 + rnd() % step; if (n > cap) n = (unsigned)cap; z->avail_out = n; cap -= n; }
      unsigned what = rnd() % 40;
      if (what == 0) {
        mixi(a->params(z, (int)(rnd() % 10), (int)(rnd() % 5)));
      } else if (what == 1) {
        z_stream *c = z == both ? both + 1 : both;
        mixi(a->copy(c, z)); mixi(a->end(z)); z = c;
      } else if (what == 2 && raw) {
        mixi(a->setdict(z, data + rnd() % 1000, rnd() % 40000));
      }
      r = a->def(z, left == 0 ? Z_FINISH : rnd() % 6 ? Z_NO_FLUSH : (int)(rnd() % 4));
      mixi(r); mixi((long)z->avail_in); mixi((long)z->avail_out);
      if (r == Z_STREAM_ERROR || cap == 0) break;
    }
    mixi((long)z->total_out); mix(comp, z->total_out);
    mixi(a->end(z));
  }
}

/* gzip headers: fields with and without the *_max sizes, an extra field and
   name longer than pending_buf (512 bytes at memLevel 1), header CRC, output
   1 to 7 bytes per call. Stock inflate reads the header back. */
static void t_header(const api *a) {
  size_t xl = 3000, nl = 1000;
  unsigned char *extra = malloc(xl), *name = malloc(nl + 1);
  for (size_t i = 0; i < xl; i++) extra[i] = (unsigned char)(i * 7);
  for (size_t i = 0; i < nl; i++) name[i] = (unsigned char)('a' + i % 26);
  name[nl] = 0;
  for (int t = 0; t < 4; t++) {
    gz_header hd; memset(&hd, 0, sizeof hd);
    hd.text = t & 1; hd.time = 0x12345678; hd.os = 3; hd.hcrc = t != 2;
    hd.extra = extra; hd.extra_len = (uInt)(t < 2 ? xl : 17);
    hd.name = t == 3 ? NULL : name;
    hd.comment = (Bytef *)"a comment";
    if (t & 1) { hd.extra_max = (uInt)xl; hd.name_max = (uInt)nl + 1; hd.comm_max = 10; }
    z_stream z; memset(&z, 0, sizeof z);
    mixi(a->init2(&z, 6, Z_DEFLATED, 31, 1, Z_DEFAULT_STRATEGY, ZLIB_VERSION, (int)sizeof z));
    mixi(a->sethdr(&z, &hd));
    mixi((long)a->bound(&z, 2000));
    z.next_in = data; z.avail_in = 2000;
    int r;
    do {
      z.next_out = comp + z.total_out; z.avail_out = 1 + (uInt)(z.total_out % 7);
      r = a->def(&z, Z_FINISH);
      mixi(r);
    } while (r == Z_OK);
    size_t m = z.total_out;
    mixi((long)m); mix(comp, m);
    mixi(a->end(&z));

    unsigned char ex[4000], nm[1100], cm[20];
    gz_header g; memset(&g, 0, sizeof g);
    g.extra = ex; g.extra_max = sizeof ex; g.name = nm; g.name_max = sizeof nm;
    g.comment = cm; g.comm_max = sizeof cm;
    memset(&z, 0, sizeof z);
    z_inflateInit2_(&z, 31, ZLIB_VERSION, (int)sizeof z);
    z_inflateGetHeader(&z, &g);
    z.next_in = comp; z.avail_in = (uInt)m; z.next_out = back; z.avail_out = BIG;
    r = z_inflate(&z, Z_FINISH);
    int ok = r == Z_STREAM_END && z.total_out == 2000 && !memcmp(back, data, 2000) &&
             g.done == 1 && g.extra_len == hd.extra_len && !memcmp(ex, extra, hd.extra_len) &&
             g.text == hd.text && g.time == hd.time && g.os == 3 && g.hcrc == hd.hcrc &&
             (hd.name ? !strcmp((char *)nm, (char *)name) : g.name == NULL) && !strcmp((char *)cm, "a comment");
    mixi(ok);
    if (!ok) printf("deflate: gzip header %d does not read back\n", t);
    z_inflateEnd(&z);
  }
  free(extra); free(name);
}

/* a header whose extra field or name runs past its given size */
static int trap(const char *what) {
  unsigned char *extra = malloc(16), *name = malloc(8);
  memset(extra, 1, 16);
  memcpy(name, "12345678", 8);  /* no 0 */
  gz_header hd; memset(&hd, 0, sizeof hd);
  if (!strcmp(what, "extra")) { hd.extra = extra; hd.extra_len = 17; hd.extra_max = 16; }
  else { hd.name = name; hd.name_max = 8; }
  z_stream z; memset(&z, 0, sizeof z);
  deflateInit2_(&z, 6, Z_DEFLATED, 31, 8, Z_DEFAULT_STRATEGY, ZLIB_VERSION, (int)sizeof z);
  deflateSetHeader(&z, &hd);
  z.next_in = data; z.avail_in = 100; z.next_out = comp; z.avail_out = 1000;
  deflate(&z, Z_FINISH);
  printf("deflate trap %s: not stopped\n", what);
  return 1;
}

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec / 1e9; }
static int cmpd(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return x < y ? -1 : x > y; }

static int bench(const char *file) {
  FILE *f = fopen(file, "rb"); if (!f) return 1;
  fseek(f, 0, SEEK_END); size_t n = (size_t)ftell(f); rewind(f);
  unsigned char *in = malloc(n), *out[2];
  if (fread(in, 1, n, f) != n) return 1;
  fclose(f);
  size_t cap = n + n / 100 + 1000, got[2];
  out[0] = malloc(cap); out[1] = malloc(cap);
  static const int levels[] = {1, 6, 9};
  for (int l = 0; l < 3; l++) {
    double t[2][5];
    for (int r = 0; r < 5; r++)
      for (int k = 0; k < 2; k++) {
        const api *a = k ? &safe : &stock;
        z_stream z; memset(&z, 0, sizeof z);
        double t0 = now();
        a->init2(&z, levels[l], Z_DEFLATED, 15, 8, Z_DEFAULT_STRATEGY, ZLIB_VERSION, (int)sizeof z);
        z.next_in = in; z.avail_in = (uInt)n; z.next_out = out[k]; z.avail_out = (uInt)cap;
        if (a->def(&z, Z_FINISH) != Z_STREAM_END) return 1;
        got[k] = z.total_out;
        a->end(&z);
        t[k][r] = now() - t0;
      }
    if (got[0] != got[1] || memcmp(out[0], out[1], got[0])) { printf("level %d: outputs differ\n", levels[l]); return 1; }
    qsort(t[0], 5, sizeof(double), cmpd); qsort(t[1], 5, sizeof(double), cmpd);
    printf("level %d: stock %.1f MB/s, Safe C %.1f MB/s (%.3fx), %.1f%% of input\n", levels[l],
           n / t[0][2] / 1e6, n / t[1][2] / 1e6, t[0][2] / t[1][2], 100.0 * got[0] / n);
  }
  return 0;
}

int main(int argc, char **argv) {
  comp_cap = 2 * BIG;
  data = malloc(BIG); comp = malloc(comp_cap); back = malloc(BIG);
  rs = 3;
  make_mixed(data, BIG);
  if (argc > 2 && !strcmp(argv[1], "trap")) return trap(argv[2]);
  if (argc > 2 && !strcmp(argv[1], "bench")) return bench(argv[2]);
  if (t_roundtrip()) return 1;
  static const struct { void (*run)(const api *); const char *name; } tests[] = {
      {t_api, "deflateParams and the rest"}, {t_dict, "dictionary"}, {t_copy, "deflateCopy"},
      {t_keep, "deflateResetKeep"}, {t_random, "random calls"}, {t_header, "gzip header"}};
  int bad = 0;
  for (size_t t = 0; t < sizeof tests / sizeof *tests; t++) {
    unsigned long long hs, hp;
    h = 14695981039346656037ULL; tests[t].run(&stock); hs = h;
    h = 14695981039346656037ULL; tests[t].run(&safe); hp = h;
    if (hs != hp) { printf("deflate: %s differs from stock zlib\n", tests[t].name); bad = 1; }
  }
  if (!bad)
    printf("deflate: %ld round trips, deflateParams, dictionary, deflateCopy, deflateResetKeep, random calls, gzip header the same as stock zlib\n", trips);
  free(data); free(comp); free(back);
  return bad;
}
