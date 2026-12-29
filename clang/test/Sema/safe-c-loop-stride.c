// A pointer that every pass of a loop moves by a multiple of one constant stops
// that far apart, so a test before the last step leaves room for the rest.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

typedef unsigned char byte;
int more(void) _Writes();

int by_four(const int *__counted_by(64) b) {
  const int *s = b, *e = b + 64;
  int r = 0;
  while (s < e) {
    r += s[0] + s[3];
    s += 4;
  }
  return r;
}
int by_four_or_eight(const byte *__counted_by(300) b, int c) {
  const byte *s = b, *e = b + 296;
  if (c)
    s += 4;
  while (s < e) {
    c += s[3];
    s += c & 1 ? 4 : 8;
    if (s > e)
      break;
  }
  return c;
}
// The steps are inside the test, as in zlib's longest_match.
int by_two(const byte *__counted_by(259) b) {
  const byte *s = b + 2, *e = b + 258;
  do {
  } while (*++s == 1 && *++s == 1 && s < e);
  return 0;
}
int in_a_loop(const byte *__counted_by(n + 259) b, unsigned n) _Pre(n <= 1000);
int in_a_loop(const byte *__counted_by(n + 259) b, unsigned n) {
  const byte *s = b + n, *e = b + n + 258;
  do {
    if (more())
      continue;
    s += 2;
    do {
    } while (*++s == 1 && *++s == 1 && s < e);
    s = e - 258;
  } while (more());
  return 0;
}
// Each loop keeps the strides of the loops around it past a join.
int nested(const byte *__counted_by(4096) b) {
  const byte *e = b + 4000, *s, *t, *u, *v;
  int r = 0;
  for (s = b; s < e; s += 2) {
    r += s[92];
    for (t = b + 1; t < e; t += 4) {
      r += t[94];
      for (u = b + 2; u < e; u += 6) {
        r += u[96];
        for (v = b + 3; v < e; v += 8) {
          r += v[96];
          if (more())
            continue;
          r++;
        }
      }
    }
  }
  return r;
}

// A stride lowers the bound that the inner loop is entered with below the one
// that its test states.
int from_a_stride(const byte *__counted_by(n + 13) b, unsigned n) _Pre(n <= 1000);
int from_a_stride(const byte *__counted_by(n + 13) b, unsigned n) {
  const byte *s, *t = b + n, *e = b + n + 6;
  int r = 0;
  while (t < e) {
    s = t;
    do {
      r += s[7];
      s += 4;
    } while (s < e);
    t += 2;
  }
  return r;
}
// The first pass of each loop moves its pointer by 64, and a later one may not.
void chunks(void) {
  char a[256], b[256], c[256];
  char *__indexable p = a, *__indexable q = b, *__indexable r = c;
  unsigned long l = 256, m, n;
  while (l) {
    unsigned long i = l > 64 ? 64 : l;
    p += i;
    l -= i;
    q = b;
    m = 256;
    while (m) {
      unsigned long j = m > 64 ? 64 : m;
      q += j;
      m -= j;
      r = c;
      n = 256;
      while (n) {
        unsigned long k = n > 64 ? 64 : n;
        r += k;
        n -= k;
      }
    }
  }
}

int one_short(const int *__counted_by(62) b) {
  const int *s = b, *e = b + 62;
  int r = 0;
  while (s < e) {
    r += s[2]; // expected-error {{cannot prove 's[2]' is in bounds}} expected-note {{index the object}}
    s += 4;
  }
  return r;
}
int wrong_start(const byte *__counted_by(259) b) {
  const byte *s = b + 1, *e = b + 258;
  do {
  } while (*++s == 1 && *++s == 1 && s < e); // expected-error 2{{cannot prove '*++s' is in bounds}} expected-note 2{{index the object}}
  return 0;
}
int two_starts(const byte *__counted_by(259) b, int c) {
  const byte *s = b + 2, *e = b + 258;
  if (c)
    s++;
  do {
  } while (*++s == 1 && *++s == 1 && s < e); // expected-error 2{{cannot prove '*++s' is in bounds}} expected-note 2{{index the object}}
  return 0;
}
int moved_inside(const byte *__counted_by(259) b, int c) {
  const byte *s = b + 2, *e = b + 258;
  do {
    if (c)
      s = b + 3;
  } while (*++s == 1 && *++s == 1 && s < e); // expected-error 2{{cannot prove '*++s' is in bounds}} expected-note 2{{index the object}}
  return 0;
}
int step_by_a_value(const byte *__counted_by(257) b, unsigned n) {
  const byte *s = b, *e = b + 257;
  int c = 0;
  while (s < e) {
    c += s[1]; // expected-error {{cannot prove 's[1]' is in bounds}} expected-note {{index the object}}
    s += (n & 1) + 1;
  }
  return c;
}
// A counter's sum may wrap, and then it is not a multiple of 3 any more.
int counter(const byte *__counted_by(257) b) {
  int c = 0;
  for (byte i = 0; more(); i += 3)
    if (i < 254)
      c += b[i + 2];
    else if (i < 255)
      c += b[i + 3]; // expected-error {{cannot prove}} expected-note {{check it first}}
  return c;
}
