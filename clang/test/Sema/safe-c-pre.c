// RUN: %clang_cc1 -fsyntax-only -triple arm64-apple-macosx -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s
// _Pre(cond): every caller proves cond when it is compiled, whether or not its
// own bounds are proven, and the body can rely on it.

__bounds_proven static int get(const int *__counted_by(n) p, int n, int i)
    _Pre(0 <= i && i < n) { // expected-note 9 {{the '_Pre' is here}}
  return p[i];
}
__bounds_proven static void swap(int *__counted_by(n) a, int n, int i, int j)
    _Pre(0 <= i && i < n && 0 <= j && j < n) {
  int t = a[i];
  a[i] = a[j];
  a[j] = t;
}
__bounds_proven static unsigned rd32(const unsigned char *__counted_by(n) p,
                                     unsigned long n, unsigned long off)
    _Pre(off + 4 <= n) { // expected-note {{the '_Pre' is here}}
  return p[off] | p[off + 1] << 8 | p[off + 2] << 16 |
         (unsigned)p[off + 3] << 24;
}

// Accepted.
__bounds_proven void reverse(int *__counted_by(n) a, int n) {
  for (int i = 0, j = n - 1; i < j; i++, j--)
    swap(a, n, i, j);
}
int checked(const int *__counted_by(n) p, int n, int i) {
  if (i < 0 || i >= n)
    return -1;
  return get(p, n, i);
}
unsigned header(const unsigned char *__counted_by(n) p, unsigned long n) {
  return n < 8 ? 0 : rd32(p, n, 4);
}
// A requirement passed on to the next caller.
static int first(const int *__counted_by(n) p, int n) _Pre(n > 0) {
  return get(p, n, 0);
}
int use_first(void) {
  int a[3] = {1, 2, 3};
  return first(a, 3);
}

// Refused: not proven, from any kind of caller.
int plain(const int *__counted_by(n) p, int n, int i) {
  return get(p, n, i); // expected-error {{cannot prove '0 <= i', which 'get' requires of every caller}} \
                       // expected-note {{for example: if (0 > i) return -1;}}
}
__bounds_proven int proven(const int *__counted_by(n) p, int n, int i) {
  if (i < 0)
    return 0;
  return get(p, n, i); // expected-error {{cannot prove 'i < n', which 'get' requires of every caller}} \
                       // expected-note {{for example: if (i >= n) return -1;}}
}
unsigned near_max(const unsigned char *__counted_by(n) p, unsigned long n,
                  unsigned long off) {
  if (off + 4 > n) // wraps when off is near the largest value
    return 0;
  return rd32(p, n, off); // expected-error {{cannot prove 'off + 4 <= n', which 'rd32' requires of every caller}} \
                          // expected-note {{for example: if (n < 4 || off > n - 4) return -1;}}
}
// The value checked is not the value passed.
int stale(const int *__counted_by(n) p, int n, int i) {
  if (i < 0 || i >= n)
    return -1;
  i++;
  return get(p, n, i); // expected-error {{cannot prove 'i < n'}} expected-note {{for example}}
}
int old_value(const int *__counted_by(4) p, int i) {
  if (i < 0 || i >= 4)
    return -1;
  return get(p, 4, i++); // the callee gets the value that was checked
}
int new_value(const int *__counted_by(4) p, int i) {
  if (i < 0 || i >= 4)
    return -1;
  return get(p, 4, ++i); // expected-error {{cannot prove '(++i) < 4'}} expected-note 0+ {{for example}}
}
int bump(int *i) { return *i = 9; }
struct box { int i; };
int bump_box(struct box *b) { b->i = 9; return 4; }
int other_arg(const int *__counted_by(4) p, struct box *b) {
  if (b->i < 0 || b->i >= 4)
    return -1;
  // The order of evaluation of arguments is not specified.
  return get(p, bump_box(b), b->i); // expected-error {{cannot prove '0 <= b->i'}} expected-note 0+ {{for example}} \
                                    // expected-error 0+ {{}}
}
int converted(const int *__counted_by(4) p, unsigned long i) {
  if (i > 0xffffffff)
    return -1;
  return get(p, 4, i); // expected-error {{cannot prove '0 <= i'}} expected-note {{for example}} expected-error 0+ {{}}
}
// Wherever the call is written.
int in_vla(const int *__counted_by(4) p, int i) {
  int v[get(p, 4, i)]; // expected-error {{cannot prove '0 <= i'}} expected-note {{for example}} expected-error 0+ {{}}
  return sizeof v != 0;
}
int in_expr(const int *__counted_by(4) p, int i) {
  return ({ get(p, 4, i); }) + 1; // expected-error {{cannot prove '0 <= i'}} expected-note {{for example}} expected-error 0+ {{}}
}
int loop(const int *__counted_by(n) p, int n) {
  int s = 0;
  for (int i = 0; i <= n; i++)
    s += get(p, n, i); // expected-error {{cannot prove '0 <= i'}} expected-note {{for example}} (n may be INT_MAX: then 'i++' wraps)
  return s;
}

// A pointer to the function would lose the requirement.
int (*fp)(const int *__counted_by(n), int n, int) = get; // expected-error {{this function has a _Pre, which a call through the converted pointer would not prove}}

// The condition itself.
int g;
void c1(int a, int b) _Pre(a * b < 4);         // expected-error {{'a * b' cannot be in a '_Pre'}}
void c2(int a) _Pre(a < g);                    // expected-error {{'g' cannot be in a '_Pre'}}
void c3(int a, int b, int c) _Pre(a + b < c);  // expected-error {{may relate at most two parameters}}
void c4(int a, int b) _Pre(a < 1 || b < 1);    // expected-error {{cannot be in a '_Pre'}}
void c5(int *_Nullable p) _Pre(p != 0);        // expected-error {{'p' is not an integer}}
void c6(int a) _Pre(1 < 2);                    // expected-error {{this comparison names no parameter}}
void c7(int a) _Pre(a);                        // expected-error {{cannot be in a '_Pre'}}
extern int c8 _Pre(1 < 4);                     // expected-error {{_Pre and _Post apply to a function or a pointer to a function}}

// Callers before a redeclaration used the first one.
void r1(int a);
void before_r1(void) { r1(9); }
void r1(int a) _Pre(a < 4); // expected-error {{'r1' gets a contract after it is used or defined}}
void r2(int a) _Pre(a < 4);
void r2(int b) _Pre(b <= 3); // the same condition
void r2(int a);
void r3(int a) _Pre(a < 4); // expected-note {{previous declaration is here}}
void r3(int a) _Pre(a < 5); // expected-error {{conflicting types for 'r3'}}
