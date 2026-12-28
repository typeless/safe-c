// A pointer that is null on one arm keeps where the other arm leaves it, and
// what that arm shows holds again where the pointer is tested not null.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

int input(void);
void take(char *__counted_by_or_null(n) _Nullable p, unsigned long n);
void take_int(char *__counted_by_or_null(n) _Nullable p, int n);
void need(int b) _Pre(0 <= b); // expected-note 0+{{'_Pre' is here}}

void chosen(char *__counted_by(n) p, int n, int b, int c) {
  if (b < 0 || b > n)
    return;
  take_int(c ? p + b : 0, n - b);
}

void stored(char *__counted_by(n) p, int n, int b, int c) {
  if (b < 0 || b > n)
    return;
  char *_Nullable q = 0;
  if (c)
    q = p + b;
  if (q && b < n)
    q[n - 1 - b] = 1;
}

void tested(char *__counted_by(n) p, int n, int end, int b) {
  if (end > n || b > end)
    return;
  take(b >= 0 ? p + b : 0, (unsigned long)(end - b));
}

void arm(char *_Nonnull p, int b) {
  char *_Nullable q = b >= 0 ? p : 0;
  if (q)
    need(b);
}

void null_arm(char *_Nonnull p, int b) {
  char *_Nullable q = b >= 0 ? p : 0;
  if (!q)
    need(b); // expected-error {{cannot prove '0 <= b'}} expected-note {{check it before the call}}
}

void either_arm(char *_Nonnull p, int b, int c) {
  char *_Nullable q = 0;
  if (b >= 0)
    q = p;
  if (c)
    q = p;
  if (q)
    need(b); // expected-error {{cannot prove '0 <= b'}} expected-note {{check it before the call}}
}

void changed(char *_Nonnull p, int b) {
  char *_Nullable q = b >= 0 ? p : 0;
  b = b - 1;
  if (q)
    need(b); // expected-error {{cannot prove '0 <= b'}} expected-note {{check it before the call}}
}

void past(char *__counted_by(n) p, int n, int b, int c) {
  if (b < 0 || b > n)
    return;
  take_int(c ? p + b : 0, n - b + 1); // expected-error {{holds as much as the size or count}} expected-note 0+{{}}
}

void two(char *__counted_by(n) p, int n, int b, int c, int d) {
  if (b < 0 || b >= n || d < 0 || d >= n)
    return;
  char *_Nullable q = c == 1 ? p + b : c == 2 ? p + d : 0;
  if (q)
    q[n - 1 - b] = 1; // expected-error {{may be past the end}} expected-note 0+{{}}
}

void read_again(char *__counted_by(n) p, int n, int b, int c) {
  if (b < 0 || b >= n)
    return;
  char *_Nullable q = c ? p + b : 0;
  b = input();
  if (b < 0 || b >= n)
    return;
  if (q)
    q[n - 1 - b] = 1; // expected-error {{may be past the end}} expected-note 0+{{}}
}

void next_round(char *__counted_by(n) p, int n, int c, int t) {
  char *_Nullable q = 0;
  for (int i = 0; i < t; i++) {
    int k = input();
    if (k < 0 || k >= n)
      return;
    if (q)
      q[n - 1 - k] = 1; // expected-error {{may be past the end}} expected-note 0+{{}}
    if (c)
      q = p + k;
    else
      q = 0;
  }
}
