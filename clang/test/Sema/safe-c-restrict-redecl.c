// A 'restrict' that a later declaration adds is refused: a call before it was
// not checked, and code generation reads the definition's 'restrict'.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -verify %s

static int apart(int *p, int *q);
static int between(void) { int a = 3; return apart(&a, &a); }
static int apart(int *restrict p, int *q) { *p = 1; *q = 7; return *p; } // expected-error {{'apart' gains a promise}}

static int kept(int *restrict p, int *q);
static int kept(int *restrict p, int *q) { *p = 1; *q = 7; return *p; }

static int given_up(int *restrict p, int *q);
static int given_up(int *p, int *q) { *p = 1; *q = 7; return *p; }

static int again(int *restrict p, int *q);
static int again(int *p, int *q);
static int again(int *restrict p, int *q) { *p = 1; *q = 7; return *p; }

int calls(void) {
  int a = 1, b = 2;
  return between() + kept(&a, &b) + given_up(&a, &b) + again(&a, &b);
}
