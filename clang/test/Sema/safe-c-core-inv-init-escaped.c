// The initializer of a struct that holds an _Invariant, whose address
// escapes, is checked where its stores land: the core lowers it into a
// staging slot, checks there each invariant it holds, and copies the slot to
// the object.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h %s 2>&1 | FileCheck %s \
// RUN:   --check-prefix=COMPARE --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;

typedef struct {
  size_t n;
  size_t cap;
} _Invariant(n <= cap) out;

void use(out *o);

void designated(size_t c) {
  out o = {.cap = c, .n = 0};
  use(&o);
}

void zeroed(void) {
  out o = {0};
  use(&o);
}

void escaped_twice(size_t c) {
  out o = {.cap = c, .n = 0};
  use(&o);
  out p = {.n = 1, .cap = 2};
  use(&p);
}

void too_many(size_t c) {
  // COMPARE: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '(c + 1) <= c' for this initializer of 'out', as its invariant requires
  out o = {.n = c + 1, .cap = c};
  use(&o);
}

struct pair {
  out first;
  out second;
  int tag;
};

void use_pair(struct pair *p);

void outer_zeroed(void) {
  struct pair p = {0};
  use_pair(&p);
}

void outer_nested(size_t c) {
  struct pair p = {.first = {.cap = c, .n = 0}, .tag = 1};
  use_pair(&p);
}

void outer_nested_too_many(size_t c) {
  // COMPARE: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '(c + 1) <= c' for this initializer of 'out', as its invariant requires
  struct pair p = {.second = {.n = c + 1, .cap = c}};
  use_pair(&p);
}

typedef struct {
  char *__counted_by(cap) buf;
  size_t cap;
  size_t n;
} _Invariant(n <= cap) vec;

void use_vec(vec *v);

void local_buffer(void) {
  char buf[16];
  vec v = {.buf = buf, .cap = sizeof buf, .n = 0};
  use_vec(&v);
}

void outer_value(const out *q) {
  struct pair p = {.first = *q};
  use_pair(&p);
}

struct row {
  out a[2];
  int tag;
};

void use_row(struct row *r);

void outer_array(void) {
  struct row r = {0};
  use_row(&r);
}

typedef struct {
  size_t n;
  size_t cap;
} _Invariant(cap >= 1 && n <= cap) pos;

struct both {
  pos a;
  size_t n;
  size_t cap;
} _Invariant(n <= cap);

void use_both(struct both *b);

void member_left_zero(void) {
  // COMPARE: :[[@LINE+1]]:{{[0-9]+}}: error: 'pos' starts as zero bytes here, which break its invariant '
  struct both b = {.n = 0};
  use_both(&b);
}

void member_left_zero_local(void) {
  // COMPARE: :[[@LINE+1]]:{{[0-9]+}}: error: 'pos' starts as zero bytes here, which break its invariant '
  struct both b = {.n = 0};
}

struct plain {
  pos a;
  int t;
};

void use_plain(struct plain *w);

void outer_member_left_zero(void) {
  // COMPARE: :[[@LINE+1]]:{{[0-9]+}}: error: 'pos' starts as zero bytes here, which break its invariant '
  struct plain w = {.t = 1};
  use_plain(&w);
}

size_t lower(out *p) _Post(return == 3);
size_t lower(out *p) {
  p->cap = p->n;
  return 3;
}

void reentered(void) {
  out *g = 0;
again:;
  // COMPARE: :[[@LINE+2]]:{{[0-9]+}}: error: a 'goto' back past this declaration sets 'o' again
  // COMPARE: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '(g ? lower(g) : 0) <= 3' for this initializer of 'out', as its invariant requires
  out o = {.cap = 3, .n = g ? lower(g) : 0};
  if (!g) {
    g = &o;
    goto again;
  }
  use(&o);
}

void set10(out *p);

void reentered_alias_read(void) {
  out first = {.cap = 10, .n = 0};
  out *g = &first;
again:;
  if (g->cap != 10)
    return;
  // COMPARE: :[[@LINE+2]]:{{[0-9]+}}: error: a 'goto' back past this declaration sets 'o' again
  // COMPARE: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '(g->cap - 10) <= 1' for this initializer of 'out', as its invariant requires
  out o = {.cap = 1, .n = g->cap - 10};
  if (g == &first) {
    set10(&o);
    g = &o;
    goto again;
  }
  use(&o);
}

void reentered_vla_sizeof(void) {
  out *g = 0;
again:;
  // COMPARE: :[[@LINE+2]]:{{[0-9]+}}: error: a 'goto' back past this declaration sets 'o' again
  // COMPARE: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '(sizeof(char[g ? lower(g) : 3])) <= 3' for this initializer of 'out', as its invariant requires
  out o = {.cap = 3, .n = sizeof(char[g ? lower(g) : 3])};
  if (!g) {
    g = &o;
    goto again;
  }
  use(&o);
}

void reentered_vm_cast(void) {
  out *g = 0;
again:;
  // COMPARE: :[[@LINE+4]]:{{[0-9]+}}: error: a run-time array length in a cast or compound literal's type
  // COMPARE: :[[@LINE+3]]:{{[0-9]+}}: error: a write or a jump in an expression that a run-time array len
  // COMPARE: :[[@LINE+2]]:{{[0-9]+}}: error: a 'goto' back past this declaration sets 'o' again
  // COMPARE: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '(3 + 0 *
  out o = {.cap = 3, .n = 3 + 0 * (size_t)(char (*)[g ? lower(g) : 3])0};
  if (!g) {
    g = &o;
    goto again;
  }
  use(&o);
}
