// The core language's checks and assumes (safe-c-notes/core-language.md): each
// obligation the bounds prover proves is a check with its kind and the
// expression CodeGen keys the check on; each fact taken on trust is an assume
// with its source.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s
// expected-no-diagnostics

int isalpha(int);

// CHECK-LABEL: core subscript
// CHECK: [[E:%[0-9]+]] = add int *__bidi_indexable
// CHECK-NEXT: check bounds([[E]], 4) subscript 'a[i]'
// CHECK-NEXT: load int [[E]]
int subscript(int i) {
  int a[4] = {1, 2, 3, 4};
  if (i < 0 || i >= 4)
    return 0;
  return a[i];
}

// CHECK-LABEL: core address_of_element
// CHECK-NOT: check
// CHECK: ret
int *__bidi_indexable address_of_element(int *__counted_by(4) a) {
  return &a[1];
}

// CHECK-LABEL: core deref
// CHECK: bb1:
// CHECK: [[S:%[0-9]+]] = load int *__single __counted_by(n)
// CHECK: [[N:%[0-9]+]] = load int
// CHECK-NEXT: assume ge int [[N]], {{-?[0-9]+}} type-range
// CHECK-NEXT: assume le int [[N]], {{[0-9]+}} type-range
// CHECK-NEXT: [[C:%[0-9]+]] = add __ptrdiff_t [[N]], 0
// CHECK-NEXT: [[O:%[0-9]+]] = mul __ptrdiff_t [[C]], 4
// CHECK-NEXT: = add int * [[S]], [[O]]
// CHECK-NEXT: assume le int 0, [[N]] count
// CHECK-NEXT: [[CS:%[0-9]+]] = add __size_t [[N]], 0
// CHECK-NEXT: [[B:%[0-9]+]] = mul __size_t [[CS]], 4
// CHECK-NEXT: assume bounds([[S]], [[B]]) count
// CHECK: check bounds([[P:%[0-9]+]], 4) deref '*p'
// CHECK-NEXT: load int [[P]]
int deref(int *__counted_by(n) s, int n) {
  int *__bidi_indexable p = s;
  if (n < 1)
    return 0;
  return *p;
}

struct pt { int x; int y; };

// CHECK-LABEL: core member
// CHECK: check bounds([[P:%[0-9]+]], 8) member 'p->y'
// CHECK-NEXT: add int * [[P]], 4
int member(struct pt *__counted_by(n) s, int n) {
  struct pt *__bidi_indexable p = s;
  if (n < 1)
    return 0;
  return p->y;
}

// CHECK-LABEL: core ctype
// CHECK: check ge int [[C:%[0-9]+]], -1 ctype 'isalpha(c)'
// CHECK-NEXT: check le int [[C]], 255 ctype 'isalpha(c)'
// CHECK-NEXT: call isalpha([[C]])
int ctype(unsigned char u) {
  int c = u;
  return isalpha(c);
}

// CHECK-LABEL: core step
// CHECK: = load char
// CHECK-NEXT: assume ge char {{%[0-9]+}}, {{-?[0-9]+}} type-range
// CHECK-NEXT: assume le char {{%[0-9]+}}, {{[0-9]+}} type-range
// CHECK-NEXT: cond_br
// CHECK: [[V:%[0-9]+]] = load char
// CHECK-NEXT: assume ge char [[V]], {{-?[0-9]+}} type-range
// CHECK-NEXT: assume le char [[V]], {{[0-9]+}} type-range
// CHECK-NEXT: check ne char [[V]], 0 term-step 'p++'
int step(const char *__null_terminated s) {
  int n = 0;
  for (const char *__null_terminated p = s; *p; p++)
    n++;
  return n;
}

struct ring {
  int pos;
  int len;
} _Invariant(pos < 64 && len <= 64);

// CHECK-LABEL: core inv_write
// CHECK: assume lt __int128 {{%[0-9]+}}, 64 struct-invariant
// CHECK-NEXT: assume le __int128 {{%[0-9]+}}, 64 struct-invariant
// CHECK-NEXT: store int [[F:%[0-9]+]], 3
// CHECK-NEXT: [[A:%[0-9]+]] = load int [[R:%[0-9]+]]
// CHECK: check lt __int128 [[A]], 64 inv-write 'r->pos = 3'
void inv_write(struct ring *r) { r->pos = 3; }

// CHECK-LABEL: core inv_read
// CHECK: [[R:%[0-9]+]] = load struct ring *__single
// CHECK-NEXT: [[P:%[0-9]+]] = load int [[R]]
// CHECK: [[L:%[0-9]+]] = add int * [[R]], 4
// CHECK-NEXT: = load int [[L]]
// CHECK: assume lt __int128 [[P]], 64 struct-invariant
// CHECK-NEXT: assume le __int128 {{%[0-9]+}}, 64 struct-invariant
// CHECK-NEXT: [[V:%[0-9]+]] = load int [[R]]
// CHECK: ret [[V]]
int inv_read(struct ring *r) { return r->pos; }

struct ring shared_ring;

// CHECK-LABEL: core inv_global_read
// CHECK: assume le __int128 {{%[0-9]+}}, 64 struct-invariant
// CHECK: ret
int inv_global_read(void) { return shared_ring.pos; }

// CHECK-LABEL: core inv_global_write
// CHECK: assume le __int128 {{%[0-9]+}}, 64 struct-invariant
// CHECK-NEXT: store int {{%[0-9]+}}, 3
void inv_global_write(void) { shared_ring.pos = 3; }

// CHECK-LABEL: core inv_element_read
// CHECK: assume le __int128 {{%[0-9]+}}, 64 struct-invariant
// CHECK: ret
int inv_element_read(struct ring *__counted_by(2) rs) { return rs[1].len; }

// CHECK-LABEL: core inv_init
// CHECK: store int [[A:%[0-9]+]], 1
// CHECK-NEXT: [[L:%[0-9]+]] = add int * [[A]], 4
// CHECK-NEXT: store int [[L]], 2
// CHECK: check lt __int128 {{%[0-9]+}}, 64 inv-init '{1, 2}'
// CHECK: check le __int128 {{%[0-9]+}}, 64 inv-init '{1, 2}'
int inv_init(void) {
  struct ring r = {1, 2};
  return r.pos;
}

struct span {
  const char *__counted_by(len) s;
  unsigned long len;
  unsigned long off;
} _Invariant(off <= len);
int use_span(struct span *p);

// CHECK-LABEL: core inv_init_counted
// CHECK: check {{.*}} bounds-check '{q, n, 0}'
// CHECK-NOT: {{= load .* 0$}}
// CHECK: store const char *__single __counted_by(len) [[A:%[0-9]+]], {{%[0-9]+}}
// CHECK-NEXT: [[L:%[0-9]+]] = add unsigned long * [[A]], 8
// CHECK-NEXT: store unsigned long [[L]], {{%[0-9]+}}
// CHECK-NEXT: [[O:%[0-9]+]] = add unsigned long * [[A]], 16
// CHECK-NEXT: store unsigned long [[O]], 0
// CHECK: check le __int128 {{%[0-9]+}}, {{%[0-9]+}} inv-init '{q, n, 0}'
int inv_init_counted(const char *__counted_by(n) q, unsigned long n) {
  struct span r = {q, n, 0};
  return use_span(&r);
}

struct optional_span {
  char *_Nullable __counted_by_or_null(cap) p;
  unsigned cap;
  unsigned len;
} _Invariant(len <= cap);
int use_optional_span(struct optional_span *o);

// CHECK-LABEL: core inv_init_counted_or_null
// CHECK-NOT: {{= load .* 0$}}
// CHECK: store char *__single __counted_by_or_null(cap) _Nullable [[A:%[0-9]+]], 0
// CHECK-NEXT: [[C:%[0-9]+]] = add unsigned int * [[A]], 8
// CHECK-NEXT: store unsigned int [[C]], 0
// CHECK-NEXT: [[L:%[0-9]+]] = add unsigned int * [[A]], 12
// CHECK-NEXT: store unsigned int [[L]], 0
// CHECK: check le __int128 {{%[0-9]+}}, {{%[0-9]+}} inv-init '{0}'
int inv_init_counted_or_null(void) {
  struct optional_span o = {0};
  return use_optional_span(&o);
}

int next_step(void);

// CHECK-LABEL: core loop_inv
// CHECK: check le __int128 {{%[0-9]+}}, 15 loop-inv '_Invariant(k <= 15)'
// CHECK: assume le __int128 {{%[0-9]+}}, 15 loop-invariant
int loop_inv(int n) {
  int a[16] = {0};
  int k = 0;
  int sum = 0;
  while (n-- > 0) {
    _Invariant(k <= 15);
    if (k < 0)
      return 0;
    sum += a[k];
    k = next_step() & 15;
  }
  return sum;
}

// CHECK-LABEL: core forge
// CHECK: [[FORGED:%[0-9]+]] = call unknown<ForgePtrExpr>(
// CHECK-NEXT: assume bounds([[FORGED]], 16) unsafe
int forge(void) {
  int b[4] = {0};
  int *__bidi_indexable p;
  __unsafe { p = __unsafe_forge_bidi_indexable(int *, b, 16); }
  return p[0];
}

void fill(int *__counted_by(n) b, int n);

// CHECK-LABEL: core call_counted
// CHECK-NOT: unknown
// CHECK: check when nonnull([[A:%[0-9]+]]): bounds([[A]], 0) bounds-check 'fill(a, 4)'
// CHECK-NEXT: check when nonnull([[A]]): bounds([[A]], 0) bounds-check 'fill(a, 4)'
// CHECK-NEXT: [[N:%[0-9]+]] = mul __size_t 4, 4
// CHECK-NEXT: check room([[A]], [[N]]) bounds-check 'fill(a, 4)'
// CHECK-NEXT: check le int 0, 4 bounds-check 'fill(a, 4)'
// CHECK-NEXT: = call fill(
void call_counted(void) {
  int a[4] = {0, 0, 0, 0};
  fill(a, 4);
}

// CHECK-LABEL: core unsafe_subscript
// CHECK-NOT: unsafe
// CHECK: check bounds({{%[0-9]+}}, 4) subscript 'a[i]'
// CHECK-NOT: unsafe
// CHECK: ret
int unsafe_subscript(int i) {
  int a[4] = {0, 0, 0, 0};
  int r = 0;
  __unsafe { r = a[i]; }
  return r;
}
