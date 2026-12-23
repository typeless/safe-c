// A bounds check clang builds where a pointer meets a __sized_by or
// __counted_by destination (safe-c-notes/core-language.md): its condition
// reads the pointer's bounds, and the core checks each conjunct as the
// window it states, so the prover's window test proves it.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h %s 2>&1 | FileCheck %s \
// RUN:   --check-prefix=COMPARE --implicit-check-not=error:
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s

typedef __SIZE_TYPE__ size_t;
void copy_bytes(void *__sized_by(n) dst, const void *__sized_by(n) src, size_t n);
void fill(int *__counted_by(n) b, int n);
void fill_or_null(int *_Nullable __counted_by_or_null(n) b, int n);

struct pair { long a, b; };

// CHECK-LABEL: core copy_struct
// CHECK-NOT: GetBoundExpr
// CHECK: check when nonnull([[T:%[0-9]+]]): bounds([[T]], 0) bounds-check 'copy_bytes(s, t, sizeof *s)'
// CHECK-NEXT: check when nonnull([[T]]): bounds([[T]], 0) bounds-check 'copy_bytes(s, t, sizeof *s)'
// CHECK-NEXT: [[N:%[0-9]+]] = mul __size_t 16, 1
// CHECK-NEXT: check room([[T]], [[N]]) bounds-check 'copy_bytes(s, t, sizeof *s)'
void copy_struct(struct pair *s, struct pair *t) {
  copy_bytes(s, t, sizeof *s);
}

// CHECK-LABEL: core fill_prefix
// CHECK-NOT: GetBoundExpr
// CHECK: check room({{%[0-9]+}}, {{%[0-9]+}}) bounds-check 'fill(a + 1, 3)'
// CHECK-NEXT: check le int 0, 3 bounds-check 'fill(a + 1, 3)'
void fill_prefix(void) {
  int a[4] = {0};
  fill(a + 1, 3);
}

void fill_past_end(void) {
  int a[4] = {0};
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove the buffer passed to 'fill' holds as much as the size or count passed with it
  fill(a + 1, 4);
}

void fill_counted(int *__counted_by(n) p, int n) {
  if (n >= 2)
    fill(p, 2);
}

// CHECK-LABEL: core fill_nullable
// CHECK: check when nonnull([[P:%[0-9]+]]): bounds([[P]], 0) bounds-check 'fill_or_null(p, n)'
// CHECK: cond_br eq int *__bidi_indexable [[P]], 0, [[JOIN:bb[0-9]+]], [[NONNULL:bb[0-9]+]]
// CHECK: [[NONNULL]]:
// CHECK: check room([[P]], {{%[0-9]+}}) bounds-check 'fill_or_null(p, n)'
// CHECK: check le int 0, {{%[0-9]+}} bounds-check 'fill_or_null(p, n)'
// CHECK-NEXT: br [[JOIN]]
void fill_nullable(int *_Nullable __counted_by_or_null(n) p, int n) {
  fill_or_null(p, n);
}

void fill_bytes_or_null(char *_Nullable __counted_by_or_null(n) b, unsigned long n);

// CHECK-LABEL: core pass_bytes_or_null
// CHECK: assume when nonnull(%0): bounds(%0, {{%[0-9]+}}) count
void pass_bytes_or_null(char *_Nullable __counted_by_or_null(n) p, unsigned long n) {
  fill_bytes_or_null(p, n);
}

void fill_ints_or_null(int *_Nullable __counted_by_or_null(n) b, unsigned long n);

void pass_ints_or_null(int *_Nullable __counted_by_or_null(n) p, unsigned long n) {
  fill_ints_or_null(p, n);
}

void fill_wide(int *__counted_by(n) b, __int128 n);

void fill_wide_count(void) {
  int a[4] = {0};
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove the buffer passed to 'fill_wide' holds as much as the size or count passed with it
  fill_wide(a, ((__int128)1 << 64) + 4);
}

int *_Nullable one_or_null(void);

// CHECK-LABEL: core pass_maybe_null
// CHECK: assume when nonnull([[R:%[0-9]+]]): bounds([[R]], 4) single
// CHECK: check when nonnull([[R]]): bounds([[R]], 0) bounds-check 'fill_or_null(one_or_null(), 1)'
void pass_maybe_null(void) {
  fill_or_null(one_or_null(), 1);
}

// CHECK-LABEL: core pass_null
// CHECK: check when nonnull({{%[0-9]+}}): bounds({{%[0-9]+}}, 0) bounds-check 'fill_or_null(q, k)'
void pass_null(int k) {
  int *_Nullable q = 0;
  fill_or_null(q, k);
}

struct tail { char pad[64]; int x; };

int *field_of_nullable(struct tail *_Nullable t) {
  // COMPARE-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove '&t->x' points to a whole element, as a pointer without bounds must: it does not know the bounds of '&t->x' here
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: dereference of nullable pointer 'struct tail *__single _Null
  return &t->x;
}

void copy_param(void *__sized_by(n) dst, const void *__sized_by(n) src, size_t n) {
  copy_bytes(dst, src, n);
}

int count_table[100];

int count_after_copy(char *_Nullable __counted_by_or_null(n) p, long n) {
  char *__bidi_indexable q = p;
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= n && n < 100'
  if (n < 100) return count_table[n];
  return 0;
}
