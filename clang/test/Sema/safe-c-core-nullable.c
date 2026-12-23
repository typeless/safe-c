// A pointer that may be null (safe-c-notes/core-language.md): a
// '_Nullable' '__single' and a null-checking promotion are null or in bounds,
// and a check on one is proven where a null test of the same value shows it
// non-null; not on the null arm, with no test, after a join with an untested
// arm, after the value is replaced, or after its address escapes.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs %s 2>&1 | \
// RUN:   FileCheck %s --check-prefix=COMPARE --implicit-check-not=error:

#include "Inputs/safe-c-static-bounds-libc-types.h"
struct point { int x, y; };
struct point *_Nullable find_point(void);
struct point *_Nullable other_point(void);
void use(int);
void reach(struct point *__bidi_indexable _Nullable *_Nonnull pp);

// CHECK-LABEL: core entry
// CHECK: assume when nonnull(%0): bounds(%0, 8) single
int entry(struct point *_Nullable p) {
  if (p)
    return p->y;
  return 0;
}

int boundary_last(struct point *_Nullable p) {
  if (!p)
    return 0;
  struct point *b = p;
  return b[0].y;
}

int boundary_past(struct point *_Nullable p) {
  if (!p)
    return 0;
  struct point *b = p;
  // COMPARE-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove 'b[1]' is in bounds
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: indexing into a __bidi_indexable local variable 'b' initiali
  return b[1].x;
}

int null_arm(struct point *_Nullable p) {
  struct point *b = p;
  if (p)
    return 0;
  // COMPARE-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove 'b[0]' is in bounds
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: dereference of nullable pointer 'struct point *__bidi_indexa
  return b[0].y;
}

int untested(struct point *_Nullable p) {
  struct point *b = p;
  // COMPARE-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove 'b[0]' is in bounds
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: dereference of nullable pointer 'struct point *__bidi_indexa
  return b[0].y;
}

int join_one_arm(struct point *_Nullable p, int c) {
  struct point *b = p;
  if (c) {
    if (!p)
      return 0;
  }
  // COMPARE-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove 'b[0]' is in bounds
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: dereference of nullable pointer 'struct point *__bidi_indexa
  return b[0].y;
}

int shape_eq(void) {
  struct point *_Nullable p = find_point();
  if (p == 0)
    return 0;
  return p->y;
}

int shape_eq_left(void) {
  struct point *_Nullable p = find_point();
  if (0 == p)
    return 0;
  return p->y;
}

int shape_ne(void) {
  struct point *_Nullable p = find_point();
  if (p != 0)
    return p->y;
  return 0;
}

// CHECK-LABEL: core shape_not
// CHECK: [[P:%[0-9]+]] = call find_point()
// CHECK-NEXT: assume when nonnull([[P]]): bounds([[P]], 8) single
// CHECK-NOT: cond_br ne int
// CHECK: cond_br eq struct point *{{.*}}, 0, bb
// CHECK-LABEL: core shape_bare
int shape_not(void) {
  struct point *_Nullable p = find_point();
  if (!p)
    return 0;
  return p->y;
}

int shape_bare(void) {
  struct point *_Nullable p = find_point();
  if (p)
    return p->y;
  return 0;
}

int reassigned(void) {
  struct point *_Nullable n = find_point();
  if (!n)
    return 0;
  n = other_point();
  // COMPARE-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove 'n->y' is in bounds
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: dereference of nullable pointer 'struct point *__bidi_indexa
  return n->y;
}

int escaped(void) {
  struct point *_Nullable n = find_point();
  if (!n)
    return 0;
  reach(&n);
  // COMPARE-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove 'n->y' is in bounds
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: dereference of nullable pointer 'struct point *__bidi_indexa
  return n->y;
}

struct cell { int v[4]; };

// CHECK-LABEL: core allocated
// CHECK-NOT: unknown<BoundsSafetyPointerPromotionExpr>
// CHECK: assume when nonnull(%{{[0-9]+}}): bounds(%{{[0-9]+}}, %{{[0-9]+}}) count
// CHECK-NOT: unknown<BoundsSafetyPointerPromotionExpr>
// CHECK: ret
int allocated(void) {
  struct cell *_Nullable c = calloc(1, sizeof *c);
  if (!c)
    return 0;
  int r = c->v[3];
  free(c);
  return r;
}

int sum_tested(struct point *_Nullable p) {
  struct point *b = p;
  // COMPARE-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: pointer arithmetic over a __bidi_indexable local variable 'b
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: pointer arithmetic on nullable pointer 'struct point *__bidi
  struct point *q = b + 1;
  if (!q)
    return 0;
  // COMPARE-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove 'b[0]' is in bounds
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: dereference of nullable pointer 'struct point *__bidi_indexa
  return b[0].y;
}

int add_back_tested(struct point *_Nullable p) {
  struct point *b = p;
  // COMPARE-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: pointer arithmetic over a __bidi_indexable local variable 'b
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: pointer arithmetic on nullable pointer 'struct point *__bidi
  struct point *q = b + 1;
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: pointer arithmetic on nullable pointer 'struct point *__bidi
  struct point *r = q + -1;
  if (!r)
    return 0;
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: dereference of nullable pointer 'struct point *__bidi_indexa
  return b[0].y;
}

int tested_last_pass(int n) {
  int s = 0;
  int i = 0;
  do {
    struct point *_Nullable q = find_point();
    // COMPARE-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove 'q->y' is in bounds
    // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: dereference of nullable pointer 'struct point *__bidi_indexa
    s += q->y;
    if (!q)
      return s;
  } while (++i < n);
  return s;
}

int table[100];

// CHECK-LABEL: core count_or_null_unranged
// CHECK-NOT: , 0 count
// CHECK: assume when nonnull(
int count_or_null_unranged(int *_Nullable __counted_by_or_null(n) p, int n) {
  int *__bidi_indexable q = p;
  (void)q;
  if (n < 100)
    // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'n >= 0'
    return table[n];
  return 0;
}

struct tnode { int v; struct tnode *_Owned _Nullable next; };
struct tlist { struct tnode *_Owned _Nullable head; };
void release(struct tnode *_Owned _Nullable n);

// CHECK-LABEL: core taken_field
// CHECK: [[TAKEN:%[0-9]+]] = load struct tnode *__single _Nullable
// CHECK: assume when nonnull([[TAKEN]]): bounds([[TAKEN]], 16) single
int taken_field(struct tlist *l) {
  struct tnode *_Owned _Nullable n = _Take(l->head);
  if (!n)
    return 0;
  int v = n->v;
  release(n);
  return v;
}

// CHECK-LABEL: core taken_local
// CHECK-NOT: call __builtin_safec_take
// CHECK: ret %
int taken_local(struct tlist *l) {
  struct tnode *_Owned _Nullable n = _Take(l->head);
  if (!n)
    return 0;
  int v = n->v;
  release(_Take(n));
  return v;
}

int tested_first_pass_only(int n) {
  struct point *_Nullable q = find_point();
  int s = 0, i = 0;
  do {
    // COMPARE-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove 'q->y' is in bounds
    // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: dereference of nullable pointer 'struct point *__bidi_indexa
    s += q->y;
    if (!q)
      return s;
  } while (++i < n);
  return s;
}

int replaced_in_loop(int n) {
  struct point *_Nullable q = find_point();
  if (!q)
    return 0;
  int s = 0, i = 0;
  do {
    // COMPARE-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove 'q->y' is in bounds
    // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: dereference of nullable pointer 'struct point *__bidi_indexa
    s += q->y;
    q = other_point();
  } while (++i < n);
  return s;
}

// CHECK-LABEL: core element_load
// CHECK: [[ELEMENT:%[0-9]+]] = load struct point *__single _Nullable %
// CHECK-NEXT: assume when nonnull([[ELEMENT]]): bounds([[ELEMENT]], 8) single
int element_load(struct point *_Nullable a[2]) {
  struct point *_Nullable b = a[1];
  if (b)
    return b->y;
  return 0;
}

// CHECK-LABEL: core pointee_load
// CHECK: [[POINTEE:%[0-9]+]] = load struct point *__single _Nonnull %
// CHECK-NEXT: assume bounds([[POINTEE]], 8) single
int pointee_load(struct point *_Nonnull *_Nonnull pp) {
  struct point *b = *pp;
  return b->y;
}

char *_Nullable __sized_by_or_null(n) huge(unsigned long n);

// CHECK-LABEL: core larger_than_any_object
// CHECK-NOT: when nonnull(
// CHECK: ret %
int larger_than_any_object(void) {
  char *_Nullable p = huge(((unsigned long)1 << 63) + 4);
  if (!p)
    return 0;
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[12]' is in bounds
  return p[12];
}

// CHECK-LABEL: core entry_larger_than_any_object
// CHECK-NOT: assume bounds(%0,
// CHECK: ret %
int entry_larger_than_any_object(char *__sized_by(((unsigned long)1 << 63) + 4) p) {
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[12]' is in bounds
  return p[12];
}

__attribute__((alloc_size(1, 2))) void *_Nullable two_part(unsigned long n, unsigned long size);

// CHECK-LABEL: core product_larger_than_any_object
// CHECK-NOT: when nonnull(
// CHECK: ret %
int product_larger_than_any_object(void) {
  int *_Nullable p = two_part((unsigned long)1 << 60, 4);
  if (!p)
    return 0;
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[1000]' is in bounds
  return p[1000];
}

// CHECK-LABEL: core wide_count_larger_than_any_object
// CHECK-NOT: assume bounds(%0,
// CHECK: ret %
int wide_count_larger_than_any_object(
    int *__counted_by(((unsigned __int128)1 << 126) +
                      ((unsigned __int128)1 << 40)) p) {
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[1000]' is in bounds
  return p[1000];
}

int valid(const char *__counted_by(n) s, unsigned long n);
int pass_tested(const char *_Nullable __counted_by_or_null(n) s,
                unsigned long n) {
  if (s == 0)
    return 0;
  return valid(s, n);
}

void zero_tested(char *_Nullable __counted_by_or_null(n) p, unsigned long n) {
  if (p) {
    for (unsigned long i = 0; i < n; i++)
      p[i] = 0;
  }
}
