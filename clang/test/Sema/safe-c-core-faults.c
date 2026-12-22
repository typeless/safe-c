// The ten lowering faults of safe-c-notes/core-language.md (Faults): each was
// a syntax form a walk or an arm of the old prover missed. The lowering emits
// what each needed: the union's stores in its one slot, the havoc of a volatile
// read, and the stores, decays and asm the eight expressions under a variable
// length array's type evaluate. The functions are those of
// safe-c-static-bounds-reject.c.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s

// CHECK-LABEL: core volatile_pointee
// CHECK: = havoc int
// CHECK: = havoc int
// CHECK: [[N:%[0-9]+]] = havoc int
// CHECK-NOT: load int
// CHECK: check bounds({{.*}}) subscript 'a[r->n]'
struct vol_box { int n; };
int volatile_pointee(volatile struct vol_box *r) {
  int a[4] = {0, 0, 0, 0};
  if (r->n < 0 || r->n >= 4)
    return 0;
  return a[r->n]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

// CHECK-LABEL: core deref_after_union_redeclaration
// CHECK: slot [[T:[0-9]+]] t : union redeclared_union 8 bytes
// CHECK: [[TA:%[0-9]+]] = slot [[T]]
// CHECK-NEXT: store int [[TA]], 9
// CHECK-NEXT: [[T1:%[0-9]+]] = add int * [[TA]], 4
// CHECK-NEXT: store int [[T1]], 9
// CHECK: [[TB:%[0-9]+]] = slot [[T]]
// CHECK-NEXT: [[TN:%[0-9]+]] = narrow [[TB]], 8
// CHECK: store int *__bidi_indexable {{%[0-9]+}}, [[TN]]
union redeclared_union { int arr[2]; int x; };
int deref_after_union_redeclaration(int k) {
  int a[4] = {0, 0, 0, 0};
  union redeclared_union s0 = {{0, 0}};
  int *r = s0.arr;
  if (*r < 0 || *r >= 4)
    return 0;
again:;
  union redeclared_union t = {{9, 9}};
  if (k)
    return a[*r]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  k = 1;
  r = t.arr;
  *r = 2;
  if (*r < 0 || *r >= 4)
    return 0;
  goto again;
}

// CHECK-LABEL: core deref_after_decay_in_vla_sizeof
// CHECK: slot [[R:[0-9]+]] r : int *__bidi_indexable
// CHECK: slot [[T:[0-9]+]] t : int[2]
// CHECK: store int {{%[0-9]+}}, 1
// CHECK-NEXT: [[TA:%[0-9]+]] = slot [[T]]
// CHECK-NEXT: [[TN:%[0-9]+]] = narrow [[TA]], 8
// CHECK-NEXT: [[RA:%[0-9]+]] = slot [[R]]
// CHECK-NEXT: store int *__bidi_indexable [[RA]], [[TN]]
int deref_after_decay_in_vla_sizeof(int k, int n) {
  int a[4] = {0, 0, 0, 0};
  int s0[2] = {0, 0};
  int *r = s0;
  if (n < 1 || n > 4)
    return 0;
  if (*r < 0 || *r >= 4)
    return 0;
again:;
  int t[2] = {9, 9};
  if (k)
    return a[*r]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  k = 1;
  unsigned long sz = sizeof(int[(r = t, n)]);
  (void)sz;
  *r = 2;
  if (*r < 0 || *r >= 4)
    return 0;
  goto again;
}

// CHECK-LABEL: core deref_after_decay_in_vla_operand
// CHECK: slot [[R:[0-9]+]] r : int *__bidi_indexable
// CHECK: slot [[T:[0-9]+]] t : int[2]
// CHECK: assume ge int {{%[0-9]+}}, 1 array-size
// CHECK: [[RA:%[0-9]+]] = slot [[R]]
// CHECK-NEXT: [[TA:%[0-9]+]] = slot [[T]]
// CHECK-NEXT: [[TN:%[0-9]+]] = narrow [[TA]], 8
// CHECK-NEXT: store int *__bidi_indexable [[RA]], [[TN]]
// CHECK: check bounds({{%[0-9]+}}, 1) deref '*(r = t, vl)'
int deref_after_decay_in_vla_operand(int k, int n) {
  int a[4] = {0, 0, 0, 0};
  int s0[2] = {0, 0};
  int *r = s0;
  if (n < 1 || n > 4)
    return 0;
  if (*r < 0 || *r >= 4)
    return 0;
again:;
  int t[2] = {9, 9};
  if (k)
    return a[*r]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  k = 1;
  int vl[n][n];
  unsigned long sz = sizeof(*(r = t, vl)); // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
  (void)sz;
  *r = 2;
  if (*r < 0 || *r >= 4)
    return 0;
  goto again;
}

// CHECK-LABEL: core deref_after_address_in_vla_operand
// CHECK: slot [[R:[0-9]+]] r : int *__bidi_indexable
// CHECK: slot [[T:[0-9]+]] t : int[2]
// CHECK: assume ge int {{%[0-9]+}}, 1 array-size
// CHECK: [[RA:%[0-9]+]] = slot [[R]]
// CHECK-NEXT: [[TA:%[0-9]+]] = slot [[T]]
// CHECK-NEXT: [[TN:%[0-9]+]] = narrow [[TA]], 8
// CHECK-NEXT: [[O:%[0-9]+]] = mul __ptrdiff_t 0, 4
// CHECK-NEXT: [[E:%[0-9]+]] = add int *__bidi_indexable [[TN]], [[O]]
// CHECK-NEXT: store int *__bidi_indexable [[RA]], [[E]]
int deref_after_address_in_vla_operand(int k, int n) {
  int a[4] = {0, 0, 0, 0};
  int s0[2] = {0, 0};
  int *r = s0;
  if (n < 1 || n > 4)
    return 0;
  if (*r < 0 || *r >= 4)
    return 0;
again:;
  int t[2] = {9, 9};
  if (k)
    return a[*r]; // expected-error {{Safe C cannot prove}} expected-note {{}}
  k = 1;
  int vl[n][n];
  unsigned long sz = sizeof(vl[(r = &t[0], 0)]); // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
  (void)sz;
  *r = 2;
  if (*r < 0 || *r >= 4)
    return 0;
  goto again;
}

// CHECK-LABEL: core deref_after_store_in_vla_operand
// CHECK: assume ge int {{%[0-9]+}}, 1 array-size
// CHECK: [[P:%[0-9]+]] = load int *__single
// CHECK-NEXT: store int [[P]], 9
// CHECK: check bounds({{%[0-9]+}}, {{%[0-9]+}}) subscript 'vl[(*p = 9, 0)]'
int deref_after_store_in_vla_operand(int n, int *p) {
  int a[4] = {0, 0, 0, 0};
  if (n < 1 || n > 4)
    return 0;
  if (*p < 0 || *p >= 4)
    return 0;
  int vl[n][n];
  unsigned long sz = sizeof(vl[(*p = 9, 0)]); // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
  (void)sz;
  return a[*p]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

// CHECK-LABEL: core deref_after_store_in_vla_typeof
// CHECK: assume ge int {{%[0-9]+}}, 1 array-size
// CHECK: [[P:%[0-9]+]] = load int *__single
// CHECK-NEXT: store int [[P]], 9
// CHECK: check bounds({{%[0-9]+}}, {{%[0-9]+}}) subscript 'vl[(*p = 9, 0)]'
int deref_after_store_in_vla_typeof(int n, int *p) {
  int a[4] = {0, 0, 0, 0};
  if (n < 1 || n > 4)
    return 0;
  if (*p < 0 || *p >= 4)
    return 0;
  int vl[n][n];
  typeof(vl[(*p = 9, 0)]) row; // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
  (void)row;
  return a[*p]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

// CHECK-LABEL: core deref_after_store_in_nested_vla_sizeof
// CHECK: assume ge int {{%[0-9]+}}, 1 array-size
// CHECK: [[P:%[0-9]+]] = load int *__single
// CHECK-NEXT: store int [[P]], 9
// CHECK: check bounds({{%[0-9]+}}, {{%[0-9]+}}) subscript 'vl[0 * sizeof(int[(*p = 9, n)])]'
int deref_after_store_in_nested_vla_sizeof(int n, int *p) {
  int a[4] = {0, 0, 0, 0};
  if (n < 1 || n > 4)
    return 0;
  if (*p < 0 || *p >= 4)
    return 0;
  int vl[n][n];
  unsigned long sz = sizeof(vl[0 * sizeof(int[(*p = 9, n)])]); // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
  (void)sz;
  return a[*p]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

// CHECK-LABEL: core deref_after_store_in_nested_vla_operand
// CHECK: assume ge int {{%[0-9]+}}, 1 array-size
// CHECK: [[P:%[0-9]+]] = load int *__single
// CHECK-NEXT: store int [[P]], 9
// CHECK: check bounds({{%[0-9]+}}, {{%[0-9]+}}) subscript 'vl[(*p = 9, 0)]'
int deref_after_store_in_nested_vla_operand(int n, int *p) {
  int a[4] = {0, 0, 0, 0};
  if (n < 1 || n > 4)
    return 0;
  if (*p < 0 || *p >= 4)
    return 0;
  int vl[n][n];
  unsigned long sz = sizeof(vl[0 * sizeof(vl[(*p = 9, 0)])]); // expected-error 2 {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error 2 {{does not know the bounds of}} expected-note 2 {{knows the bounds of arrays}}
  (void)sz;
  return a[*p]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

// CHECK-LABEL: core deref_after_asm_in_vla_operand
// CHECK: assume ge int {{%[0-9]+}}, 1 array-size
// CHECK: [[PA:%[0-9]+]] = slot 1
// CHECK-NEXT: [[P:%[0-9]+]] = load int *__single [[PA]]
// CHECK-NEXT: = call unknown<GCCAsmStmt>([[P]])
int deref_after_asm_in_vla_operand(int n, int *p) {
  int a[4] = {0, 0, 0, 0};
  if (n < 1 || n > 4)
    return 0;
  if (*p < 0 || *p >= 4)
    return 0;
  int vl[n][n];
  unsigned long sz = sizeof(*({ __unsafe { __asm__("" : "=m"(*p)); } vl; })); // expected-error {{a write or a jump in an expression that a run-time array length's type evaluates is not checked}} expected-error {{does not know the bounds of}} expected-note {{knows the bounds of arrays}}
  (void)sz;
  return a[*p]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
