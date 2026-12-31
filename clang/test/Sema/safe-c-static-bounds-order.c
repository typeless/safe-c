// The prover reads an expression in the order the generated code runs it: the
// left side of a struct assignment first, the right side of a scalar one, a
// call's arguments from left to right on every target, the new value of a
// compare-and-exchange before its failure order, and the operands of a wide
// pointer as written when control may leave one of them.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -fsafe-c-bounds=proven -include safec.h -triple aarch64-linux-gnu -isystem %S/Inputs -verify %s
// RUN: %clang_cc1 -emit-llvm -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -fsafe-c-bounds=proven -include safec.h -triple aarch64-pc-windows-msvc -isystem %S/Inputs -DORDER -o - %s \
// RUN:   | FileCheck %s

struct Tok { int kind, len; };
struct C { int n; struct Tok t[10]; };
void setptr(int *p, int v) _Writes(p);
int two(int x, int y) _Writes();

// CHECK-LABEL: define {{.*}}@argument_order(
// CHECK: load i32, ptr %a
// CHECK: call void @setptr(
// CHECK: call i32 @two(
int argument_order(void) {
  int a = 5;
  return two(a, (setptr(&a, 50), 0));
}

// CHECK-LABEL: define {{.*}}@wide_pointer_index(
// CHECK: icmp sge i32
// CHECK: load i8, ptr
int wide_pointer_index(int i) {
  int x[300] = {0};
  unsigned char b[10] = {0};
  int *p = x;
  int *q = ({
    if (i < 0 || i >= 10)
      return -1;
    p;
  }) + b[i];
  return *q;
}
// CHECK-LABEL: define {{.*}}@wide_pointer_assign(
// CHECK: icmp sge i32
// CHECK: load i8, ptr
int wide_pointer_assign(int i) {
  int x = 0, y = 0;
  unsigned char b[10] = {0};
  int *p = &x, *q = &y;
  *(b[i] ? &p : &q) = ({
    if (i < 0 || i >= 10)
      return -1;
    p;
  });
  return 0;
}
// CHECK-LABEL: define {{.*}}@wide_pointer_step(
// CHECK: icmp sge i32
// CHECK: load i8, ptr
int wide_pointer_step(int i) {
  int x = 0, y = 0;
  unsigned char b[10] = {0};
  int *p = &x, *q = &y;
  *(b[i] ? &p : &q) += ({
    if (i < 0 || i >= 10)
      return -1;
    0;
  });
  return 0;
}

#ifndef ORDER
struct Tok make(int *p) _Post(0 <= *p && *p < 10) _Writes(p);
struct Tok fresh(int k) _Writes();
int next(int *p) _Post(0 <= return && return < 10)
    _Post(0 <= *p && *p < 10) _Writes(p);

int index_set_by_call(int v) {
  struct Tok a[10] = {0};
  int i = v;
  a[i] = make(&i); // expected-error {{cannot prove '0 <= i && i < 10' for 'a[i]'}} expected-note {{}}
  return a[0].kind;
}
int field_set_by_call(struct C *c) {
  c->t[c->n] = make(&c->n); // expected-error {{cannot prove '0 <= c->n && c->n < 10'}} expected-note {{}}
  return 0;
}
int right_index_set_by_left(int v) {
  struct Tok a[10] = {0}, b[10] = {0};
  int i = v;
  a[next(&i)] = b[i];
  return a[0].kind;
}
int both_sides_change(int v) {
  struct Tok a[10] = {0};
  int i = v;
  a[next(&i)] = make(&i);
  return a[i].kind;
}
struct Tok read_at(const int *p) _Pre(0 <= *p && *p < 10) _Writes(); // expected-note {{}}
int left_store_reaches_callee(int v) {
  struct Tok a[10] = {0};
  int i = 5;
  a[(i = v, 0)] = read_at(&i); // expected-error {{cannot prove}} expected-note {{}}
  return a[0].kind;
}
int right_side_returns(int i, struct Tok t) {
  unsigned char b[10] = {0};
  struct Tok a[256] = {0};
  a[b[i]] = ({ // expected-error {{cannot prove '0 <= i && i < 10' for 'b[i]'}} expected-note {{}}
    if (i < 0 || i >= 10)
      return -1;
    t;
  });
  return a[0].kind;
}
int right_side_chooses(int i, struct Tok s, struct Tok t) {
  unsigned char b[10] = {0};
  struct Tok a[256] = {0};
  if (i < 0 || i >= 10)
    return -1;
  a[b[i]] = i > 4 ? s : t;
  return a[b[i]].kind;
}
int failure_order_changes_index(int v) {
  int a[10] = {0};
  _Atomic int x = 0;
  int e = 0, i = v;
  return __c11_atomic_compare_exchange_strong(&x, &e, a[i], 5, (next(&i), 5)); // expected-error {{cannot prove '0 <= i && i < 10' for 'a[i]'}} expected-note {{}}
}

int call_writes_nothing(int v) {
  struct Tok a[10] = {0};
  int i = 3, n = 0;
  a[i] = fresh(v);
  a[n++] = fresh(v);
  return a[n].kind;
}
int index_is_apart(int v) {
  struct Tok a[10] = {0};
  int n = 0;
  a[n++] = make(&v);
  return a[n].kind;
}
int in_statements(int v) {
  struct Tok a[10] = {0};
  int i = v;
  struct Tok t = make(&i);
  a[i] = t;
  return a[0].kind;
}
#endif
