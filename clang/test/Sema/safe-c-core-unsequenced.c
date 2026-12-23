// Unsequenced reads (safe-c-notes/core-language.md): a read that C leaves unsequenced with a
// store to the same place gives no fact, so the core reads it as a havoc of
// its type; the place is a local, a path of fields from one, or '*p' of a
// local p.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify \
// RUN:   -mllvm -safe-c-print-core %s 2>&1 | FileCheck %s
// expected-error@* 8 {{unsequenced}}

// CHECK-LABEL: core read_then_store
// CHECK: bb4:
// CHECK: [[I:%[0-9]+]] = havoc int
// CHECK: add __ptrdiff_t [[I]], 0
// CHECK: check bounds({{%[0-9]+}}, 4) subscript 'a[i]'
int read_then_store(int i) {
  int a[4] = {0, 0, 0, 0};
  if (i < 0 || i >= 4)
    return 0;
  return a[i] + (i = 9); // expected-error {{Safe C cannot prove}} expected-note {{}}
}

// CHECK-LABEL: core sequenced
// CHECK: bb4:
// CHECK-NOT: havoc
// CHECK: check bounds({{%[0-9]+}}, 4) subscript 'a[i]'
int sequenced(int i) {
  int a[4] = {0, 0, 0, 0};
  if (i < 0 || i >= 4)
    return 0;
  return ((void)a[i], i = 9);
}

struct box {
  int n;
};

// CHECK-LABEL: core path_read
// CHECK: bb4:
// CHECK: [[N:%[0-9]+]] = havoc int
// CHECK: add __ptrdiff_t [[N]], 0
// CHECK: check bounds({{%[0-9]+}}, 4) subscript 'a[b.n]'
int path_read(struct box b) {
  int a[4] = {0, 0, 0, 0};
  if (b.n < 0 || b.n >= 4)
    return 0;
  return a[b.n] + (b.n = 9); // expected-error {{Safe C cannot prove}} expected-note {{}}
}

// CHECK-LABEL: core postfix_value
// CHECK: bb4:
// CHECK: [[A:%[0-9]+]] = slot 0
// CHECK-NEXT: load int [[A]]
// CHECK: add int {{%[0-9]+}}, 1
// CHECK-NEXT: [[H:%[0-9]+]] = havoc int
// CHECK: store int [[A]], [[H]]
// CHECK: ret
int postfix_value(int i) {
  int a[4] = {0, 0, 0, 0};
  if (i < 0 || i >= 3)
    return 0;
  return i++ + (i = 1);
}

// CHECK-LABEL: core compound_old_value
// CHECK: bb4:
// CHECK: store int {{%[0-9]+}}, {{%[0-9]+}}
// CHECK: [[A:%[0-9]+]] = slot 0
// CHECK-NEXT: load int [[A]]
// CHECK: add int {{%[0-9]+}}, 1
// CHECK-NEXT: [[H:%[0-9]+]] = havoc int
// CHECK: store int [[A]], [[H]]
// CHECK: check bounds({{%[0-9]+}}, 4) subscript 'a[i]'
int compound_old_value(int i) {
  int a[4] = {0, 0, 0, 0};
  if (i < 0 || i >= 4)
    return 0;
  int x = (i = 1) + i++;
  return a[i] + x; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

// CHECK-LABEL: core compound_assign_old_value
// CHECK: bb4:
// CHECK: [[A:%[0-9]+]] = slot 0
// CHECK-NEXT: load int [[A]]
// CHECK: add int {{%[0-9]+}}, 1
// CHECK-NEXT: [[H:%[0-9]+]] = havoc int
// CHECK: store int [[A]], [[H]]
// CHECK: check bounds({{%[0-9]+}}, 4) subscript 'a[i]'
int compound_assign_old_value(int i) {
  int a[4] = {0, 0, 0, 0};
  if (i < 0 || i >= 3)
    return 0;
  int x = (i += 1) + (i = 0);
  return a[i] + x; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int gi;

// CHECK-LABEL: core global_read
// CHECK: [[G:%[0-9]+]] = global gi
// CHECK-NEXT: load int [[G]]
// CHECK: [[R:%[0-9]+]] = havoc int
// CHECK: store int {{%[0-9]+}}, 9
// CHECK-NEXT: add int [[R]], 9
int global_read(void) { return gi + (gi = 9); }

// CHECK-LABEL: core element_read
// CHECK: check bounds([[E:%[0-9]+]], 4) subscript 'a[0]'
// CHECK-NEXT: load int [[E]]
// CHECK: [[R:%[0-9]+]] = havoc int
// CHECK: store int {{%[0-9]+}}, 1
// CHECK-NEXT: add int [[R]], 1
int element_read(void) {
  int a[4] = {0, 0, 0, 0};
  return a[0] + (a[0] = 1);
}

// CHECK-LABEL: core alias_read
// CHECK: store int *__bidi_indexable
// CHECK: [[I:%[0-9]+]] = slot 0
// CHECK-NEXT: load int [[I]]
// CHECK: [[R:%[0-9]+]] = havoc int
// CHECK: store int {{%[0-9]+}}, 9
// CHECK-NEXT: add int [[R]], 9
int alias_read(int i) {
  int *p = &i;
  return i + (*p = 9);
}

// CHECK-LABEL: core sequenced_comma
// CHECK-NOT: havoc
// CHECK: store int {{%[0-9]+}}, 9
// CHECK-NEXT: [[G:%[0-9]+]] = global gi
// CHECK-NEXT: [[R:%[0-9]+]] = load int [[G]]
// CHECK-NOT: havoc
// CHECK: store int {{%[0-9]+}}, [[R]]
// CHECK-NOT: havoc
// CHECK: ret
int sequenced_comma(void) {
  int x = (gi = 9, gi);
  return x;
}

// CHECK-LABEL: core sequenced_and
// CHECK-NOT: havoc
// CHECK: [[R:%[0-9]+]] = load int
// CHECK-NOT: havoc
// CHECK: cond_br ne int [[R]], 0
// CHECK-NOT: havoc
// CHECK: ret
int sequenced_and(void) { return gi && (gi = 9); }

// CHECK-LABEL: core sequenced_conditional
// CHECK-NOT: havoc
// CHECK: [[R:%[0-9]+]] = load int
// CHECK-NOT: havoc
// CHECK: cond_br ne int [[R]], 0
// CHECK-NOT: havoc
// CHECK: ret
int sequenced_conditional(void) { return gi ? (gi = 9) : 0; }

// CHECK-LABEL: core sequenced_statement
// CHECK-NOT: havoc
// CHECK: [[R:%[0-9]+]] = load int
// CHECK-NOT: havoc
// CHECK: add int [[R]], 1
// CHECK-NOT: havoc
// CHECK: ret
int sequenced_statement(void) {
  gi = 9;
  return gi + 1;
}

// CHECK-LABEL: core decayed_element_read
// CHECK: store int *__bidi_indexable
// CHECK: check bounds([[E:%[0-9]+]], 4) subscript 'a[0]'
// CHECK-NEXT: load int [[E]]
// CHECK: [[R:%[0-9]+]] = havoc int
// CHECK: store int {{%[0-9]+}}, 1
// CHECK-NEXT: add int [[R]], 1
int decayed_element_read(void) {
  int a[2] = {0, 0};
  int *p = a;
  return a[0] + (*p = 1);
}

// CHECK-LABEL: core unaliased_local_read
// CHECK: store int *__bidi_indexable
// CHECK-NOT: havoc
// CHECK: [[R:%[0-9]+]] = load int
// CHECK-NOT: havoc
// CHECK: add int [[R]], 1
// CHECK-NOT: havoc
// CHECK: ret
int unaliased_local_read(int i) {
  int a[2] = {0, 0};
  int *p = a;
  return i + (*p = 1);
}

// CHECK-LABEL: core double_store
// CHECK: bb4:
// CHECK: [[I1:%[0-9]+]] = slot 0
// CHECK: add int {{%[0-9]+}}, 1
// CHECK-NEXT: [[H1:%[0-9]+]] = havoc int
// CHECK: store int [[I1]], [[H1]]
// CHECK: [[I2:%[0-9]+]] = slot 0
// CHECK-NEXT: [[H2:%[0-9]+]] = havoc int
// CHECK: store int [[I2]], [[H2]]
// CHECK: check bounds({{%[0-9]+}}, 4) subscript 'a[i]'
int double_store(int i) {
  int a[4] = {0, 0, 0, 0};
  if (i < 0 || i >= 4)
    return 0;
  int x = i++ + (i = 1);
  return a[i] + x; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

// CHECK-LABEL: core sequenced_stores
// CHECK-NOT: havoc
// CHECK: store int {{%[0-9]+}}, 1
// CHECK-NOT: havoc
// CHECK: ret
int sequenced_stores(int i) {
  int x = (i++, i = 1);
  return x + i;
}

struct pair { int x; int y; };
int take(struct pair p, int v);

// CHECK-LABEL: core record_read
// CHECK: global take
// CHECK-NEXT: slot 0
// CHECK-NEXT: [[R:%[0-9]+]] = slot 1
// CHECK-NEXT: [[X:%[0-9]+]] = havoc int
// CHECK: store int [[R]], [[X]]
// CHECK-NEXT: [[Y:%[0-9]+]] = havoc int
// CHECK: [[RY:%[0-9]+]] = add int * [[R]], 4
// CHECK-NEXT: store int [[RY]], [[Y]]
// CHECK: store int {{%[0-9]+}}, 1
// CHECK: load int [[R]]
// CHECK: call take(
int record_read(void) {
  struct pair s = {0, 0};
  return take(s, s.x = 1);
}

struct zstream { int a[8]; int n; short b; };

// CHECK-LABEL: core distinct_fields_store
// CHECK: bb4:
// CHECK: [[B:%[0-9]+]] = load short
// CHECK-NOT: havoc short
// CHECK: [[N:%[0-9]+]] = havoc int
// CHECK: store int {{%[0-9]+}}, [[N]]
// CHECK: [[V:%[0-9]+]] = havoc int
// CHECK: store int {{%[0-9]+}}, [[V]]
// CHECK: ret
void distinct_fields_store(struct zstream *s) {
  if (s->n < 0 || s->n >= 8)
    return;
  s->a[s->n++] = s->b;
}

struct point { int x; int y; };

// CHECK-LABEL: core same_field_read
// CHECK: [[X:%[0-9]+]] = load int
// CHECK: [[R:%[0-9]+]] = havoc int
// CHECK: store int {{%[0-9]+}}, 1
// CHECK-NEXT: add int [[R]], 1
int same_field_read(struct point *p, struct point *q) {
  return p->x + (q->x = 1);
}

// CHECK-LABEL: core other_field_read
// CHECK: [[X:%[0-9]+]] = load int
// CHECK-NOT: havoc
// CHECK: store int {{%[0-9]+}}, 1
// CHECK-NEXT: add int [[X]], 1
int other_field_read(struct point *p, struct point *q) {
  return p->x + (q->y = 1);
}

union number { int i; float f; };
struct holder { union number u; };

// CHECK-LABEL: core union_member_read
// CHECK: load int
// CHECK: [[R:%[0-9]+]] = havoc int
// CHECK: ret
int union_member_read(struct holder *h) {
  return h->u.i + (h->u.f = 1.0f, 0);
}

struct inner { int z; };
struct outer { struct inner y; };

// CHECK-LABEL: core enclosing_field_store
// CHECK: load int
// CHECK: [[R:%[0-9]+]] = havoc int
// CHECK: ret
int enclosing_field_store(struct outer *s, struct inner *q, struct inner t) {
  return q->z + (s->y = t, 0);
}

// CHECK-LABEL: core own_store
// CHECK: bb4:
// CHECK: add int {{%[0-9]+}}, 1
// CHECK-NEXT: [[H1:%[0-9]+]] = havoc int
// CHECK: store int {{%[0-9]+}}, [[H1]]
// CHECK: [[I:%[0-9]+]] = slot 0
// CHECK-NEXT: [[H2:%[0-9]+]] = havoc int
// CHECK: store int [[I]], [[H2]]
// CHECK: check bounds({{%[0-9]+}}, 4) subscript 'a[i]'
int own_store(int i) {
  int a[4] = {0, 0, 0, 0};
  if (i < 0 || i >= 4)
    return 0;
  i = i++;
  return a[i]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

// CHECK-LABEL: core own_store_other_place
// CHECK: add int {{%[0-9]+}}, 1
// CHECK-NOT: havoc
// CHECK: ret
int own_store_other_place(int i) {
  int j;
  j = i++;
  return j + i;
}

// CHECK-LABEL: core own_store_field
// CHECK: [[N:%[0-9]+]] = add int {{%[0-9]+}}, 1
// CHECK-NOT: havoc
// CHECK: store int {{%[0-9]+}}, [[N]]
// CHECK-NOT: havoc
// CHECK: ret
int own_store_field(struct point *p) {
  p->x = p->y++;
  return p->x;
}

// CHECK-LABEL: core own_compound_store
// CHECK: bb1:
// CHECK: [[I:%[0-9]+]] = slot 0
// CHECK: add int {{%[0-9]+}}, 1
// CHECK-NEXT: [[H1:%[0-9]+]] = havoc int
// CHECK: store int [[I]], [[H1]]
// CHECK: [[J:%[0-9]+]] = slot 0
// CHECK-NEXT: [[H2:%[0-9]+]] = havoc int
// CHECK: store int [[J]], [[H2]]
int own_compound_store(int i) {
  i = i += 1;
  return i;
}

// CHECK-LABEL: core own_member_store
// CHECK: bb1:
// CHECK: add int {{%[0-9]+}}, 1
// CHECK-NEXT: [[H1:%[0-9]+]] = havoc int
// CHECK: store int {{%[0-9]+}}, [[H1]]
// CHECK: [[X:%[0-9]+]] = slot 0
// CHECK-NEXT: [[H2:%[0-9]+]] = havoc int
// CHECK: store int [[X]], [[H2]]
int own_member_store(struct point s) {
  s.x = s.x++;
  return s.x;
}

struct ua { int x; };
struct ub { int y; };
union uab { struct ua a; struct ub b; int z; };
struct wrap { union uab u; int pad; };
struct ring { union uab us[4]; int pad; };

// CHECK-LABEL: core union_struct_member_read
// CHECK: [[R:%[0-9]+]] = havoc int
// CHECK: add int [[R]], 5
// CHECK: ret
int union_struct_member_read(union uab *u) {
  return u->b.y + (u->a.x = 5);
}

// CHECK-LABEL: core union_field_member_read
// CHECK: [[R:%[0-9]+]] = havoc int
// CHECK: add int [[R]], 5
// CHECK: ret
int union_field_member_read(struct wrap *w) {
  return w->u.b.y + (w->u.a.x = 5);
}

// CHECK-LABEL: core union_array_member_read
// CHECK: [[R:%[0-9]+]] = havoc int
// CHECK: add int [[R]], 5
// CHECK: ret
int union_array_member_read(struct ring *r) {
  return r->us[0].b.y + (r->us[0].a.x = 5);
}

// CHECK-LABEL: core union_element_member_read
// CHECK: [[R:%[0-9]+]] = havoc int
// CHECK: add int [[R]], 5
// CHECK: ret
int union_element_member_read(union uab *__counted_by(1) e) {
  return e[0].b.y + (e[0].a.x = 5);
}

// CHECK-LABEL: core union_sibling_field_read
// CHECK: [[X:%[0-9]+]] = load int
// CHECK-NOT: havoc
// CHECK: add int [[X]], 5
// CHECK: ret
int union_sibling_field_read(struct wrap *w) {
  return w->pad + (w->u.a.x = 5);
}

static int *__counted_by(n) pick(int *__counted_by(n) p, int n, int m) {
  return p;
}

// CHECK-LABEL: core call_argument_read
// CHECK: [[K:%[0-9]+]] = havoc int
// CHECK: call pick({{%[0-9]+}}, [[K]], 1)
int call_argument_read(void) {
  int a[8] = {0};
  int k = 4;
  int *q = pick(a, k, k = 1); // expected-error {{Safe C cannot prove the buffer passed to 'pick'}} expected-note {{}}
  return q[0]; // expected-error {{Safe C cannot prove 'q[0]' is in bounds}} expected-note {{}}
}

static int second(int *p, int k) { return k; }

// CHECK-LABEL: core nested_call_argument_read
// CHECK: store int {{%[0-9]+}}, 1
// CHECK: [[K:%[0-9]+]] = havoc int
// CHECK: call second({{%[0-9]+}}, [[K]])
int nested_call_argument_read(void) {
  int a[8] = {0};
  int k = 4;
  return second(pick(a, k, k = 1), k); // expected-error {{Safe C cannot prove the buffer passed to 'pick'}} expected-note {{}} expected-error {{points to a whole element}} expected-note {{}}
}

// CHECK-LABEL: core operand_read_beside_call
// CHECK: call pick(
// CHECK: [[K:%[0-9]+]] = havoc int
// CHECK: add int {{%[0-9]+}}, [[K]]
int operand_read_beside_call(void) {
  int a[8] = {0};
  int k = 4;
  return pick(a, k, k = 1)[0] + k; // expected-error {{Safe C cannot prove the buffer passed to 'pick'}} expected-note {{}} expected-error {{Safe C cannot prove}} expected-note {{}}
}

static int use(int x, int y) { return x; }

// CHECK-LABEL: core count_read_beside_write
// CHECK: [[K:%[0-9]+]] = havoc int
// CHECK: call pick({{%[0-9]+}}, [[K]], 0)
int count_read_beside_write(void) {
  int a[8] = {0};
  int k = 4;
  return use(pick(a, k, 0)[3], k = 1); // expected-error {{Safe C cannot prove the buffer passed to 'pick'}} expected-note {{}} expected-error {{Safe C cannot prove}} expected-note {{}}
}
