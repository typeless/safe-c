// A pointer held in a cell across a join
// (safe-c-notes/core-language.md): a join of pointer arms gives the
// cell the hull of the arms' values, null or in bounds where an arm may be
// null, and a null test of the joined cell shows it non-null; not after an
// advance with no new test, and not where an arm offsets a pointer that may
// be null.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs %s 2>&1 | \
// RUN:   FileCheck %s --check-prefix=COMPARE --implicit-check-not=error:

struct node { int v; struct node *_Nullable next; };
struct node *_Nullable find(void);
void use(int);

int either_object(int c, struct node *a, struct node *b) {
  struct node *r = c ? a : b;
  return r->v;
}

int address_or_array(int c, int y, int u[2]) {
  int *p = c ? &y : u;
  return *p;
}

void walk_tested_in_condition(struct node *head) {
  for (struct node *_Nullable q = head; q; q = q->next)
    use(q->v);
}

int tail_walk(void) {
  struct node *_Nullable tail = find();
  while (tail && tail->next)
    tail = tail->next;
  return tail ? tail->v : 0;
}

int advanced_without_test(int n) {
  struct node *_Nullable q = find();
  if (!q)
    return 0;
  int s = 0;
  for (int i = 0; i < n; ++i) {
    // COMPARE-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove 'q->v' is in bounds
    // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: dereference of nullable pointer 'struct node *__bidi_indexab
    s += q->v;
    // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: dereference of nullable pointer 'struct node *__bidi_indexab
    q = q->next;
  }
  return s;
}

int offset_arm(int c, struct node g[2]) {
  struct node *_Nullable p = find();
  // COMPARE-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: pointer arithmetic over a __bidi_indexable local variable 'p
  // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: pointer arithmetic on nullable pointer 'struct node *__bidi_
  struct node *_Nullable q = c ? g : p + 1;
  if (q)
    // COMPARE-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'q->v' is in bounds
    return q->v;
  return 0;
}

void use_int(int);

void reassigned_under_test(int k) {
  int n = 0;
  int *i = &n;
  struct node *_Nullable a = 0;
  for (int x = 0; x < k; x++) {
    if (a)
      i = &a->v;
    use_int(*i);
    a = find();
  }
}

void null_until_assigned(int k) {
  int a[2] = {0};
  int *_Nullable p = 0;
  for (int x = 0; x < k; x++) {
    if (p)
      use_int(p[1]);
    p = a;
  }
}

struct item { struct item *_Nullable next; struct item *_Nullable child; };

void each_of_no_array(void) {
  struct item *_Nullable array = 0;
  struct item *_Nullable element = 0;
  for (element = (array != 0) ? array->child : 0; element != 0;
       element = element->next)
    ;
}
