// A pointer held in a cell across a join (c10,
// safe-c-notes/increment-4-encodings.md): a join of pointer arms gives the
// cell the hull of the arms' values, null or in bounds where an arm may be
// null, and a null test of the joined cell shows it non-null; not after an
// advance with no new test, and not where an arm offsets a pointer that may
// be null.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained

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
// COMPARE: compare lost member {{.*}}safe-c-core-join.c:[[@LINE+1]]:10 'q->v'
    s += q->v;
// COMPARE: compare lost member {{.*}}safe-c-core-join.c:[[@LINE+1]]:9 'q->next'
    q = q->next;
  }
  return s;
}

int offset_arm(int c, struct node g[2]) {
  struct node *_Nullable p = find();
  struct node *_Nullable q = c ? g : p + 1;
  if (q)
    return q->v;
  return 0;
}
