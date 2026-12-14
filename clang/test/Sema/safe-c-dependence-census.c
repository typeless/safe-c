// The dependence census: each unproven site, classed by its slice.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-bounds-census %s 2>&1 | FileCheck %s --implicit-check-not=safe-c-census:

#include <safe-c-static-bounds-libc.h>

struct buf {
  unsigned long len;
  unsigned char *__counted_by(len) data;
};
void touch(void);

int count_assignment_killed_by_a_call(struct buf *t, struct buf *s, unsigned long j) {
  if (j <= s->len) {
    touch();
    t->len = j;
    t->data = s->data;
  }
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-5]]:12 slice 3/5 drop call+kill@[[@LINE-6]]:5 lost kill{{$}}

int index_from_a_parameter(const unsigned char *__counted_by(n) p,
                           unsigned long n, unsigned long i) {
  return p[i];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice 1/1 drop never roots param{{$}}

int path_fact_killed_by_a_call(struct buf *b, unsigned long i) {
  if (i < b->len) {
    touch();
    return b->data[i];
  }
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:12 slice 3/4 drop call+kill@[[@LINE-5]]:5 lost kill{{$}}

int *__bidi_indexable somewhere(void);

int pointer_from_a_call(void) {
  int *q = somewhere();
  return q[0];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 skip bounds{{$}}

int fact_from_the_previous_iteration(const unsigned char *__counted_by(n) p,
                                     unsigned long n,
                                     const unsigned long *__counted_by(m) v,
                                     unsigned long m) {
  int s = 0, f = 0;
  for (unsigned long i = 0; i < m; i++) {
    unsigned long k = v[i];
    if (f)
      s += p[k];
    f = (k < n);
  }
  return s;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-5]]:12 slice 8/11 drop never roots param element constant gone@[[@LINE-7]]:5:ArraySubscriptExpr{{$}}

int read_flag(void);
unsigned long next_slot(void);

int flag_also_written_from_a_call(const unsigned char *__counted_by(n) p,
                                  unsigned long n, unsigned long i, int x) {
  int ok;
  if (x) {
    ok = read_flag();
    if (!ok)
      return 0;
    return 1;
  }
  ok = (i < n);
  if (ok)
    return p[i];
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-3]]:12 slice 4/10 drop never roots param lost other{{$}}

int flag_past_the_cap_keeps_nothing(const unsigned char *__counted_by(n) p,
                                    unsigned long n,
                                    const int *__counted_by(m) c,
                                    unsigned long m) {
  int f0 = 0, f1 = 0, f2 = 0, f3 = 0, f4 = 0, f5 = 0, f6 = 0, f7 = 0, f8 = 0;
  if (n > 0)
    f0 = 1;
  if (n > 1)
    f1 = 1;
  if (n > 2)
    f2 = 1;
  if (n > 3)
    f3 = 1;
  if (n > 4)
    f4 = 1;
  if (n > 5)
    f5 = 1;
  if (n > 6)
    f6 = 1;
  if (n > 7)
    f7 = 1;
  if (n > 8)
    f8 = 1;
  int s = 0;
  for (unsigned long i = 0; i < m; i++) {
    if (f0 && c[i])
      s += p[0];
    if (f1 && c[i])
      s += p[1];
    if (f2 && c[i])
      s += p[2];
    if (f3 && c[i])
      s += p[3];
    if (f4 && c[i])
      s += p[4];
    if (f5 && c[i])
      s += p[5];
    if (f6 && c[i])
      s += p[6];
    if (f7 && c[i])
      s += p[7];
    if (f8 && c[i])
      s += p[8];
  }
  return s;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:12 slice 8/51 drop never roots param element constant lost join{{$}}

struct cursor {
  unsigned long pos;
};

int index_path_killed_by_a_call(const unsigned char *__counted_by(n) p,
                                unsigned long n, struct cursor *s) {
  if (s->pos < n) {
    touch();
    return p[s->pos];
  }
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:12 slice 3/4 drop call+kill@[[@LINE-5]]:5 lost kill{{$}}

int loop_test_killed_by_a_call(struct buf *b) {
  int s = 0;
  for (unsigned long i = 0; i < b->len; i++) {
    touch();
    s += b->data[i];
  }
  return s;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:10 slice 5/7 drop call+kill@[[@LINE-5]]:5 lost kill join loop{{$}}

int compare_with_the_largest_size(unsigned long *__counted_by(n) p, unsigned long n, long i) {
  while (p[i] != (unsigned long)-1)
    i = i + 1;
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:10 slice 2/3 drop never roots param element{{$}}

struct item {
  int v;
};
struct item *__counted_by_or_null(n) make(unsigned long n);
int pick(void);
void take(struct item *it);
int compiler_made_check_is_not_counted(void) {
  struct item *__bidi_indexable h = make(sizeof *h);
  if (!h)
    return 1;
  take(&h[pick()]);
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-3]]:8 slice 3/5 drop never roots call{{$}}

void read_from(const unsigned char *__counted_by(k) q, unsigned long k);
int call_size_killed_by_a_call(struct buf *b, unsigned long k) {
  if (k <= b->len) {
    touch();
    read_from(b->data, k);
  }
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:5 slice 3/4 drop call+kill@[[@LINE-5]]:5 lost kill{{$}}

int index_from_an_operator(int *__counted_by(n) p, unsigned long n, unsigned long i) {
  if (i < n) {
    unsigned long j = i ^ 1;
    return p[j];
  }
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:12 slice 3/4 drop never roots param lost op{{$}}

unsigned long shift;
int index_reads_a_global(int *__counted_by(n) p, unsigned long n, unsigned long i) {
  if (i < n)
    return p[i + shift];
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-3]]:12 slice 2/3 drop never roots param global lost untracked{{$}}

void read_signed(const unsigned char *__counted_by(k) q, int k);
int signed_size_killed_by_a_call(struct buf *b, int k) {
  if (k >= 0 && k <= b->len) {
    touch();
    read_signed(b->data, k);
  }
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:5 slice 3/4 drop call+kill@[[@LINE-5]]:5 lost kill{{$}}

void read_or_null(const unsigned char *__counted_by_or_null(k) q, unsigned long k);
int size_or_null_killed_by_a_call(struct buf *b, unsigned long k) {
  if (k <= b->len) {
    touch();
    read_or_null(b->data, k);
  }
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:5 slice 3/4 drop call+kill@[[@LINE-5]]:5 lost kill{{$}}

#define TWICE(x) ((x) * 2)
int site_in_a_macro_argument(struct buf *b, unsigned long i) {
  if (i < b->len) {
    touch();
    return TWICE(b->data[i]);
  }
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:18 slice 3/4 drop call+kill@[[@LINE-5]]:5 lost kill{{$}}

int copy_after_a_kill(struct buf *b, unsigned long i) {
  if (i < b->len) {
    touch();
    unsigned long j = i;
    return b->data[j];
  }
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:12 slice 4/5 drop call+kill@[[@LINE-6]]:5 lost kill{{$}}

int store_kills_the_bound(struct buf *b, struct cursor *c, unsigned long i) {
  if (i < b->len) {
    c->pos = 0;
    return b->data[i];
  }
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:12 slice 3/4 drop call+kill@[[@LINE-5]]:5 lost kill{{$}}

int widening_drops_the_bound(const unsigned char *__counted_by(n) p, unsigned long n) {
  if (n < 10)
    return 0;
  unsigned long i = 0;
  while (read_flag())
    if (i < 7)
      i = i + 2;
  return p[i];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice 6/7 drop unbounded@[[@LINE-5]]:10{{$}}

int terminator_killed_by_a_call(char *__counted_by(m) d, unsigned long m,
                                const char *string) {
  unsigned long length = strlen(string);
  if (length > m)
    return 0;
  touch();
  memcpy(d, __null_terminated_to_indexable(string), length);
  return 1;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-3]]:3 slice 3/6 drop call@[[@LINE-4]]:3{{$}}

int terminator_after_a_store(char *__counted_by(m) d, unsigned long m,
                             const char *string, struct cursor *c) {
  unsigned long length = strlen(string);
  if (length > m)
    return 0;
  c->pos = 0;
  memcpy(d, __null_terminated_to_indexable(string), length);
  return 1;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-3]]:3 slice 3/6 drop call@[[@LINE-4]]:3{{$}}

int kill_in_a_loop_shows_at_the_call(struct buf *b, unsigned long i,
                                      int c) {
  int s = 0;
  if (i < b->len)
    while (c) {
      touch();
      s += b->data[i];
    }
  return s;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:12 slice 4/6 drop call+kill@[[@LINE-5]]:7 lost kill{{$}}

int checked_on_one_path_only(struct buf *b, unsigned long i, int c) {
  if (c) {
    if (i >= b->len)
      return 0;
    touch();
  }
  return b->data[i];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice 4/5 drop call+kill@[[@LINE-4]]:5 never roots param field lost kill join{{$}}

int index_written_a_block_before(struct buf *b, unsigned long w) {
  if (!(b->len > 0))
    return 0;
  unsigned long r = 0;
  r = next_slot();
  if (r == w)
    return 0;
  return b->data[r];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice 4/7 drop never roots param field call{{$}}

int count_raised_in_the_loop(void) {
  int a[2] = {0};
  int m = 2;
  for (int i = 0; i < 2; i++) {
    int n = m;
    int *__counted_by(n) p = a;
    m = 9;
    p[n - 1] = 1;
  }
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-6]]:30 slice 4/10 drop carried@[[@LINE-8]]:19{{$}}

int swapped_in_the_loop(void) {
  int a[4] = {0};
  int x = 0;
  while (read_flag())
    x = 3 - x;
  return a[x];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice 4/5 drop unbounded@[[@LINE-4]]:10{{$}}

int joined_sum(const unsigned char *__counted_by(n) p, unsigned long n,
               unsigned long i, unsigned long j, int c) {
  if (c) {
    if (i >= n)
      return 0;
    j = 0;
  } else {
    if (j >= n)
      return 0;
    i = 0;
  }
  return p[i + j];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice 6/8 drop plain@[[@LINE-2]]:10 lost join{{$}}

int counted_without_a_check(void) {
  int a[16] = {0};
  unsigned long i = 0;
  while (read_flag())
    i++;
  return a[i];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice 4/5 drop unbounded@[[@LINE-4]]:10{{$}}

int counted_past_eight_elements_in_eight_passes(void) {
  int a[8] = {0};
  unsigned long i = 0;
  while (read_flag())
    i++;
  return a[i];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice 4/5 drop carried@[[@LINE-4]]:10{{$}}

int counted_past_nine_elements_in_eight_passes(void) {
  int a[9] = {0};
  unsigned long i = 0;
  while (read_flag())
    i++;
  return a[i];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice 4/5 drop unbounded@[[@LINE-4]]:10{{$}}

int joined_past_the_cap(const unsigned char *__counted_by(n) p,
                        unsigned long n, unsigned long i, unsigned long j) {
  int f1 = 0, f2 = 0, f3 = 0, f4 = 0;
  if (read_flag())
    f1 = 1;
  if (read_flag())
    f2 = 1;
  if (read_flag())
    f3 = 1;
  if (read_flag()) {
    f4 = 1;
    if (i >= n)
      return 0;
    j = 0;
  } else {
    if (j >= n)
      return 0;
    i = 0;
  }
  if (f1 + f2 + f3 + f4 > 9)
    return 1;
  return p[i + j];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice 18/22 drop cap@[[@LINE-4]]:7 lost join{{$}}

int inner_loop_in_a_pass(const unsigned char *__counted_by(n) p,
                         unsigned long n, unsigned long i) {
  if (i >= n)
    return 0;
  while (read_flag()) {
    while (read_flag())
      i = i + 1;
  }
  return p[i];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice 5/6 drop merge@[[@LINE-5]]:12{{$}}

unsigned long gpos;
unsigned long next_index(void);

int root_from_an_element(const unsigned char *__counted_by(n) p,
                         unsigned long n, const unsigned long *order) {
  unsigned long i = order[0];
  return p[i];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice 2/2 drop never roots param element{{$}}

int root_from_a_call(const unsigned char *__counted_by(n) p,
                     unsigned long n) {
  unsigned long i = next_index();
  return p[i];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice 2/2 drop never roots param call{{$}}


int root_from_a_global(const unsigned char *__counted_by(n) p,
                       unsigned long n) {
  return p[gpos];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice 1/1 drop never roots param global{{$}}

int root_killed_by_a_call(struct buf *b) {
  int a[4] = {0};
  touch();
  return a[b->len];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice 1/3 drop never roots param field{{$}}

int no_root_from_a_discarded_call_under_an_if(struct buf *b, int c) {
  int a[4] = {0};
  if (c)
    touch();
  return a[b->len];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice {{[0-9]+/[0-9]+}} drop never roots param field{{$}}

int bound_gone_at_a_xor(void) {
  int a[4] = {0};
  unsigned long i = 3;
  unsigned long j = i ^ 1;
  return a[j];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice 3/4 drop never roots constant gone@[[@LINE-3]]:3:BinaryOperator{{$}}

int bound_gone_before_the_use(int c, unsigned long n) {
  int a[4] = {0};
  unsigned long i = 2;
  if (c)
    i = n;
  return a[i];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice 4/5 drop never roots param constant gone@[[@LINE-2]]:10:before{{$}}

int lower_bound_gone_at_a_subtraction(const unsigned char *__counted_by(n) p,
                                      unsigned long n, int u) {
  if (n < 8)
    return 0;
  int k = 5;
  k = k - u;
  if (k > 6)
    return 0;
  return p[k];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice 5/7 drop never roots param constant gone@[[@LINE-5]]:3:BinaryOperator lost other{{$}}

int two_bounds_gone_at_two_nodes(const unsigned char *__counted_by(n) p,
                                 unsigned long n, int c, int m, int u) {
  if (m < 0)
    return 0;
  int k = 5;
  if (c)
    k = m;
  int j = k;
  j = j - u;
  return p[j];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice {{[0-9]+/[0-9]+}} drop never roots param constant gone@[[@LINE-4]]:3:before gone@[[@LINE-3]]:3:BinaryOperator{{$}}

int two_bounds_gone_at_one_node(const unsigned char *__counted_by(n) p,
                                unsigned long n, int c, int m, int u) {
  if (m < 0)
    return 0;
  int k = 5;
  if (c)
    k = m;
  k = k - u;
  return p[k];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice {{[0-9]+/[0-9]+}} drop never roots param constant gone@[[@LINE-3]]:3:BinaryOperator gone@[[@LINE-3]]:3:before{{$}}

int relational_bound_kept_past_a_sum(const unsigned char *__counted_by(n) p,
                                     unsigned long n, unsigned int k) {
  if (k >= n)
    return 0;
  unsigned int i = 0;
  i = i + k;
  i = i * 2;
  return p[i];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice {{[0-9]+/[0-9]+}} drop never roots param constant gone@[[@LINE-3]]:3:BinaryOperator lost op{{$}}

int added(int n);
int added(int n) _Pre(n >= 1);
int skipped_contract(int m) { return added(m); }
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-1]]:38 skip kind{{$}}

const char *__null_terminated
skipped_terminator_step(const char *__null_terminated a, char c) {
  if (*a != c)
    return a;
  return a + 1;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:12 skip kind{{$}}

static void restricted(char *__counted_by(n) restrict d,
                       const char *__counted_by(n) s, unsigned long n)
    _Writes(d) {
  (void)d;
  (void)s;
}
int skipped_restrict(void) {
  char a[8] = "xy";
  restricted(a, a, 4);
  return a[0];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-3]]:14 skip kind{{$}}

static void ended(int *__ended_by(e) p, int *e) {
  (void)p;
  (void)e;
}
int skipped_form(void) {
  int x[8] = {0};
  ended(x + 4, x + 2);
  return x[0];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-3]]:3 skip form{{$}}
