// The dependence census: each unproven site, classed by its slice.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-bounds-census %s 2>&1 | FileCheck %s --implicit-check-not=safe-c-census:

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
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-5]]:12 slice 3/5 lost kill{{$}}

int index_from_a_parameter(const unsigned char *__counted_by(n) p,
                           unsigned long n, unsigned long i) {
  return p[i];
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-2]]:10 slice 1/1{{$}}

int path_fact_killed_by_a_call(struct buf *b, unsigned long i) {
  if (i < b->len) {
    touch();
    return b->data[i];
  }
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:12 slice 3/4 lost kill{{$}}

int *__bidi_indexable somewhere(void);

int pointer_from_a_call(void) {
  int *q = somewhere();
  return q[0];
}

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
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-5]]:12 slice 8/11{{$}}

int read_flag(void);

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
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-3]]:12 slice 4/10 lost other{{$}}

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
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:12 slice 8/51 lost join{{$}}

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
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:12 slice 3/4 lost kill{{$}}

int loop_test_killed_by_a_call(struct buf *b) {
  int s = 0;
  for (unsigned long i = 0; i < b->len; i++) {
    touch();
    s += b->data[i];
  }
  return s;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:10 slice 5/7 lost kill join loop{{$}}

int compare_with_the_largest_size(unsigned long *__counted_by(n) p, unsigned long n, long i) {
  while (p[i] != (unsigned long)-1)
    i = i + 1;
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:10 slice 2/3{{$}}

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
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-3]]:8 slice 3/5{{$}}

void read_from(const unsigned char *__counted_by(k) q, unsigned long k);
int call_size_killed_by_a_call(struct buf *b, unsigned long k) {
  if (k <= b->len) {
    touch();
    read_from(b->data, k);
  }
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:5 slice 3/4 lost kill{{$}}

int index_from_an_operator(int *__counted_by(n) p, unsigned long n, unsigned long i) {
  if (i < n) {
    unsigned long j = i ^ 1;
    return p[j];
  }
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:12 slice 3/4 lost op{{$}}

unsigned long shift;
int index_reads_a_global(int *__counted_by(n) p, unsigned long n, unsigned long i) {
  if (i < n)
    return p[i + shift];
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-3]]:12 slice 2/3 lost untracked{{$}}

void read_signed(const unsigned char *__counted_by(k) q, int k);
int signed_size_killed_by_a_call(struct buf *b, int k) {
  if (k >= 0 && k <= b->len) {
    touch();
    read_signed(b->data, k);
  }
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:5 slice 3/4 lost kill{{$}}

void read_or_null(const unsigned char *__counted_by_or_null(k) q, unsigned long k);
int size_or_null_killed_by_a_call(struct buf *b, unsigned long k) {
  if (k <= b->len) {
    touch();
    read_or_null(b->data, k);
  }
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:5 slice 3/4 lost kill{{$}}

#define TWICE(x) ((x) * 2)
int site_in_a_macro_argument(struct buf *b, unsigned long i) {
  if (i < b->len) {
    touch();
    return TWICE(b->data[i]);
  }
  return 0;
}
// CHECK: safe-c-census: {{.*}}safe-c-dependence-census.c:[[@LINE-4]]:18 slice 3/4 lost kill{{$}}
