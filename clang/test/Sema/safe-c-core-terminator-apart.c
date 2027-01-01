// A 0 a store leaves is there after a store to other bytes of the object, and a
// search that stops at the 0 stays below the 0 in a loop under a test.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs %s 2>&1 | \
// RUN:   FileCheck %s --implicit-check-not=error:

struct table {
  unsigned char size[257];
  unsigned short code[256];
  int delta[17];
};
struct named {
  int kind;
  char first[9];
  char last[9];
  union {
    char bytes[4];
    int word;
  } tag;
};

int another_array(struct table *h, unsigned m) {
  int k = 0;
  if (m > 256)
    return 0;
  h->size[m] = 0;
  while (h->size[k] == 1) {
    h->code[k] = 7;
    k++;
  }
  return k;
}

int another_array_in_an_outer_loop(struct table *h, unsigned m) {
  int k = 0;
  if (m > 256)
    return 0;
  h->size[m] = 0;
  for (int j = 1; j <= 16; ++j) {
    h->delta[j] = k;
    while (h->size[k] == j)
      h->code[k++] = 7;
  }
  return k;
}

int searched_under_a_test(struct table *h, unsigned m) {
  int k = 0;
  if (m > 256)
    return 0;
  h->size[m] = 0;
  for (int j = 1; j <= 16; ++j)
    if (h->size[k] == j)
      while (h->size[k] == j)
        k++;
  return k;
}

int below_the_zero(unsigned m) {
  char a[16];
  unsigned i = 0;
  for (unsigned j = 0; j < 16; ++j)
    a[j] = 'x';
  if (m > 15)
    return 0;
  a[m] = 0;
  while (a[i]) {
    a[i] = 'y';
    i++;
  }
  return i;
}

int past_the_zero(unsigned m) {
  char a[16];
  unsigned i = 0;
  for (unsigned j = 0; j < 16; ++j)
    a[j] = 'x';
  if (m > 14)
    return 0;
  a[m] = 0;
  a[m + 1] = 'z';
  while (a[i])
    i++;
  return i;
}

int field_past_the_start(struct named *n, unsigned m) {
  int k = 0;
  if (m > 8)
    return 0;
  n->first[m] = 0;
  n->kind = 1;
  while (n->first[k])
    k++;
  return k;
}

int one_in_each_field(struct named *n, unsigned m) {
  int i = 0, k = 0;
  if (m > 8)
    return 0;
  n->first[m] = 0;
  n->last[8 - m] = 0;
  while (n->first[i])
    i++;
  while (n->last[k])
    k++;
  return i + k;
}

int in_a_local_struct(unsigned m) {
  struct named n = {0};
  int k = 0;
  if (m > 7)
    return 0;
  n.last[8] = 0;
  n.last[m] = 'x';
  n.kind = 1;
  while (n.last[k])
    k++;
  return k;
}

int the_other_field_holds_it(struct named *n, unsigned m) {
  int k = 0;
  if (m > 8)
    return 0;
  n->first[m] = 0;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= k && k < 9' for 'n->last[k]'
  while (n->last[k])
    k++;
  return k;
}

int another_member_of_the_union(struct named *n) {
  int k = 0;
  n->tag.bytes[3] = 0;
  n->tag.word = 0x01010101;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= k && k < 4' for 'n->tag.bytes[k]'
  while (n->tag.bytes[k])
    k++;
  return k;
}

int another_struct_each_turn(struct named *__counted_by(c) n, int c) {
  int t = 0;
  if (c < 1)
    return 0;
  n[0].first[8] = 0;
  for (int i = 0; i < c; i++) {
    int k = 0;
    // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= k && k < 9' for 'n[i].first[k]'
    while (n[i].first[k])
      k++;
    t += k;
  }
  return t;
}

int over_the_zero(struct table *h, unsigned m, unsigned n) {
  int k = 0;
  if (m > 256 || n > 256)
    return 0;
  h->size[m] = 0;
  h->size[n] = 1;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= k && k < 257' for 'h->size[k]'
  while (h->size[k] == 1)
    k++;
  return k;
}

int at_or_below_the_zero(struct table *h, unsigned m, unsigned n) {
  int k = 0;
  if (m > 256 || n > m)
    return 0;
  h->size[m] = 0;
  h->size[n] = 1;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= k && k < 257' for 'h->size[k]'
  while (h->size[k] == 1)
    k++;
  return k;
}

int wide_store_reaches_the_zero(unsigned m) {
  union {
    char c[16];
    short s[8];
  } a;
  unsigned i = 0;
  for (unsigned j = 0; j < 16; ++j)
    a.c[j] = 'x';
  if (m > 6)
    return 0;
  a.c[2 * m + 1] = 0;
  a.s[m] = 0x0101;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'i < 16' for 'a.c[i]'
  while (a.c[i])
    i++;
  return i;
}

int through_another_table(struct table *h, struct table *g, unsigned m) {
  int k = 0;
  if (m > 256)
    return 0;
  h->size[m] = 0;
  g->size[0] = 1;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= k && k < 257' for 'h->size[k]'
  while (h->size[k] == 1)
    k++;
  return k;
}

int searched_past_the_zero(struct table *h, unsigned m) {
  int k = 0;
  if (m > 256)
    return 0;
  h->size[m] = 0;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= k && k < 257' for 'h->size[k]'
  while (h->size[k] <= 1) {
    h->delta[0] = k;
    k++;
  }
  return k;
}

int ends(char *__bidi_indexable t) _Post(_Terminated(t)) _Writes(t);
int ended(const char *__bidi_indexable t) _Pre(_Terminated(t)) _Writes();

int ended_past_a_pointer(char *__bidi_indexable p, unsigned i) {
  char *q = p + i;
  __SIZE_TYPE__ k = 0;
  ends(q);
  while (q[k])
    k++;
  return ended(q) + k;
}

int ended_after_a_step(char *__bidi_indexable p) {
  p += 3;
  ends(p);
  return ended(p);
}

int ended_before_the_step(char *__bidi_indexable p) {
  ends(p);
  p += 3;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '_Terminated(p)', which 'ended' requires
  return ended(p);
}

int ended_then_written(char *__bidi_indexable p, unsigned i) {
  char *q = p + 1;
  ends(q);
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'p[i]' is in bounds
  p[i] = 1;
  // CHECK: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '_Terminated(q)', which 'ended' requires
  return ended(q);
}
