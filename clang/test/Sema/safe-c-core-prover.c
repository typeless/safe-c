// The core prover's integer rules: a value is exact only where its type holds
// it, a conversion to a narrower or other-signed type gives the type's range,
// and a product or a difference is bounded by its operands' intervals. A
// local's cell keeps the stored value only until a store, a join or a loop
// changes it: a store at an unknown index into the same local, a wrapping sum,
// a narrowing store, a bit-field, a loop one past the end, and a '__block'
// local a block writes leave the access unproven. A pointer whose bounds C
// states apart from its object ('__ended_by', '__counted_by_or_null', a
// counted flexible array member) has no bounds but those, so an access past
// them is unproven even inside the object. A key only the core proves prints
// 'gained'; a key neither side proves prints nothing.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -fblocks %s 2>&1 | FileCheck \
// RUN:   %s --implicit-check-not=error:

int a256[256];
int a128[128];
int a2[2];
int big[70000];

int unsigned_char_index(unsigned char c) { return a256[c]; }
// CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'c >= 0'
int signed_char_index(signed char c) { return a256[c]; }
int signed_char_as_unsigned(signed char c) { return a256[(unsigned char)c]; }
// CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'c < 128'
int unsigned_char_past_end(unsigned char c) { return a128[c]; }
int product(unsigned char c, unsigned char d) { return big[c * d]; }
// CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'c - d >= 0'
int difference(unsigned char c, unsigned char d) { return a256[c - d]; }
int wrapped_sum(unsigned char c) { return a256[(unsigned char)(c + 1)]; }
// CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '(signed char)c >= 0'
int unsigned_as_signed(unsigned char c) { return a256[(signed char)c]; }
int bool_index(_Bool b) { return a2[b]; }
// CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'b + 1 < 2'
int bool_past_end(_Bool b) { return a2[b + 1]; }
// CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= -c && -c < 128'
int negated(signed char c) { return a128[-c]; }
// CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= c * c && c * c < 256'
int square_past_end(signed char c) { return a256[c * c]; }
// CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'c * c >= 0'
int square(signed char c) { return big[c * c]; }
int truncated_unsigned_long(unsigned long u) { return a256[(unsigned char)u]; }
// CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'c >= 0'
int plain_char(char c) { return a256[c]; }
int reflected(unsigned char c) { return a256[c] + a256[-c + 255]; }

int a4[4];
int a10[10];
int a200[200];
int loop_one_past(void) {
  int s = 0;
  for (int i = 0; i <= 10; i++)
    // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'i < 10'
    s += a10[i];
  return s;
}
int wrapping_guard(int i) {
  int j = i + 1;
  if (j < 0 || j >= 4)
    return 0;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= i && i < 4'
  return a4[i];
}
int joined_past_end(int c) {
  int k;
  if (c)
    k = 1;
  else
    k = 4;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'k < 4'
  return a4[k];
}
int store_at_unknown_index(int i, int k) {
  int v[4] = {0, 1, 2, 3};
  if (i < 0 || i >= 4)
    return 0;
  v[0] = i;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= k && k < 4'
  v[k] = 100;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= v[0] && v[0] < 4'
  return a4[v[0]];
}
int narrowing_store(int i) {
  if (i < 0 || i >= 200)
    return 0;
  signed char c = i;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'c >= 0'
  return a200[c];
}
int wrapped_increment(void) {
  unsigned char c = 255;
  c++;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'c < 4'
  return a4[c];
}
struct nibbles {
  unsigned a : 4;
  unsigned b : 4;
};
int bit_field_neighbour(unsigned x) {
  struct nibbles s = {0, 0};
  s.a = x;
  if (s.a >= 4)
    return 0;
  s.b = 15;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 's.a < 4'
  return a4[s.a];
}
// CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C has no rules for this kind of type ('BlockPointer')
// CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C has no rules for this kind of type ('BlockPointer')
void run(void (^b)(void));
int block_writes_local(int i) {
  __block int j = i;
  if (j < 0 || j >= 4)
    return 0;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: blocks are not checked: what one captures may be gone when i
  run(^{ j = 100; });
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= j && j < 4'
  return a4[j];
}
int ended_by_past_end(void) {
  int a[4] = {0};
  int *e = a + 2;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove the pointer assigned here holds as many elements as its count says
  int *__ended_by(e) s = a;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 's[3]' is in bounds
  return s[3];
}
int counted_or_null_past_count(void) {
  int a[4] = {0};
  int n = 2;
  int *__counted_by_or_null(n) p = a;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '3 < n'
  return p[3];
}
struct flexible {
  int n;
  int d[__counted_by(n)];
};
union flexible_storage {
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: 'struct flexible' ends in an array whose length is a field,
  struct flexible f;
  int a[8];
};
int flexible_past_count(void) {
  union flexible_storage u = {.a = {2}};
  // CHECK-DAG: :[[@LINE+2]]:{{[0-9]+}}: error: Safe C cannot prove 'u.f.d[5]' is in bounds
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*(u.f.d + 5)' is in bounds
  return u.f.d[5] + *(u.f.d + 5);
}
struct ended_pair {
  int *__ended_by(e) p;
  int *e;
};
int ended_member_past_end(void) {
  int g[8] = {0};
  struct ended_pair x = {g, g + 2};
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*(x.p + 5)' is in bounds
  return *(x.p + 5);
}

// CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: 'struct flexible' ends in an array whose length is a field,
struct G { struct flexible f; int k; };
int fam_store_reaches_neighbour(void) {
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: flexible array member is initialized with 0 elements, but co
  struct G g = {{1}, 0};
  int a[4] = {0, 0, 0, 0};
  g.k = 0;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'g.f.d[0]' is in bounds
  g.f.d[0] = 7;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= g.k && g.k < 4'
  return a[g.k];
}

int unsequenced_pointer_store(void) {
  int x = 0;
  int a[4] = {0, 0, 0, 0};
  int *p = a;
  int same = (p = &x) == (p = &x);
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '*p' is in bounds
  *p = 7;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= x && x < 4'
  return a[x] + same;
}

int bound_store_reaches_local(void) {
  int x = 1;
  int *l = __ptr_lower_bound(&x);
  *l = 9;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= x && x < 4'
  return a4[x];
}

int store_through_alias(void) {
  int k = 1;
  int *p = &k;
  *p = 7;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= k && k < 4'
  return a4[k];
}

int step_three_not_equal(void) {
  int b10[10] = {0};
  int s = 0;
  for (int i = 0; i != 10; i += 3)
    // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= i && i < 10'
    s += b10[i];
  return s;
}

struct holder { int *__single p; };
struct holder make_holder(int *__single p);

int forge_local(void) {
  int x = 1;
  int *__bidi_indexable q;
  __unsafe { q = __unsafe_forge_bidi_indexable(int *, &x, 4); }
  q[0] = 9;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= x && x < 4'
  return a4[x];
}

int forge_narrower_than_object(void) {
  int *__bidi_indexable q;
  __unsafe { q = __unsafe_forge_bidi_indexable(int *, a256, 4); }
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'q[3]' is in bounds
  return q[3];
}

int forge_single_widened(void) {
  __unsafe {
    int *__single s = __unsafe_forge_single(int *, a256);
    int *__bidi_indexable q = s;
    return q[3];
  }
}

int record_copy_carries_local(void) {
  int x = 1;
  struct holder h = {&x};
  struct holder g = h;
  *g.p = 9;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= x && x < 4'
  return a4[x];
}

int conditional_local(int c) {
  int x = 1, y = 1;
  *(c ? &x : &y) = 9;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= x && x < 4'
  return a4[x];
}

int comma_local(void) {
  int x = 1, y = 0;
  *(y++, &x) = 9;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= x && x < 4'
  return a4[x];
}

int record_call_local(void) {
  int x = 1;
  *make_holder(&x).p = 9;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove '0 <= x && x < 4'
  return a4[x];
}

struct pair { int x, y; };

int single_cast_widened(struct pair *p) {
  char *__single c = (char *)p;
  char *__bidi_indexable b = c;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'b[1]' is in bounds
  return b[1];
}

int single_element_widened(void) {
  int *__single c = &a256[0];
  int *__bidi_indexable b = c;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'b[1]' is in bounds
  return b[1];
}

int single_decay_widened(void) {
  int *__single c = a256;
  int *__bidi_indexable b = c;
  // CHECK-DAG: :[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove 'b[1]' is in bounds
  return b[1];
}
