// A test that a value is not 0 is kept through a call's result, a flag, a
// conversion that is 0 only where its operand is, and a join. A string's
// pointer steps only over a byte that such a test says is not the terminator.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -mllvm \
// RUN:   -safe-c-ownership=false -verify -verify-ignore-unexpected=note %s

typedef __SIZE_TYPE__ size_t;
int space(int c) _Writes() _Post(return == 0 || c != 0);
int plain(int c) _Writes();
void need(int c) _Pre(c != 0) _Writes();
void touch(void);

void result(int c) { if (space(c)) need(c); }
void result_not_tested(int c) {
  space(c);
  need(c); // expected-error {{Safe C cannot prove 'c != 0'}}
}
void result_of_other(int c, int d) {
  if (space(d))
    need(c); // expected-error {{Safe C cannot prove 'c != 0'}}
}
void result_no_condition(int c) {
  if (plain(c))
    need(c); // expected-error {{Safe C cannot prove 'c != 0'}}
}
void result_zero(int c) {
  if (!space(c))
    need(c); // expected-error {{Safe C cannot prove 'c != 0'}}
}

int skip(const char *p) { while (space((unsigned char)*p)) p++; return *p; }
int skip_twice(const char *p) {
  while (space((unsigned char)*p)) {
    p++;
    p++; // expected-error {{cannot prove 'p++' does not step past the terminator}}
  }
  return *p;
}
int skip_next(const char *p) {
  if (space((unsigned char)p[0]) || plain(*p))
    p++; // expected-error {{cannot prove 'p++' does not step past the terminator}}
  return *p;
}

int widened(const char *p) { unsigned char c = *p; if (c == 0) return 0; p++; return *p; }
int wide_local(const char *p) { int c = *p; if (space(c)) p++; return *p; }
void narrowed(int c) {
  char low = c;
  if (low == 0)
    return;
  need(low);
}
void low_byte_of(char c) { if ((int)c) need(c); }
void may_wrap(int c) {
  if (c != 0)
    need((char)c); // expected-error {{Safe C cannot prove '(char)c != 0'}}
}
void may_wrap_flag(long c) {
  int low = c;
  if (c)
    need(low); // expected-error {{Safe C cannot prove 'low != 0'}}
}
void does_not_wrap(int c) {
  if (c > 0 && c < 256)
    need((unsigned char)c);
}
void wraps_at_limit(int c) {
  if (c > 0 && c <= 256)
    need((unsigned char)c); // expected-error {{Safe C cannot prove '((unsigned char)c) != 0'}}
}
int narrow_equal(const char *p, int c) {
  if (c > 0 && *p == (char)c)
    p++; // expected-error {{cannot prove 'p++' does not step past the terminator}}
  return *p;
}

int flag(const char *p) { size_t sign = *p == '+' || *p == '-'; if (sign) p++; return *p; }
int flag_two_paths(const char *p) {
  int sign;
  if (*p == '+')
    sign = 1;
  else
    sign = *p == '-';
  if (sign)
    p++;
  return *p;
}
int flag_or_zero(const char *p) {
  int sign = *p == '-' || *p == 0;
  if (sign)
    p++; // expected-error {{cannot prove 'p++' does not step past the terminator}}
  return *p;
}
int flag_stale(const char *p) {
  int sign = *p == '-';
  if (sign)
    p++;
  if (sign)
    p++; // expected-error {{cannot prove 'p++' does not step past the terminator}}
  return *p;
}
int flag_after_store(char *__null_terminated p, char *__counted_by(1) q) {
  int sign = *p == '-';
  q[0] = 0;
  if (sign)
    p++; // expected-error {{cannot prove 'p++' does not step past the terminator}}
  return *p;
}
int flag_after_call(const char *p) {
  int sign = *p == '-';
  touch();
  if (sign)
    p++; // expected-error {{cannot prove 'p++' does not step past the terminator}}
  return *p;
}
void reassigned(int c, int n) {
  int set = c != 0;
  while (n-- > 0) {
    if (set)
      need(c); // expected-error {{Safe C cannot prove 'c != 0'}}
    c = n;
  }
}
int one_path(const char *p, int other) {
  int sign = *p == '-';
  if (other)
    sign = 1;
  if (sign)
    p++; // expected-error {{cannot prove 'p++' does not step past the terminator}}
  return *p;
}

char *__counted_by_or_null(8) get(int i) _Writes();
int flag_of_last_turn(int n) {
  int seen = 0, sum = 0;
  char *__bidi_indexable q = 0;
  for (int i = 0; i < n; i++) {
    char *__bidi_indexable p = get(i);
    if (seen)
      sum += p[0]; // expected-error {{cannot prove 'p[0]' is in bounds}}
    q = p + 0;
    seen = q != 0;
  }
  return sum + (q != 0);
}
int flag_of_this_turn(int n) {
  int sum = 0;
  char *__bidi_indexable q = 0;
  for (int i = 0; i < n; i++) {
    char *__bidi_indexable p = get(i);
    q = p + 0;
    int seen = q != 0;
    if (seen)
      sum += p[0];
  }
  return sum + (q != 0);
}
