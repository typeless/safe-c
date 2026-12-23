// A _Post is checked at each place its function leaves: a return, with or
// without a value, and the end of the body.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

static void says(int n) _Post(0 <= n && n < 2) { // expected-note {{the function promises it here}}
  return; // expected-error {{Safe C cannot prove '0 <= n' at this return from 'says'}} expected-note {{return here only after a check that rules out '0 > n'}}
}
int believes(int n) {
  int a[2] = {0};
  says(n);
  return a[n];
}

static void ends(int n) _Post(n >= 1) {
} // expected-error {{'ends' can reach the end of its body without a return, where its _Post is not proven}}
static void one_branch(int n) _Post(n >= 1) {
  if (n >= 1)
    return;
} // expected-error {{'one_branch' can reach the end of its body without a return, where its _Post is not proven}}
static void both_hold(int n) _Pre(n >= 1) _Post(n >= 1) {
  if (n > 5)
    return;
}
static void loops(int n) _Post(n >= 1) {
  while (n < 1)
    ;
}
static void loops_short(int n) _Post(n >= 1) {
  while (n < 0)
    ;
} // expected-error {{'loops_short' can reach the end of its body without a return, where its _Post is not proven}}
static void never_ends(int n) _Post(n >= 1) {
  for (;;)
    ;
}
int main(void) _Post(return == 0) {}
static void written_in_unsafe(int n) _Post(n >= 1) { // expected-note {{the function promises it here}}
  __unsafe {
    n = 1;
  }
  return; // expected-error {{Safe C cannot prove 'n >= 1' at this return from 'written_in_unsafe'}} expected-note {{return here only after a check that rules out 'n < 1'}}
}

void use(int n) {
  ends(n);
  one_branch(n);
  loops(n);
  loops_short(n);
  never_ends(n);
  written_in_unsafe(n);
  if (n >= 1)
    both_hold(n);
}
