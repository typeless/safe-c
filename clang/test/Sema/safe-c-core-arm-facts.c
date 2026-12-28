// What each arm shows with two facts holds after the join: a value a step
// raises to at most a constant is below an end above that constant.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

void need(int m, int e) _Pre(m < e); // expected-note 0+{{'_Pre' is here}}

void stepped(int m, int e) {
  if (e < 3 || m >= e)
    return;
  if (m < 2)
    ++m;
  need(m, e);
}

void chosen(int m, int e, int c, int j) {
  if (e < 3 || m >= e || j >= 2)
    return;
  int k = m;
  if (c)
    k = j + 1;
  need(k, e);
}

void far(int m, int e) {
  if (e < 2 || m >= e)
    return;
  if (m < 2)
    ++m;
  need(m, e); // expected-error {{cannot prove 'm < e'}} expected-note {{check it before the call}}
}

void other(int m, int e, int c, int j) {
  if (e < 3 || m >= e || j >= 3)
    return;
  int k = m;
  if (c)
    k = j + 1;
  need(k, e); // expected-error {{cannot prove 'k < e'}} expected-note {{check it before the call}}
}
