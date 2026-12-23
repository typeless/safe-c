// A break or a continue in the head of a loop or a switch leaves the enclosing
// loop, so what follows that loop is checked with the state of the jump.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

int while_condition(int k) {
  int x[2] = {1, 2};
  for (;;) {
    while (({ if (k) break; k; }))
      k = 0;
    k = 0;
  }
  return x[k]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
int for_init(int k) {
  int x[2] = {1, 2};
  for (;;) {
    for ((void)({ if (k) break; k; });;)
      k = 0;
  }
  return x[k]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
int for_condition(int k) {
  int x[2] = {1, 2};
  for (;;) {
    for (; ({ if (k) break; k; });)
      k = 0;
    k = 0;
  }
  return x[k]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
int for_increment(int k) {
  int x[2] = {1, 2};
  for (;;) {
    for (;; (void)({ if (k) break; k; }))
      k++;
  }
  return x[k]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
int do_condition(int k) {
  int x[2] = {1, 2};
  for (;;) {
    do
      k++;
    while (({ if (k) break; k; }));
    k = 0;
  }
  return x[k]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
int switch_condition(int k) {
  int x[2] = {1, 2};
  for (;;) {
    switch (({ if (k) break; k; })) {
    default:
      k = 5;
    }
    k = 0;
  }
  return x[k]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}
int switch_body(int k) {
  int x[2] = {1, 2};
  for (;;) {
    switch (k) {
    default:
      if (k)
        break;
    }
    k = 0;
    return x[k];
  }
}
int for_body(int k) {
  int x[2] = {1, 2};
  for (;; k++) {
    if (k)
      break;
  }
  return x[k]; // expected-error {{Safe C cannot prove}} expected-note {{}}
}

int skips_invariant(int n) {
  int a[8] = {0};
  int i = 0;
  while (i < 4) {
    for (; ({ if (n == 7) { i = 100; continue; } 0; });) { // expected-error {{this 'continue' skips it}}
    }
    _Invariant(i <= 3); // expected-note 0+ {{}}
    a[i] = 1;
    i++;
  }
  return a[0];
}
int keeps_invariant(int n) {
  int a[8] = {0};
  int i = 0;
  while (i < 4) {
    while (n > 0) {
      n--;
      continue;
    }
    _Invariant(i <= 3);
    a[i] = 1;
    i++;
  }
  return a[0];
}
