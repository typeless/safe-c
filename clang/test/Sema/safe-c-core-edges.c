// A function's proof is checked apart from the search that found it: each edge's
// state implies the state of the block it enters. With a join that keeps one
// arm's state, a function whose arms differ proves nothing, and one with no
// join proves what it did.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify=right %s
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -mllvm -safe-c-bounds-join=false \
// RUN:   -verify=wrong %s

// right-no-diagnostics

int one_path(int *__counted_by(4) a) { return a[3]; }

int arms_differ(int *__counted_by(4) a, int c) {
  int i = 1;
  if (c)
    i = 2;
  return a[i]; // wrong-error {{Safe C cannot prove}} wrong-note {{}}
}

int loop(int *__counted_by(4) a) {
  int s = 0;
  for (int i = 0; i < 4; i++)
    s += a[i] & 1; // wrong-error {{Safe C cannot prove}} wrong-note {{}}
  return s;
}

int pointers_differ(int *__counted_by(4) a, int *__counted_by(8) b, int c) {
  int *__indexable p = b; // wrong-error {{Safe C cannot prove}}
  if (c)
    p = a; // wrong-error {{Safe C cannot prove}}
  return p[3]; // wrong-error {{Safe C cannot prove}} wrong-note {{}}
}
