// A value a join names is compared with what each arm's value is compared with,
// so a loop keeps the bound its test at the end states.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

typedef unsigned char u8;
int more(int *b);

int last(const u8 *__counted_by(79) t, int *b) {
  int k = 1, z = 0;
  do {
    int r = more(b) & 255;
    if (r) {
      k += (r >> 4) & 15;
      z += t[k++];
    } else {
      k += 16;
    }
  } while (k < 64);
  return z;
}

int short_table(const u8 *__counted_by(78) t, int *b) {
  int k = 1, z = 0;
  do {
    int r = more(b) & 255;
    if (r) {
      k += (r >> 4) & 15;
      z += t[k++]; // expected-error {{cannot prove}} expected-note 0+{{}}
    } else {
      k += 16;
    }
  } while (k < 64);
  return z;
}
