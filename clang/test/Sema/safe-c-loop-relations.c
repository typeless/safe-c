// A condition over several variables that a contract states holds where the ways
// into a block meet, when each of them proves it. A failed proof is not kept.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

int more(void) _Writes();

struct window {
  unsigned half, size, at, look;
} _Invariant(size == 2 * half && half <= 32768 && 512 <= half && at + look <= size);

void slide(struct window *w) _Post(w->at + 262 <= w->size);
void slide(struct window *w) {
  unsigned half = w->half;
  if (w->at >= half + (half - 262))
    w->at -= half;
  more();
}
void slide_less(struct window *w) _Post(w->at + 262 <= w->size);
void slide_less(struct window *w) {
  unsigned half = w->half;
  if (w->at >= half + (half - 260))
    w->at -= half;
  more();
} // expected-error {{'slide_less' can reach the end of its body without a return, where its _Post is not proven}}

int drain(int left) _Pre(left <= 32);
int drain(int left) {
  unsigned char header[4] = {0};
  int k = 0;
  while (left > 0) {
    _Invariant(0 <= k && 8 * k + left <= 32);
    header[k++] = 1;
    left -= 8;
  }
  return header[0];
}
int drain_more(int left) _Pre(left <= 40);
int drain_more(int left) {
  unsigned char header[4] = {0};
  int k = 0;
  while (left > 0) {
    _Invariant(0 <= k && 8 * k + left <= 40);
    header[k++] = 1; // expected-error {{cannot prove}} expected-note {{check it first}}
    left -= 8;
  }
  return header[0];
}
int drain_less(int left) _Pre(left <= 32);
int drain_less(int left) {
  unsigned char header[4] = {0};
  int k = 0;
  while (left > 0) {
    _Invariant(0 <= k && 8 * k + left <= 32); // expected-error {{cannot prove '8 * k + left <= 32'}}
    header[k++] = 1;
    left -= 7;
  }
  return header[0];
}
