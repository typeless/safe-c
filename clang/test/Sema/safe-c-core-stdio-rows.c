// A call of a stdio function the libc types file gives _Writes writes only
// the stream and the buffer it names, so a field an invariant names stays
// across it: a handler the library runs inside the call (a printf handler, a
// funopen stream) keeps the program's invariants.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -isystem %resource_dir/safe-c-libc -isystem %S/Inputs/safe-c-core-stdio \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=error:

#include <stdio.h>

struct span {
  size_t len;
  size_t cap;
} _Invariant(len <= cap);

int after_snprintf(struct span *s, char *__counted_by(n) b, size_t n,
                   int *__counted_by(4) small) {
  if (s->len >= 4)
    return 0;
  snprintf(b, n, "%d", 1);
  return small[s->len];
}

int after_fwrite(struct span *s, FILE *f, const char *__counted_by(n) b,
                 size_t n, int *__counted_by(4) small) {
  if (s->len >= 4)
    return 0;
  fwrite(b, 1, n, f);
  return small[s->len];
}

int after_fread(struct span *s, FILE *f, char *__counted_by(n) b, size_t n,
                int *__counted_by(4) small) {
  if (s->len >= 4)
    return 0;
  fread(b, 1, n, f);
  return small[s->len];
}

int after_fputs(struct span *s, FILE *f, int *__counted_by(4) small) {
  if (s->len >= 4)
    return 0;
  fputs("x", f);
  fputc('y', f);
  putc('z', f);
  fflush(f);
  return small[s->len];
}

int after_fclose(struct span *s, FILE *f, int *__counted_by(4) small) {
  if (s->len >= 4)
    return 0;
  fclose(f);
  return small[s->len];
}

int after_printf(struct span *s, int *__counted_by(4) small) {
  if (s->len >= 4)
    return 0;
  printf("x");
  return small[s->len];
}
// COMPARE: [[@LINE-2]]:10: error: Safe C cannot prove

int read_last(FILE *f) {
  char buf[8];
  size_t got = fread(buf, 1, 8, f);
  if (got == 0)
    return -1;
  return buf[got - 1];
}

int wrote_last(FILE *f, const char *__counted_by(8) b) {
  int seen[8] = {0};
  size_t put = fwrite(b, 1, 8, f);
  if (put == 0)
    return -1;
  return seen[put - 1];
}

FILE *_Nullable over_span(struct span *s) {
  return fmemopen(s, sizeof *s, "w");
}
// COMPARE: [[@LINE-2]]:19: error: reading bytes into 'struct span'

_Thread_local size_t shared_index;

int through_global(void) {
  FILE *_Nullable f = fmemopen(&shared_index, sizeof shared_index, "w");
  if (!f)
    return 0;
  if (shared_index >= 4)
    return 0;
  fputc(0x7f, f);
  fflush(f);
  int small[4] = {0};
  return small[shared_index];
}
// COMPARE: [[@LINE-2]]:10: error: Safe C cannot prove

struct plain {
  size_t i;
  int pad;
};

int through_plain(struct plain *b) {
  FILE *_Nullable f = fmemopen(b, sizeof *b, "w");
  if (!f)
    return 0;
  if (b->i >= 4)
    return 0;
  fputs("zzzzzzzz", f);
  fclose(f);
  int small[4] = {0};
  return small[b->i];
}
// COMPARE: [[@LINE-2]]:10: error: Safe C cannot prove

int through_local(void) {
  size_t j = 0;
  FILE *_Nullable f = fmemopen(&j, sizeof j, "w");
  if (!f)
    return 0;
  if (j >= 4)
    return 0;
  fputc(0x7f, f);
  fflush((FILE *)0);
  int small[4] = {0};
  return small[j];
}
// COMPARE: [[@LINE-2]]:10: error: Safe C cannot prove
