// The states of a loop settle where two facts each give the other again with a
// greater bound (the index's and the count's, on the paths where `ok` is 0): a
// function whose states do not settle gets no check proven.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare -mllvm -safe-c-ownership=false %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

int flags(const char *__null_terminated s);
int *_Nullable opened(const char *__null_terminated s);
int ready(void);
struct spans { long len; };
struct options { int separator; };
int read_lines(struct spans *lines);
int main(int argc, const char *__null_terminated *__counted_by(argc) argv) {
  struct options o = {0};
  int i = 1;
  // CHECK: error: Safe C cannot prove 'i >= 0' for 'argv[i]'
  for (; i < argc && flags(argv[i]); i++) {
    // CHECK: error: Safe C cannot prove '0 <= ++i && ++i < argc' for 'argv[++i]'
    o.separator = *argv[++i];
  }
  struct spans lines = {0};
  int ok = 1;
  if (i == argc)
    ok = read_lines(&lines);
  for (; ok && i < argc; i++) {
    // CHECK: error: Safe C cannot prove 'i >= 0' for 'argv[i]'
    int *_Nullable f = opened(argv[i]);
    if (!f)
      break;
    ok = read_lines(&lines);
  }
  return ok;
}
