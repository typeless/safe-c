// A test of an integer against 0 shows it not 0 on that edge, as a null test
// shows a pointer non-null: a signed char that is not 0 lets a pointer step
// past it toward the terminator.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare %s 2>&1 | FileCheck %s --check-prefix=COMPARE \
// RUN:   --implicit-check-not=lost --implicit-check-not=gained \
// RUN:   --implicit-check-not=unproven --implicit-check-not=error:

int use(int c);

int skip_to_end(const char *__null_terminated a) {
  while (*a)
    a++;
  return 0;
}

int after_a_test(const char *__null_terminated a) {
  if (*a) {
    const char *__null_terminated p = a + 1;
    return use(*p);
  }
  return 0;
}

int after_a_negated_test(const char *__null_terminated a) {
  if (!*a)
    return 0;
  const char *__null_terminated p = a + 1;
  return use(*p);
}

int after_an_equality(const char *__null_terminated a) {
  if (*a == 0)
    return 0;
  const char *__null_terminated p = a + 1;
  return use(*p);
}

int not_tested(const char *__null_terminated a) {
  // COMPARE: safe-c-core-not-zero.c:[[@LINE+1]]:39: error: Safe C cannot prove
  const char *__null_terminated p = a + 1;
  return use(*p);
}

int tested_then_moved(const char *__null_terminated a,
                      const char *__null_terminated b) {
  if (!*a)
    return 0;
  a = b;
  // COMPARE: safe-c-core-not-zero.c:[[@LINE+1]]:39: error: Safe C cannot prove
  const char *__null_terminated p = a + 1;
  return use(*p);
}
