// A builtin that does not evaluate its argument changes nothing and proves
// nothing, and __builtin_constant_p may be 1 after optimization.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s
// RUN: %clang_cc1 -emit-llvm -o /dev/null -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -DGOOD %s

_Noreturn void stop(void);

#ifndef GOOD
int constant_branch(const int *__counted_by(n) p, int n, int i) {
  if (__builtin_constant_p(i))
    return p[i]; // expected-error {{Safe C cannot prove '0 <= i && i < n' for 'p[i]'}} expected-note 0+ {{}}
  return 0;
}
int constant_arm(const int *__counted_by(n) p, int n, int i) {
  return __builtin_constant_p(i) ? p[i] : 0; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
int constant_index(const int *__counted_by(1) p, int i) {
  return p[__builtin_constant_p(i) * 5]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
int constant_saved(const int *__counted_by(1) p, int i) {
  const int c = __builtin_constant_p(i);
  return p[c]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
int write_constant(const int *__counted_by(4) p, int i) {
  (void)__builtin_constant_p(i = 0);
  return p[i]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
int write_size(const int *__counted_by(4) p, int i) {
  (void)__builtin_object_size((i = 0, "x"), 0); // expected-warning 0+ {{}}
  return p[i]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
int write_class(const int *__counted_by(4) p, int i) {
  (void)__builtin_classify_type(i = 0);
  return p[i]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
int stops(const int *__counted_by(4) p, int i) {
  (void)__builtin_constant_p((stop(), 0));
  return p[i]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
void returns(void) __attribute__((analyzer_noreturn));
int not_noreturn(const int *__counted_by(4) p, int i) {
  returns();
  return p[i]; // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
int inside(const int *__counted_by(4) p, int i) {
  return __builtin_constant_p(p[i]); // expected-error {{Safe C cannot prove}} expected-note 0+ {{}}
}
#else
int inside_checked(const int *__counted_by(4) p, int i, int k) {
  if (i < 0 || i >= 4)
    return 0;
  return __builtin_constant_p(p[i]) + __builtin_constant_p(k ? p[i] : 0) +
         __builtin_constant_p(k && p[i]);
}
int size(const int *__counted_by(4) p) {
  return p[__builtin_constant_p(4)] + (int)__builtin_object_size(&p[1], 0);
}
#endif
