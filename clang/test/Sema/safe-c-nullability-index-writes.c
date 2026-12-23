// A test of 't->a[i].name' says nothing about another element: it is dropped
// by a write of 'i', by its name or through a pointer, also when the write is a
// later operand of the '&&' that made the test. A write in __unsafe code
// through a pointer may change any tested field, whatever the pointer's type.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify-ignore-unexpected=note -verify %s
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify-ignore-unexpected=note -verify=default %s

struct s { const char *_Nullable name; int n; } _View;
struct arr { struct s a[4]; } _View;
int bump(int *i) _Writes(i);

char increment(struct arr *t, int i, int k) {
  if (i < 0 || i > 2)
    return 0;
  if (!(t->a[i].name && i++ < k))
    return 0;
  // expected-error@+2 {{dereference of nullable pointer}}
  // default-error@+1 {{dereference of nullable pointer}}
  return *t->a[i].name;
}

char assign(struct arr *t, int i) {
  if (i < 0 || i > 2)
    return 0;
  if (!(t->a[i].name && (i = 1, 1)))
    return 0;
  // expected-error@+2 {{dereference of nullable pointer}}
  // default-error@+1 {{dereference of nullable pointer}}
  return *t->a[i].name;
}

char other_variable(struct arr *t, int i, int k) {
  if (i < 0 || i > 2)
    return 0;
  if (!(t->a[i].name && k++ < 3))
    return 0;
  return *t->a[i].name;
}

char call(struct arr *t) {
  int i = 0;
  if (!(t->a[i].name && bump(&i)))
    return 0;
  if (i < 0 || i > 3)
    return 0;
  // expected-error@+3 {{cannot prove '0 <= i && i < 4'}}
  // expected-error@+2 {{dereference of nullable pointer}}
  // default-error@+1 {{dereference of nullable pointer}}
  return *t->a[i].name;
}

char store_through(struct arr *t) {
  int i = 0;
  int *p = &i;
  if (!(t->a[i].name && (*p = 1)))
    return 0;
  if (i < 0 || i > 3)
    return 0;
  // expected-error@+3 {{cannot prove '0 <= i && i < 4'}}
  // expected-error@+2 {{dereference of nullable pointer}}
  // default-error@+1 {{dereference of nullable pointer}}
  return *t->a[i].name;
}

char increment_through(struct arr *t) {
  int i = 0;
  int *p = &i;
  if (!(t->a[i].name && (*p)++ < 9))
    return 0;
  if (i < 0 || i > 3)
    return 0;
  // expected-error@+3 {{cannot prove '0 <= i && i < 4'}}
  // expected-error@+2 {{dereference of nullable pointer}}
  // default-error@+1 {{dereference of nullable pointer}}
  return *t->a[i].name;
}

char local_array(void) {
  struct arr t = {0};
  t.a[0].name = "x";
  int i = 0;
  if (!(t.a[i].name && bump(&i)))
    return 0;
  if (i < 0 || i > 3)
    return 0;
  // expected-error@+3 {{cannot prove '0 <= i && i < 4'}}
  // expected-error@+2 {{dereference of nullable pointer}}
  // default-error@+1 {{dereference of nullable pointer}}
  return *t.a[i].name;
}

char call_after(struct arr *t) {
  int i = 0;
  if (!(t->a[i].name))
    return 0;
  bump(&i);
  if (i < 0 || i > 3)
    return 0;
  // expected-error@+3 {{cannot prove '0 <= i && i < 4'}}
  // expected-error@+2 {{dereference of nullable pointer}}
  // default-error@+1 {{dereference of nullable pointer}}
  return *t->a[i].name;
}

char unsafe_builtin(struct s *x) {
  if (!(x->name))
    return 0;
  __unsafe {
    __builtin_memset(__unsafe_forge_bidi_indexable(char *, x, sizeof *x), 0,
                     sizeof *x);
  }
  // expected-error@+1 {{dereference of nullable pointer}}
  return *x->name;
}

char unsafe_store(struct s *x) {
  if (!(x->name))
    return 0;
  __unsafe {
    *__unsafe_forge_single(long *, x) = 0;
  }
  // expected-error@+1 {{dereference of nullable pointer}}
  return *x->name;
}

char unsafe_named(struct s *x, int k) {
  if (!(x->name))
    return 0;
  __unsafe {
    k = 0;
  }
  return *x->name;
}
