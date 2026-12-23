// In a function whose bounds are proven, a null test is also dropped by the
// writes no call or '=' shows: a store through a block-scope 'extern' name of
// the same global, an atomic operation, and the handler of 'cleanup'.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -mllvm -safe-c-ownership=false \
// RUN:   -verify-ignore-unexpected=note -verify %s

struct state { char *_Nullable name; char *_Nullable other; int n; };
_Thread_local struct state current;
_Thread_local char *_Nullable word;
_Atomic(int) count;
_Atomic(char *_Nullable) slot;

char redeclared_field(void) {
  if (!current.name)
    return 0;
  {
    extern _Thread_local struct state current;
    current.name = 0;
  }
  return *current.name; // expected-error {{dereference of nullable pointer}}
}

char redeclared_whole(struct state s) {
  if (!current.name)
    return 0;
  {
    extern _Thread_local struct state current;
    current = s;
  }
  return *current.name; // expected-error {{dereference of nullable pointer}}
}

char redeclared_pointer(void) {
  if (!word)
    return 0;
  {
    int word = 1;
    (void)word;
    {
      extern _Thread_local char *_Nullable word;
      word = 0;
    }
  }
  return *word; // expected-error {{dereference of nullable pointer}}
}

char redeclared_chain(void) {
  extern _Thread_local char *_Nullable word;
  if (!word)
    return 0;
  return *word;
}

char exchange(struct state *s, char *_Nullable x) {
  if (!s->name)
    return 0;
  __c11_atomic_compare_exchange_strong(&slot, &s->name, x, 5, 5);
  return *s->name; // expected-error {{dereference of nullable pointer}}
}

char exchange_operand(struct state *s, char *_Nullable x) {
  if (s->name && !__c11_atomic_compare_exchange_strong(&slot, &s->name, x, 5, 5))
    return *s->name; // expected-error {{dereference of nullable pointer}}
  return 0;
}

char counted(struct state *s) {
  if (!s->name)
    return 0;
  __c11_atomic_fetch_add(&count, 1, 5);
  return *s->name;
}

char counted_operand(struct state *s) {
  if (__builtin_expect(s->name && __c11_atomic_fetch_add(&count, 1, 5), 1))
    return *s->name;
  return 0;
}

char loaded(struct state *s) {
  if (!s->name)
    return 0;
  char *_Nullable p = __c11_atomic_load(&slot, 5);
  return p ? *s->name : 0;
}

static void leave(int *depth) { current.name = 0; *depth = 0; }
static void nothing(int *depth) _Writes() { (void)depth; }

char cleaned(void) {
  if (!current.name)
    return 0;
  {
    int depth __attribute__((cleanup(leave))) = 1;
    current.n += depth;
  }
  return *current.name; // expected-error {{dereference of nullable pointer}}
}

char cleaned_nothing(void) {
  if (!current.name)
    return 0;
  {
    int depth __attribute__((cleanup(nothing))) = 1;
    (void)depth;
  }
  return *current.name;
}

char cleaned_by_jump(int n) {
  if (!current.name)
    return 0;
  while (n--) {
    int depth __attribute__((cleanup(leave))) = 1;
    if (n == depth)
      break;
  }
  return *current.name; // expected-error {{dereference of nullable pointer}}
}
