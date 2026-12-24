// '_Post(return == 0 || _Terminated(s))' forwarded from a call that promises
// it: the 0 is there wherever the value returned is not 0, whether that value
// is the call's result, a comparison of it, or one a join gives with 0 on its
// other arms. A write after the call, a result that says the opposite, or an
// arm that gives another value leaves the check unproven.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-ownership=true -verify %s
// expected-note@* 0+ {{above stopped the ownership check}}

#define FORWARDS _Pre(n >= 1) _Post(return == 0 || _Terminated(s))

char *_Nullable __null_terminated get(char *__counted_by(n) s, int n) FORWARDS;
int rd(char *__counted_by(n) s, int n) FORWARDS;

int result(char *__counted_by(n) s, int n) FORWARDS { return rd(s, n); }

int compared(char *__counted_by(n) s, int n) FORWARDS {
  return get(s, n) != 0;
}

int positive(char *__counted_by(n) s, int n) FORWARDS { return rd(s, n) > 0; }

int after_and(int f, char *__counted_by(n) s, int n) FORWARDS {
  return f && rd(s, n);
}

int compared_after_and(int f, char *__counted_by(n) s, int n) FORWARDS {
  return f && get(s, n) != 0;
}

int conditional(int f, char *__counted_by(n) s, int n) FORWARDS {
  return f ? rd(s, n) : 0;
}

int local(int f, char *__counted_by(n) s, int n) FORWARDS {
  int r = 0;
  if (f)
    r = rd(s, n);
  return r;
}

int tested(int f, char *__counted_by(n) s, int n) FORWARDS {
  int k = f && rd(s, n);
  if (k)
    return 1;
  return 0;
}

int after_or(int f, char *__counted_by(n) s, int n) FORWARDS {
  return f || rd(s, n); // expected-error {{Safe C cannot prove '_Terminated(s)'}}
}

int one_on_other_arm(int f, char *__counted_by(n) s, int n) FORWARDS {
  return f ? rd(s, n) : 1; // expected-error {{Safe C cannot prove '_Terminated(s)'}}
}

int negated(int f, char *__counted_by(n) s, int n) FORWARDS {
  return f && !rd(s, n); // expected-error {{Safe C cannot prove '_Terminated(s)'}}
}

int written_after(int f, char *__counted_by(n) s, int n) FORWARDS {
  int r = 0;
  if (f) {
    r = rd(s, n);
    s[0] = 'x';
  }
  return r; // expected-error {{Safe C cannot prove '_Terminated(s)'}}
}

int other_buffer(int f, char *__counted_by(n) s, char *__counted_by(n) t,
                 int n) FORWARDS {
  return f ? rd(s, n) : rd(t, n); // expected-error {{Safe C cannot prove '_Terminated(s)'}}
}

int again_in_a_loop(char *__counted_by(n) s, int n) FORWARDS {
  int r = 0;
  for (int i = 0; i < 4; i++)
    r = rd(s, n);
  return r;
}

int stale_in_a_loop(char *__counted_by(n) s, int n) FORWARDS {
  int r = 0, last = 0;
  for (int i = 0; i < 4; i++) {
    last = r;
    r = rd(s, n);
  }
  return last; // expected-error {{Safe C cannot prove '_Terminated(s)'}}
}

_Noreturn void die(void);
char *__bidi_indexable below(char *__bidi_indexable p) _Post(_Terminated(return)) {
  char *start = __ptr_lower_bound(p);
  if (__ptr_upper_bound(p) - start < 1)
    die();
  start[0] = 0;
  if (p > start)
    return start;
  return p; // expected-error {{cannot prove}} expected-note 0+ {{}}
}

char *__bidi_indexable not_below(char *__bidi_indexable p) _Post(_Terminated(return)) {
  char *start = __ptr_lower_bound(p);
  if (__ptr_upper_bound(p) - start < 1)
    die();
  start[0] = 0;
  if (p != start)
    return start;
  return p;
}
