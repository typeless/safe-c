// An or-null counted field's count range is assumed under its pointer's term
// and holds where a null test shows that term non-null: the count is at least
// 0 and at most the largest object's elements, so its byte count does not
// wrap. On a null run the count is unconstrained.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h %s 2>&1 | FileCheck %s \
// RUN:   --check-prefix=COMPARE --implicit-check-not=error:

struct vec {
  __SIZE_TYPE__ cap;
  int *_Nullable __counted_by(cap) p;
};

struct svec {
  long len;
  int *_Nullable __counted_by(len) p;
};

void touch(void);

int get(struct vec *v, __SIZE_TYPE__ i) {
  if (!v->p || i >= v->cap)
    return 0;
  return v->p[i];
}

int get_cap_first(struct vec *v, __SIZE_TYPE__ i) {
  if (i >= v->cap || !v->p)
    return 0;
  return v->p[i];
}

int get_copy(struct vec *v, __SIZE_TYPE__ i) {
  int *_Nullable q = v->p;
  if (q == 0 || i >= v->cap)
    return 0;
  return q[i];
}

int get_tested_twice(struct vec *v, __SIZE_TYPE__ i) {
  int s = 0;
  int *_Nullable q = v->p;
  if (q)
    s = 1;
  if (!q || i >= v->cap)
    return s;
  return q[i];
}

int get_signed(struct svec *v, long i) {
  if (v->p == 0 || i < 0 || i >= v->len)
    return 0;
  return v->p[i];
}

int get_past(struct vec *v, __SIZE_TYPE__ i) {
  if (!v->p || i > v->cap)
    return 0;
  // COMPARE: safe-c-core-guarded-range.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  return v->p[i];
}

int get_after_call(struct vec *v, __SIZE_TYPE__ i) {
  if (!v->p || i >= v->cap)
    return 0;
  touch();
  // COMPARE: safe-c-core-guarded-range.c:[[#AFTER_CALL:@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  return v->p[i];
}

int get_cond(struct vec *v, __SIZE_TYPE__ i) {
  if (i >= v->cap)
    return 0;
  return v->p ? v->p[i] : 0;
}

int null_arm_signed(struct svec *v) {
  int a[4] = {0};
  if (v->p)
    return 0;
  if (v->len >= 0)
    return 0;
  // COMPARE: safe-c-core-guarded-range.c:[[@LINE+2]]:{{[0-9]+}}: error: array index 7 is past the end of the array
  // COMPARE: safe-c-core-guarded-range.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  return a[7];
}

int untested_signed(struct svec *v) {
  int a[4] = {0};
  if (v->len >= 0)
    return 0;
  // COMPARE: safe-c-core-guarded-range.c:[[@LINE+2]]:{{[0-9]+}}: error: array index 7 is past the end of the array
  // COMPARE: safe-c-core-guarded-range.c:[[@LINE+1]]:{{[0-9]+}}: error: Safe C cannot prove
  return a[7];
}
// COMPARE: safe-c-core-guarded-range.c:[[#AFTER_CALL]]:10: error: dereference of nullable pointer
