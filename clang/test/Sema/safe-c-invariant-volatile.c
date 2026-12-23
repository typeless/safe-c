// A struct that holds an _Invariant read whole out of volatile memory: its
// fields can change there without the check, so the copy would carry values
// no write checked. Safe C refuses the copy; a field read stays allowed.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

struct ring {
  int pos;
  int len;
} _Invariant(pos < 64 && len <= 64);

struct outer {
  struct ring r;
  int tag;
};

int init_copy(volatile struct ring *v) {
  struct ring c = *v; // expected-error {{this copies 'struct ring', which holds an invariant, out of volatile memory}}
  return c.pos;
}

void assign_copy(volatile struct ring *v, struct ring *a) {
  *a = *v; // expected-error {{this copies 'struct ring', which holds an invariant, out of volatile memory}}
}

struct ring return_copy(volatile struct ring *v) {
  return *v; // expected-error {{this copies 'struct ring', which holds an invariant, out of volatile memory}}
}

int take_ring(struct ring r);

int argument_copy(volatile struct ring *v) {
  return take_ring(*v); // expected-error {{this copies 'struct ring', which holds an invariant, out of volatile memory}}
}

int nested_copy(volatile struct outer *v) {
  struct outer o = *v; // expected-error {{this copies 'struct outer', which holds an invariant, out of volatile memory}}
  return o.tag;
}

int field_read(volatile struct ring *v) { return v->pos; }

int plain_copy(struct ring *v) {
  struct ring c = *v;
  return c.len;
}
