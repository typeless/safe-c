// _Writes names a global object with '&', or what a global pointer points to
// by the pointer's name, and a body may store only there.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -mllvm -safe-c-ownership=true -verify %s
// expected-note@* 0+ {{above stopped the ownership check}}

typedef __SIZE_TYPE__ size_t;
struct pair { int a, b; };
struct state {
  struct pair inner;
  int slots[4];
  char *_Nullable name;
};
union either { int n; char *_Nullable p; };
_Thread_local int count, other;
_Thread_local struct state gs;
_Thread_local char buf[8];
_Thread_local union either gu;
extern _Thread_local struct pair *gp;
extern _Thread_local char *_Nullable label;

// The body stores within what it names.
void scalar(void) _Writes(&count) {
  count = 1;
  count++;
  count += 2;
}
void field(void) _Writes(&gs.inner) {
  gs.inner.a = 1;
  gs.inner = (struct pair){1, 2};
}
void whole(int i) _Writes(&gs) {
  gs.inner.b = 1;
  gs.name = 0;
  if (i >= 0 && i < 4)
    gs.slots[i] = 1;
}
void member_array(void) _Writes(&gs.slots) { gs.slots[1] = 1; }
void array(void) _Writes(buf) { buf[1] = 'x'; }
void array_address(void) _Writes(&buf) { buf[1] = 'x'; }
void through(void) _Writes(gp) {
  gp->a = 1;
  *gp = (struct pair){1, 2};
}
void union_whole(void) _Writes(&gu) { gu.n = 1; }
void both(struct state *s) _Writes(s, &count) {
  s->inner.a = 1;
  s->slots[1] = 2;
  count = 1;
}
void set(int *p) _Writes(p) { *p = 1; }
void put(char *__counted_by(n) p, int n) _Writes(p);
void calls(void) _Writes(&count, buf, &gs) {
  scalar();
  field();
  set(&count);
  set(&gs.inner.a);
  put(buf, 8);
}

void clear_slots(int *__counted_by(n) p, int n) _Writes(p);
void array_fields(void) _Writes(&gs) {
  clear_slots(gs.slots, 4);
  clear_slots(gs.slots + 1, 2);
  __builtin_memset(gs.slots, 0, sizeof gs.slots);
}
void array_field_of(struct state *s) _Writes(s) { clear_slots(s->slots, 4); }
void optional(int *_Nullable p) _Writes(p);
void passes_null(void) _Writes(&count) {
  optional(0);
  count = 1;
}
void through_type(void (*f)(int *p) _Writes(p)) _Writes(&count) { f(&count); }

// It stores nowhere else.
void array_unlisted(void) _Writes(&gs.inner) {
  clear_slots(gs.slots, 4); // expected-error {{'array_unlisted' may store through memory its _Writes does not list}}
}
void type_unlisted(void (*f)(int *p) _Writes(p)) _Writes(&count) {
  f(&other); // expected-error {{'type_unlisted' may store through memory its _Writes does not list}}
}
void type_unknown(void (*f)(void)) _Writes(&count) {
  f(); // expected-error {{'type_unknown' may store through memory its _Writes does not list}}
}
// A store in __unsafe code is the author's promise; the code around it is
// checked all the same.
void after_unsafe(int *p, struct state *s) _Writes(p) {
  int *l = p;
  __unsafe { *l = 1; }
  s->name = 0; // expected-error {{'after_unsafe' may store through memory its _Writes does not list}}
}
void only_unsafe(int *p) _Writes(p) {
  int *l = p;
  __unsafe { *l = 1; }
}
void unlisted(void) _Writes(&count) {
  other = 1; // expected-error {{'unlisted' may store through memory its _Writes does not list}}
}
void nothing(void) _Writes() {
  count = 1; // expected-error {{'nothing' may store through memory its _Writes does not list}}
}
void sibling(void) _Writes(&gs.inner.a) {
  gs.inner.b = 1; // expected-error {{'sibling' may store through memory its _Writes does not list}}
}
void container(void) _Writes(&gs.inner.a) {
  gs.inner = (struct pair){1, 2}; // expected-error {{'container' may store through memory its _Writes does not list}}
}
void pointer_itself(void) _Writes(label) {
  label = 0; // expected-error {{'pointer_itself' may store through memory its _Writes does not list}}
}
void pointee(void) _Writes(&gp) {
  gp->a = 1; // expected-error {{'pointee' may store through memory its _Writes does not list}}
}
void calls_unlisted(void) _Writes(&other) {
  scalar(); // expected-error {{'calls_unlisted' may store through memory its _Writes does not list}}
}
void calls_container(void) _Writes(&gs.inner.a) {
  field(); // expected-error {{'calls_container' may store through memory its _Writes does not list}}
}
void passes_unlisted(void) _Writes(&count) {
  set(&other); // expected-error {{'passes_unlisted' may store through memory its _Writes does not list}}
}
void repoint(void) _Writes(&label);
void repoints(void) _Writes(&label, label) {
  repoint(); // expected-error {{'repoints' may store through memory its _Writes does not list}}
}
void own_static(void) _Writes(&count) {
  static _Thread_local int count;
  count = 1; // expected-error {{'own_static' may store through memory its _Writes does not list}}
}

// What it may not name.
void value(void) _Writes(count); // expected-error {{_Writes takes a pointer: a parameter, a global pointer or array, or '&' of a global variable or its field}}
void union_member(void) _Writes(&gu.n); // expected-error {{_Writes takes a pointer}}
void element(void) _Writes(&buf[1]); // expected-error {{_Writes takes a pointer}}
void behind(void) _Writes(&gp->a); // expected-error {{_Writes takes a pointer}}
void parameter(int n) _Writes(&n); // expected-error {{_Writes takes a pointer}}
void zeros(void) _WritesZero(&count); // expected-error {{_WritesZero takes pointer parameters}}

// A call ends the facts on what it may write, and keeps the others.
struct item { char *_Nullable name; int n; };
void set_label(void) _Writes(&label);
void set_name(char *_Nullable *_Nonnull p) _Writes(p);
char kept(struct item *it) {
  if (!it->name)
    return 0;
  scalar();
  return *it->name;
}
char kept_other_struct(struct item *it) {
  if (!it->name)
    return 0;
  whole(0);
  return *it->name;
}
char ended(struct item *it) {
  if (!it->name)
    return 0;
  set_name(&label);
  return *it->name; // expected-error {{dereference of nullable pointer}} expected-note {{}}
}
char ended_pointer(struct item *it) {
  if (!it->name)
    return 0;
  set_label();
  return *it->name; // expected-error {{dereference of nullable pointer}} expected-note {{}}
}
char ended_label(void) {
  if (!label)
    return 0;
  set_label();
  return *label; // expected-error {{dereference of nullable pointer}} expected-note {{}}
}
char kept_label(void) {
  if (!label)
    return 0;
  scalar();
  return *label;
}
int ended_index(const int *__counted_by(4) a) {
  if (count < 0 || count >= 4)
    return 0;
  scalar();
  return a[count]; // expected-error {{cannot prove '0 <= count && count < 4'}} expected-note {{}}
}

// A write of a field that an invariant names is a write of its struct: 'r' may
// point to 'gr'.
struct ring { int pos; int buf[64]; } _Invariant(0 <= pos && pos < 64);
_Thread_local struct ring gr;
void move(void) _Writes(&gr.pos) { gr.pos = 5; }
int moved(struct ring *r, const int *__counted_by(4) a) {
  if (r->pos >= 4)
    return 0;
  move();
  return a[r->pos]; // expected-error {{cannot prove 'r->pos < 4'}} expected-note {{}}
}
int unmoved(struct ring *r, const int *__counted_by(4) a) {
  if (r->pos >= 4)
    return 0;
  scalar();
  return a[r->pos];
}

void merged(void) _Writes(&gs.inner);
void merged(void) _Writes(&gs.inner);
void differs(void) _Writes(&gs.inner); // expected-note {{previous declaration is here}}
void differs(void) _Writes(&gs.slots); // expected-error {{conflicting types for 'differs'}}
