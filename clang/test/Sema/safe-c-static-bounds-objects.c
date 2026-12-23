// Static bounds, what a call or a store can reach: each local pointer carries
// the locals it may point into, a call writes what its non-const pointer
// arguments point into (only what its _Writes lists, when it has one), and
// 'restrict' is checked at each call. With ownership checks off, a callee may
// keep any argument, so a later call may write it.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -mllvm -safe-c-ownership=true -verify=both,own %s
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs \
// RUN:   -verify=both,noown %s
// both-note@* 0+ {{above stopped the ownership check}}

typedef __SIZE_TYPE__ size_t;
#include <safe-c-static-bounds-libc.h>
int take_string(const char *s _Noescape);
int peek(const char *s _Noescape);
int more(void);
void fill(char *__counted_by(n) b, size_t n);
void put(char *__counted_by(n) b, size_t n) _Writes(b);

// A local array that a call does not receive keeps its terminator.
size_t refill(char *__counted_by(size) dest _Noescape, size_t size)
    _Pre(size >= 1) _Post(_Terminated(dest));
int confined_across_calls(void) {
  char name[8] = "";
  int r = 0;
  while (more()) {
    r += take_string(name);
    if (r > 3)
      refill(name, sizeof name);
  }
  return r;
}
int kept_by_callee(void) {
  char name[8] = "";
  peek(name);
  more();
  return take_string(name);
}

// A call writes what its non-const arguments point into.
int written_by_call(void) {
  char name[8] = "";
  fill(name, sizeof name);
  return take_string(name); // both-error {{Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time}}
}

// _Writes() and _WritesZero(p): a pointer into the buffer keeps its
// terminator across the call; a writer of another buffer leaves it too.
static char *__bidi_indexable find(char *__bidi_indexable s)
    _Pre(_Terminated(s)) _Post(_Terminated(return)) _Writes() {
  while (*s && *s != '=')
    s++;
  return s;
}
static void clear(char *__counted_by(n) b, size_t n) _WritesZero(b) {
  if (n > 0)
    b[0] = '\0';
}
int frame_kept(void) {
  char line[16] = "a=b", other[8] = "";
  char *v = find(line);
  v = find(v);
  clear(line, sizeof line);
  put(other, sizeof other);
  return take_string(v); // noown-error {{Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time}}
}
int frame_written(void) {
  char line[16] = "a=b";
  char *v = find(line);
  put(line, sizeof line);
  return take_string(v); // both-error {{Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time}}
}

// _Writes is checked where the function is defined.
static void writes_other(char *__counted_by(n) a, char *__counted_by(n) b,
                         size_t n) _Writes(a) {
  if (n > 0)
    b[0] = 'x'; // both-error {{'writes_other' may store through memory its _Writes does not list}}
}
static void writes_x(char *__counted_by(n) b, size_t n) _WritesZero(b) { // both-error {{'writes_x' stores a value other than 0 through 'b', which _WritesZero lists}}
  if (n > 0)
    b[0] = 'x';
}
struct box {
  char *__counted_by(n) p;
  size_t n;
};
char global_buf[8];
static void writes_copy(char *__counted_by(n) a, char *__counted_by(n) b,
                        size_t n) _Writes(a) {
  char *__bidi_indexable q = b;
  if (n > 0)
    *q = 'x'; // both-error {{'writes_copy' may store through memory its _Writes does not list}}
}
static void writes_loaded(char *__counted_by(n) a, struct box *s, size_t n)
    _Writes(a) {
  if (s->n > 0)
    s->p[0] = 'x'; // both-error {{'writes_loaded' may store through memory its _Writes does not list}}
}
static void writes_global(char *__counted_by(n) a, size_t n) _Writes(a) {
  global_buf[0] = 'x'; // both-error {{'writes_global' may store through memory its _Writes does not list}}
}
static void calls_pointer(char *__counted_by(n) a, char *__counted_by(n) b,
                          size_t n, void (*f)(char *__counted_by(n) b, size_t n))
    _Writes(a) {
  f(b, n); // both-error {{'calls_pointer' may store through memory its _Writes does not list}}
}
static void calls_unlisted(char *__counted_by(n) a, char *__counted_by(n) b,
                           size_t n) _Writes(a) {
  fill(b, n); // both-error {{'calls_unlisted' may store through memory its _Writes does not list}}
}
static void bumps_zero(char *__counted_by(n) b, size_t n) _WritesZero(b) { // both-error {{'bumps_zero' stores a value other than 0 through 'b', which _WritesZero lists}}
  if (n > 0)
    ++*b;
}
static void sets_zero(char *__counted_by(n) b, size_t n) _WritesZero(b) { // both-error {{'sets_zero' stores a value other than 0 through 'b', which _WritesZero lists}}
  memset(b, 1, n);
}
static void clears(char *__counted_by(n) b, size_t n) _WritesZero(b) {
  memset(b, 0, n);
  __builtin_memset(b, 0, n);
}
static void fills(char *__counted_by(n) b, size_t n) _Writes(b) {
  memset(b, 1, n);
  __builtin_memset(b, 1, n);
}
static void copies_nothing(char *__counted_by(n) b, size_t n) _Writes() {
  if (n > 0)
    memcpy(b, "x", 1); // both-error {{'copies_nothing' may store through memory its _Writes does not list}}
}
static void builtin_copies_nothing(char *__counted_by(n) b, size_t n)
    _Writes() {
  if (n > 0)
    __builtin_memcpy(b, "x", 1); // both-error {{'builtin_copies_nothing' may store through memory its _Writes does not list}}
}
static void builtin_sets_nothing(char *__counted_by(n) b, size_t n)
    _Writes() {
  __builtin_memset(b, 0, n); // both-error {{'builtin_sets_nothing' may store through memory its _Writes does not list}}
}

// _Writes names a global the way it names a parameter: a call through one
// is listed only where the caller's _Writes names the same global.
struct sink {
  char *__counted_by(n) p;
  size_t n;
};
extern struct sink *out;
extern int out_count;
void emit(int c) _Writes(out);
void drain(struct sink *s) _Writes(s);
void emit_zero(void) _WritesZero(out); // both-error {{_WritesZero takes pointer parameters}}
void emit_count(void) _Writes(out_count); // both-error {{_Writes takes a pointer}}
static void emits(void) _Writes(out) {
  emit(1);
  drain(out);
}
static void emits_unlisted(void) _Writes() {
  emit(1); // both-error {{'emits_unlisted' may store through memory its _Writes does not list}}
}
static void drains_unlisted(void) _Writes() {
  drain(out); // both-error {{'drains_unlisted' may store through memory its _Writes does not list}}
}
static size_t builtin_overflows(size_t n) _Writes() {
  size_t t = 0;
  __builtin_add_overflow(n, n, &t);
  return t;
}
static char builtin_clears_local(size_t n) _Writes() {
  char t[4];
  __builtin_memset(&t[1], 0, 3);
  __builtin_memset(&t, 0, 1);
  return t[1];
}
static int builtin_reads(const char *__counted_by(n) b, size_t n) _Writes() {
  return __builtin_expect(n > 0, 1) && __builtin_object_size(b, 0) > 0;
}

// An address stored in memory is reachable from any call.
struct holder {
  char *p;
};
int stored_in_memory(void) {
  char name[8] = "";
  struct holder h;
  h.p = name;
  more();
  return take_string(name) + (h.p != 0); // both-error {{Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time}}
}

// 'restrict': the callee's stores through 'dest' leave 'src' terminated, and
// each caller shows the two point into different objects.
static size_t copy(char *__counted_by(size) restrict dest,
                   const char *__bidi_indexable src, size_t size)
    _Pre(size >= 1) _Pre(_Terminated(src)) _Post(_Terminated(dest))
    _Writes(dest) {
  size_t i;
  for (i = 0; i < size - 1 && src[i]; i++)
    dest[i] = src[i];
  dest[i] = '\0';
  return i;
}
int copies(void) {
  char a[8] = "x", b[8];
  copy(b, a, sizeof b);
  return take_string(b) + take_string(a);
}
int overlaps(void) {
  char a[8] = "xy";
  return (int)copy(a, a + 1, 4); // both-error {{Safe C cannot prove that 'a' and 'a + 1' point into different objects, as 'restrict' on 'copy' requires}}
}
static void zap(char *__counted_by(n) restrict d, size_t n) _Writes(d) {
  if (n > 0)
    d[0] = 'x';
}
typedef void (*zapper)(char *__counted_by(n) d, size_t n);
zapper pick(void) {
  return zap; // both-error {{'zap' has a 'restrict' parameter, which Safe C checks at each call; call it directly}}
}
zapper picked = zap; // both-error {{'zap' has a 'restrict' parameter, which Safe C checks at each call; call it directly}}
size_t exported(char *__counted_by(n) restrict d, size_t n) { // both-error {{'restrict' promises that nothing else reaches this memory, and nothing checks it; leave it out}}
  return n;
}

// A redeclaration repeats a _Writes list as written.
void put_two(char *__counted_by(n) a, char *__counted_by(n) b, size_t n)
    _Writes(a, b);
void put_two(char *__counted_by(n) a, char *__counted_by(n) b, size_t n)
    _Writes(a, b);
