# What you annotate

Every annotation Safe C (`-fsafe-c`) and Safe C++ (`-fsafe-cxx`) read: [C](#c), then [C++](#c-1).

[Back to the README](../README.md)

## C

Most pointers don't need an annotation: unannotated means non-null and one element, which is the
safe choice. You annotate only where a pointer does more:

<!-- generated:annotations -->
| Annotation | Meaning | In Rust | Example | From |
|---|---|---|---|---|
| *(nothing)* | non-null, exactly one element | `&T` | `void reset(struct conn *c);` | Safe C default |
| `_Nullable` | may be null; must be checked before use (with `__counted_by(n)`: null, or `n` elements) | `Option<&T>`: plain `&T` is never null | `char *_Nullable getenv(const char *name);` | Clang |
| `__counted_by(n)` | points to `n` elements; `n` is another parameter or field | `&[T]` (a slice: pointer plus length) | `int sum(const int *__counted_by(n) v, size_t n);` | Apple |
| `__sized_by(n)` | points to `n` bytes | `&[u8]` | `void fill(void *__sized_by(n) dst, size_t n);` | Apple |
| `__ended_by(end)` | valid up to the pointer `end` | a slice given as two pointers (`slice::from_ptr_range`) | `int scan(const char *__ended_by(end) p, const char *end);` | Apple |
| `__null_terminated` | a string ending in 0 (string literals and libc strings are already) | `&CStr` | `size_t my_strlen(const char *__null_terminated s);` | Apple |
| `_Owned` | on a parameter: the function takes ownership (frees it, or keeps it to free later); the caller may not use it afterwards | taking a `Box<T>` by value (a move) | `void json_delete(struct json *_Owned item);` | Safe C |
| `T *_Owned` (field, local, result) | this pointer is responsible for freeing its target; it is moved, never copied. A local initialized from a call that returns an owner (`char *c = malloc(n);`, a function declared `T *_Owned`, a types file's maker) or from `_Take(...)` is one without writing it, as `let b = Box::new(..)` is in Rust; from another variable, a mixed `?:` or a later assignment it is written | `Box<T>` | `struct node { int v; struct node *_Owned _Nullable next; };` | Safe C |
| `T *_Owned_by(f)` | an owner that `f` frees instead of `free`, for memory from a library's own allocator. On a field, a parameter or a result; a local gets it from what it is given. A block may move only to a place that names the same function | `Box<T, A>`: the allocator is part of the type | `void key_free(void *_Owned _Nullable p); struct session { unsigned char *_Owned_by(key_free) _Nullable key; };` | Safe C |
| `_Take(place)` | moves an owned pointer out of a field or global, leaving null | `Option::take` | `struct node *_Owned _Nullable pop(struct node *n) { return _Take(n->next); }` | Safe C |
| `T *_Static` | points only at string literals, globals or functions | `&'static T` | `struct op { const char *_Static name; int code; };` | Safe C |
| `_Noescape` | on a parameter: the function does not keep the pointer | a plain `&T` parameter, which cannot outlive the call | `size_t count_spaces(const char *s _Noescape);` | Safe C (Clang's `noescape`) |
| `T *_Unchecked` | kept for its value: stored, copied and compared freely, followed only inside `__unsafe` | `*const T` (a raw pointer) | `struct child { struct child *_Unchecked _Nullable up; };` | Safe C |
| `struct _Private` | its fields are read and written only inside `__unsafe`, by the functions that keep its promises (`thread.h`'s handles) | private fields | `struct _Private handle { struct run *_Owned _Nullable run; };` | Safe C |
| `struct _View` | a struct holding borrows: lives in locals and parameters, and ends with what it borrows | a struct with a lifetime, `struct S<'a>` | `struct _View span { const int *__counted_by(n) p; int n; };` | Safe C |
| `_Tagged_by(f)`, `_When(V)` | a union whose live member is named by the sibling field `f`: a member is read or written only where `f` is known to be one of its `_When` values; a `switch` on `f` must handle every value | an `enum` with data, and `match` | `struct shape { int kind; union _Tagged_by(kind) { double radius _When(0); double side _When(1); }; };` | Safe C |
| `_Guarded_by(m)` | data read or written only while holding lock `m`; Clang's thread-safety analysis checks it | `Mutex<T>` | `struct _Capability("mutex") mtx { int state; }; struct mtx stats_lock; int hits _Guarded_by(stats_lock);` | Safe C (Clang's `guarded_by`) |
| `_Requires(m)`, `_Acquires(m)`, `_Releases(m)` | a function's callers must hold `m`; or it takes or releases `m` | a `MutexGuard` held across a call | `void bump(void) _Requires(&stats_lock);` | Safe C (Clang's thread-safety attributes) |
| `_Until_next_call` | on a function: its result is valid until the next call into the library, as `getenv`'s is; copy what you keep | a borrow of the library's buffer | `const char *dl_last_error(void) _Until_next_call;` | Safe C |
| `_Thread_variable` | on the first declaration of a `static _Thread_local` number or struct: it is used only by name. No pointer to it is made, a call may change it without listing it in `_Writes`, and no fact about it is kept across one. In a types file, also on a function whose result is the address of a number each thread has its own copy of, as `errno`'s is | a `thread_local!` of `Cell`s | `static _Thread_local int last_error _Thread_variable;` | Safe C |
| `_In_pool`, `_Zeroed` | on an allocator's result, with `__attribute__((malloc))`: a fresh block of the pool its first pointer parameter is the handle of; another allocation from the pool keeps it, destroying the pool ends it; `_Zeroed`: it starts as zero bytes. The allocator's body is `__unsafe`. On a pointer field: it points into the pool its struct is in, and a store into it is null or a block of that pool. A struct with such a field holds only numbers, arrays of numbers, `_In_pool` pointers and structs like it, and a count of a pointer in it is `const` | a borrow of an arena, as `bumpalo`'s `alloc` returns | `struct pool; void *_Nullable _In_pool _Zeroed pool_calloc(struct pool *p, size_t n) __attribute__((malloc, alloc_size(2)));` | Safe C |
| `_In_pool_of(p)`, `_Resets_pool` | on a `_Nullable` pointer field: it points into the pool that the sibling `_Owned` field `p` owns; `_Take(s->p)` is followed by `s->f = NULL` before any call, branch or return. On a parameter or a result: a block of the pool of parameter `p`, a borrowed handle; the caller passes a block of the pool it passes for `p`, may pass that handle next to its blocks, and keeps its blocks across the call, while the function changes the pool only by its allocator and such functions. When `p` is itself a block (it points to a struct with `_In_pool` fields, or is `_In_pool_of`), a block of the pool `p` is in; the caller passes one from the pool of the block it passes for `p`. `_Resets_pool`, on a pool handle parameter: the call ends every block of the pool, and the caller passes the pool's owner | a struct that owns an arena and borrows from it, which Rust writes with `ouroboros` | `struct pool; struct sess; struct conn { struct pool *_Owned _Nullable pool; struct sess *_Nullable _In_pool_of(pool) data; }; void add(struct pool *p, struct sess *_In_pool_of(p) s);` | Safe C |
| `_Send` | on an `_Owned` parameter: what it points to owns everything it reaches, so it can move to another thread (safe-c-std/thread.h) | `Send` | `struct job { int *_Owned _Nullable data; }; void spawn(struct job *_Owned _Send j);` | Safe C |
| `_Pre(cond)` | after the parameter list of a function, or of a pointer to one: every caller must prove `cond` when it is compiled, and the body can rely on it; `cond` compares sums of integer parameters, integers they point to (`*p`, `p->f`, as they are at the call) and constants, each times a constant, joined by `&&`; `p->a[lo ... hi]` is each element from `lo` to `hi` of an array that the struct's `_Invariant` bounds with `a[]` | a check in the callee that its callers already made | `__bounds_proven int get(const int *__counted_by(n) p, int n, int i) _Pre(0 <= i && i < n);` | Safe C |
| `_Post(cond)` | on a function: `return` names the result, and `*p` and `p->f` what a parameter points to when the function returns; each return must prove `cond`, and callers know it. `return == 0 || cond` promises `cond` only where the result is not 0 | a return type that carries a bound | `size_t find(const char *__counted_by(n) s, size_t n, char c) _Post(return < n);` | Safe C |
| `_Writes(p, ...)` | on a function: a call writes only what the named pointers point to (parameters, global pointers and arrays, or the address of a global or its field, as `&count`) or the elements `p->a[lo ... hi]`, and any `_Thread_variable`, such as errno; `_Writes()` names none. The body is checked against it. Without it, a call may write any memory a pointer reaches, so facts about that memory end | a parameter that is `&` instead of `&mut` | `void clear(int *__counted_by(n) p, int n) _Writes(p);` | Safe C |
| `_WritesZero(p, ...)` | as `_Writes`, and every byte written is 0 | none | `void wipe(char *__counted_by(n) p, int n) _WritesZero(p);` | Safe C |
| `_Terminated(p)` | in a `_Post`: the bytes at `p` hold a 0 | returning a `CStr` | `int name(char *__counted_by(n) p, int n) _Post(return == 0 || _Terminated(p));` | Safe C |
| `_Invariant(cond)` | after a struct's closing brace: each write to the fields it names must keep `cond`, or the last of several writes in a row to one struct, with no call, branch or copy between them; every such struct is known to satisfy it. As a statement at the top level of a loop body: proven there on each arrival, known after it | a type whose constructor and setters keep a bound | `struct ring { size_t pos; unsigned char buf[64]; } _Invariant(pos < 64);` | Safe C |
| `__unsafe` | a block or function where Safe C's rules are lifted; a block's ownership is still checked, a function's is not (its callers are held to its signature, and a function whose body would pass gets a warning) | `unsafe { }` | `int first(va_list ap) { int v; __unsafe { v = va_arg(ap, int); } return v; }` | Safe C |
| `#pragma clang safe_c legacy` | in a header not yet ported: its declarations are trusted, its code unchecked | an `extern "C"` block over unaudited C | first line of a header not yet ported | Safe C |
| `_Slice(T, name, base, start, n)` | declares `name`, `n` elements of `base` from index `start`, and its count `name_n`; checked once where it is made, so a loop over it has no check per element (a slice that does not fit stops the program there) | `&buf[start..start + n]` | `void tail(const unsigned char *__counted_by(n) out, size_t n, size_t at) { _Slice(const unsigned char, from, out, at, 4); (void)from; }` | Safe C |
| `__unsafe _No_bounds_checks` | on a function: compiled without run-time bounds, null and integer checks, for an audited hot loop; say in a comment why every access is in bounds | `get_unchecked` | `__unsafe _No_bounds_checks static void zero(int *__counted_by(n) p, size_t n) { for (size_t i = 0; i < n; i++) p[i] = 0; }` | Safe C |
| `__bounds_proven` | on a function: no run-time bounds checks in its body; each access must be proven in bounds when it is compiled, and one that is not is an error that shows the check to write | indexing the optimizer has proven in bounds, as a requirement | `__bounds_proven static int total(const int *__counted_by(n) a, size_t n) { int s = 0; for (size_t i = 0; i < n; i++) s += a[i]; return s; }` | Safe C |
| `__bounds_unproven` | on a function: run-time bounds checks in its body even under `-fsafe-c-bounds=proven` (which makes every other function `__bounds_proven`), for code not yet worth proving | the default: indexing checked at run time | `__bounds_unproven static int at(const int *__counted_by(n) a, size_t n, size_t i) { return a[i]; }` | Safe C |

The Rust column is the closest equivalent, not an exact one. `T *` may free or replace what T owns, which ends
other borrows of it; `const T *` may not. Several `T *` to one object may coexist.
<!-- end generated:annotations -->

### A block can name its pool

`_In_pool_of(f)` on a parameter may name another block instead of the pool handle: a parameter that points to a
struct with `_In_pool` fields, or one that is itself `_In_pool_of`. The pointer is then a block of the pool `f` is
in, so a helper can take a block and buffers from its pool without the handle, and store them in it. At each call,
the argument must be in the same pool as the block passed for `f`; one from another pool, or from no pool, is an
error that names both pools. Tags may chain, but not in a cycle.

```c
struct buf { int n; struct buf *_Nullable _In_pool next; };
struct trak { struct buf *_Nullable _In_pool out; };
struct file { struct buf *_Nullable _In_pool cur; };

void set_cur(struct file *f, struct buf *_In_pool_of(f) b) { f->cur = b; }
void link(struct file *f, struct trak *_In_pool_of(f) t, struct buf *_In_pool_of(t) b) {
  t->out = b;
  f->cur = b;
}
```

### Defaults and helpers

- **`const char *` is a string, `char *` is one `char`.** With no annotation, a `const char *` is
  `__null_terminated` and a `char *` is `__single`. So `strlen(p)` on a plain `char *` is an error: declare
  it `const char *` or `char *__null_terminated`.
- **`__null_terminated_to_indexable(s)`** turns a string into a pointer you can index and step with `p + i`,
  bounded by its terminator (it scans for the terminator once). A `__null_terminated` pointer on its own only allows
  `p++`. From Apple's `-fbounds-safety`.
- **`_Set(ptr, count, new_ptr, new_count)`** sets a `__counted_by` pointer and its count in one step. Both new values
  are checked against each other before either is set; setting them separately, with code between, is an error.

All of these come from `safec.h`, which `-fsafe-c` includes automatically, so
Safe C code does not need to include it.

## C++

Most C++ doesn't need annotations: std containers, views and smart pointers are already described to the checker
(`safecxx-std.apinotes`), and a class's fields say whether it holds a borrow. You annotate a library you write or
wrap, and a function whose result borrows an argument the default rule does not pick. See the
[Safe C++ guide](safe-cxx.md) for the rules these feed.

<!-- generated:annotations-cxx -->
| Annotation | Meaning | In Rust | Example | API notes | Written in | From |
|---|---|---|---|---|---|---|
| `[[gsl::Owner]]` | a container: owns what it holds; a reference or iterator into it borrows it, and a non-const method ends those borrows. A promise that it checks its bounds | `Vec<T>` | `template <class T> struct [[gsl::Owner]] small_vec { T &operator[](int i); int size() const; };` | `SafeCXXKind: owner` | library header | Clang |
| `[[gsl::Pointer]]` | a view: borrows what it was made from, and may not outlive it | `&'a T`, or a struct with a lifetime | `struct [[gsl::Pointer]] text_ref { const char *data() const; int size() const; };` | `SafeCXXKind: view` | library header | Clang |
| `[[clang::safe_cxx_effect(e)]]` | on an owner's method: `reads` (a borrow of the object survives the call), `keeps_elements` (a reference to an element survives, an iterator does not) or `invalidates`; a non-const method without it invalidates | `&self` versus `&mut self` | `template <class T> struct [[gsl::Owner]] stack { [[clang::safe_cxx_effect(reads)]] const T &top() const; [[clang::safe_cxx_effect(invalidates)]] void push(T v); };` | `SafeCXXEffect:` | library header | Safe C++ |
| `[[clang::trusted_interface]]` | on a class that is neither a container nor a view (an event, an executor): checked code may call its methods, and its fields hold no borrows. On a function: checked code may call it though its parameters do not make it callable | a safe API over `unsafe` code | `class [[clang::trusted_interface]] event { public: void set(); bool is_set() const; }; [[clang::trusted_interface]] int event_count();` | `TrustedInterface: true` | library header | Safe C++ |
| `capability("name")` | on a library's lock class: the same as `[[clang::trusted_interface]]`, so a lock doesn't need a Safe C++ mark | `Mutex<T>` | `class __attribute__((capability("mutex"))) spin_lock { public: void lock(); void unlock(); };` | none | library header | Clang (Thread Safety Analysis) |
| `[[clang::unsafe_buffer_usage]]` | checked code may not call it; the library's own templates still do | `unsafe fn` | `struct ring { [[clang::unsafe_buffer_usage]] void *raw(); };` | `UnsafeBufferUsage: true` | library header or checked code | Clang (Safe Buffers) |
| `[[clang::thread_access(a)]]` | what threads may do with an object of the class, where the fields do not say: `one_thread` (it stays on one thread), `shared_owner` (it shares its object: movable when that object is shareable), `movable` (it may move to another thread when its type arguments may), `shareable` (several threads may also use it at once) | `!Send`, `Arc<T>`, `Send`, `Sync` | `struct [[clang::thread_access(shareable)]] hit_counter { int hits_; };` | `ThreadAccess:` | library header | Safe C++ |
| `[[clang::lifetimebound]]` | on a parameter: the result borrows it; after a method's parameter list: the result borrows the object | `fn f<'a>(a: &'a T) -> &'a U` | `const int &larger(const int &a [[clang::lifetimebound]], const int &b [[clang::lifetimebound]]) { return a > b ? a : b; }` | `Lifetimebound: true` (on a parameter) | checked code or library header | Clang |
| `[[clang::lifetime_capture_by(x)]]`, `[[clang::lifetime_capture_by_this]]` | on a parameter: the function keeps it in `x` (another parameter) or in the object, which then borrows it | pushing a `&'a T` into a `&mut Vec<&'a T>` | `struct ref_list; void keep_in(ref_list &out, const int &v [[clang::lifetime_capture_by(out)]]); struct int_refs { void add(const int &v [[clang::lifetime_capture_by_this]]); };` | none | checked code or library header | Clang |
| `[[clang::lifetime_params(a)]]`, `[[clang::lifetime(a)]]` | a class with named lifetime parameters, and the field that carries each; each is tracked on its own | `struct S<'a> { r: &'a T }` | `struct [[clang::lifetime_params(a)]] cursor { [[clang::lifetime(a)]] const int &at; };` | none | checked code or library header | Safe C++ |
| `[[clang::lifetimes(b = p)]]` | which parameter (or `this`, or a lifetime of the method's class) each borrow of the result (`return`, or a lifetime parameter of the result's class) comes from | the lifetimes in a Rust signature | `[[clang::lifetimes(return = a)]] const int &first_of(const int &a, const int &b) { return a; }` | none | checked code or library header | Safe C++ |
| `__unsafe` | a function or class whose body is not checked and that checked code may call: its author vouches for it, and its callers are held to its signature | an `unsafe` block inside a safe function | `__unsafe int low_byte(int x) { return x & 0xff; }` | none | checked code or library header | Safe C++ |

An API notes key says the same as the attribute, for a library whose header you do not edit; the notes file is
read for headers included with `-isystem` under `-fapinotes`. A mark written in a library header or its notes is
trusted, so in checked code the library marks are refused.
<!-- end generated:annotations-cxx -->
