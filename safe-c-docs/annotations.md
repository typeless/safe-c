# Safe C annotations

Every annotation Safe C (`-fsafe-c`) reads. For C++, see [Safe C++ annotations](annotations-cxx.md).

[Back to the README](../README.md)

Most pointers don't need an annotation: unannotated means non-null and one element, which is the
safe choice. You annotate only where a pointer does more:

<!-- generated:annotations -->
| Pointer annotation | Meaning | In Rust | Example | From |
|---|---|---|---|---|
| *(nothing)* | non-null, exactly one element | `&T` | `void reset(struct conn *c);` | Safe C default |
| `_Nullable` | may be null; must be checked before use (with `__counted_by(n)`: null, or `n` elements). In C, a parameter that the function tests for null counts as one, unless the function gives it another value first | `Option<&T>`: plain `&T` is never null | `char *_Nullable getenv(const char *name);` | Clang |
| `__single` | exactly one element, which is already the default for parameters, fields and results (except `const char *`, a string). Write it on a local that never steps or indexes: the local is then one address, 8 bytes, instead of the 24 that also hold its bounds | `&T` | `void clear(int *c) { int *__single p = c; *p = 0; }` | Apple |
| `__counted_by(n)` | points to `n` elements; `n` is another parameter or field | `&[T]` (a slice: pointer plus length) | `int sum(const int *__counted_by(n) v, size_t n);` | Apple |
| `__sized_by(n)` | points to `n` bytes | `&[u8]` | `void fill(void *__sized_by(n) dst, size_t n);` | Apple |
| `__ended_by(end)` | valid up to the pointer `end` | a slice given as two pointers (`slice::from_ptr_range`) | `int scan(const char *__ended_by(end) p, const char *end);` | Apple |
| `__null_terminated` | a string ending in 0 (string literals and libc strings are already) | `&CStr` | `size_t my_strlen(const char *__null_terminated s);` | Apple |
| `__terminated_by(v)` | an array ending in the value `v`; `__null_terminated` is `__terminated_by(0)` | none: a loop that stops at `v` | `int head(const int *__terminated_by(-1) p) { return *p; }` | Apple |
| `__bidi_indexable` | carries its own bounds, so it can be indexed and stepped both ways, and every access is checked. Locals already are. On a parameter, field or result it is three addresses, 24 bytes, so other C code can't call it as a plain pointer: use `__counted_by` in a shared header | `&[T]`, with a position in it | `int nth(const int *__bidi_indexable p, int i) { return p[i]; }` | Apple |
| `__indexable` | as `__bidi_indexable`, but steps forward only: two addresses, 16 bytes | `&[T]` | `int nth_after(const int *__indexable p, int i) { return p[i]; }` | Apple |
| `__unsafe_indexable` | a plain C pointer with no bounds, for code that isn't checked; it is read only inside `__unsafe` | `*const T` | `int second(const int *__unsafe_indexable p) { int v; __unsafe { v = p[1]; } return v; }` | Apple |
| `__unsafe_forge_single(T, p)`, `__unsafe_forge_bidi_indexable(T, p, bytes)`, `__unsafe_forge_null_terminated(T, p)` | inside `__unsafe`: makes a checked pointer from an address, with the size you state; nothing checks that the size is right | `slice::from_raw_parts` | `int load(const int *__unsafe_indexable p) { const int *__single q; __unsafe { q = __unsafe_forge_single(const int *, p); } return *q; }` | Apple |
| `_Owned` | on a parameter: the function takes ownership (frees it, or keeps it to free later); the caller may not use it afterwards | taking a `Box<T>` by value (a move) | `void json_delete(struct json *_Owned item);` | Safe C |
| `T *_Owned` (field, local, result) | this pointer is responsible for freeing its target; it is moved, never copied. A local initialized from a call that returns an owner (`char *c = malloc(n);`, a function declared `T *_Owned`, a types file's maker) or from `_Take(...)` is one without writing it, as `let b = Box::new(..)` is in Rust; from another variable, a mixed `?:` or a later assignment it is written | `Box<T>` | `struct node { int v; struct node *_Owned _Nullable next; };` | Safe C |
| `T *_Owned_by(f)` | an owner that `f` frees instead of `free`, for memory from a library's own allocator. On a field, a parameter or a result; a local gets it from what it is given. A block may move only to a place that names the same function | `Box<T, A>`: the allocator is part of the type | `void key_free(void *_Owned _Nullable p); struct session { unsigned char *_Owned_by(key_free) _Nullable key; };` | Safe C |
| `_Empties` | on a `T *_Owned _Nullable *` parameter: the function frees `*p` and leaves it null, as FFmpeg's `av_frame_free(&f)` does. On a `struct text *`: it frees every owning field | `&mut Option<Box<T>>`, left `None` | `void conn_close(struct conn *_Owned _Nullable *_Empties p);` | Safe C |
| `_Take(place)` | moves an owned pointer out of a field or global, leaving null | `Option::take` | `struct node *_Owned _Nullable pop(struct node *n) { return _Take(n->next); }` | Safe C |
| `T *_Static` | points only at string literals, globals or functions | `&'static T` | `struct op { const char *_Static name; int code; };` | Safe C |
| `_Noescape` | on a parameter: the function does not keep the pointer | a plain `&T` parameter, which cannot outlive the call | `size_t count_spaces(const char *s _Noescape);` | Safe C (Clang's `noescape`) |
| `T *_Unchecked` | kept for its value: stored, copied and compared freely, followed only inside `__unsafe` | `*const T` (a raw pointer) | `struct child { struct child *_Unchecked _Nullable up; };` | Safe C |
| `_In_pool`, `_Zeroed` | on an allocator's result, with `__attribute__((malloc))`: a fresh block of the pool its first pointer parameter is the handle of; another allocation from the pool keeps it, destroying the pool ends it; `_Zeroed`: it starts as zero bytes. The allocator's body is `__unsafe`. On a pointer field: it points into the pool its struct is in, and a store into it is null or a block of that pool. A struct with such a field holds only numbers, arrays of numbers, `_In_pool` pointers and structs like it, and a count of a pointer in it is `const` | a borrow of an arena, as `bumpalo`'s `alloc` returns | `struct pool; void *_Nullable _In_pool _Zeroed pool_calloc(struct pool *p, size_t n) __attribute__((malloc, alloc_size(2)));` | Safe C |
| `_In_pool_of(p)`, `_Resets_pool` | on a `_Nullable` pointer field: it points into the pool that the sibling `_Owned` field `p` owns; `_Take(s->p)` is followed by `s->f = NULL` before any call, branch or return. On a parameter or a result: a block of the pool of parameter `p`, a borrowed handle; the caller passes a block of the pool it passes for `p`, may pass that handle next to its blocks, and keeps its blocks across the call, while the function changes the pool only by its allocator and such functions. When `p` is itself a block (it points to a struct with `_In_pool` fields, or is `_In_pool_of`), a block of the pool `p` is in; the caller passes one from the pool of the block it passes for `p`. `_Resets_pool`, on a pool handle parameter: the call ends every block of the pool, and the caller passes the pool's owner | a struct that owns an arena and borrows from it, which Rust writes with `ouroboros` | `struct pool; struct sess; struct conn { struct pool *_Owned _Nullable pool; struct sess *_Nullable _In_pool_of(pool) data; }; void add(struct pool *p, struct sess *_In_pool_of(p) s);` | Safe C |
| `_Send` | on an `_Owned` parameter: what it points to owns everything it reaches, so it can move to another thread (safe-c-std/thread.h) | `Send` | `struct job { int *_Owned _Nullable data; }; void spawn(struct job *_Owned _Send j);` | Safe C |

| Other annotation | Meaning | In Rust | Example | From |
|---|---|---|---|---|
| `struct _Private` | its fields are read and written only inside `__unsafe`, by the functions that keep its promises (`thread.h`'s handles) | private fields | `struct _Private handle { struct run *_Owned _Nullable run; };` | Safe C |
| `struct _View` | a struct holding borrows: lives in locals and parameters, and ends with what it borrows | a struct with a lifetime, `struct S<'a>` | `struct _View span { const int *__counted_by(n) p; int n; };` | Safe C |
| `_Tagged_by(f)`, `_When(V)` | a union whose live member is named by the sibling field `f`: a member is read or written only where `f` is known to be one of its `_When` values; a `switch` on `f` must handle every value | an `enum` with data, and `match` | `struct shape { int kind; union _Tagged_by(kind) { double radius _When(0); double side _When(1); }; };` | Safe C |
| `_Guarded_by(m)` | data read or written only while holding lock `m`; Clang's thread-safety analysis checks it | `Mutex<T>` | `struct _Capability("mutex") mtx { int state; }; struct mtx stats_lock; int hits _Guarded_by(stats_lock);` | Safe C (Clang's `guarded_by`) |
| `_Pt_guarded_by(m)` | on a pointer: what it points to is read or written only while holding lock `m` | `&Mutex<T>` | `struct cache { int *_Owned _Nullable hits _Pt_guarded_by(stats_lock); };` | Clang |
| `_Requires(m)`, `_Acquires(m)`, `_Releases(m)` | a function's callers must hold `m`; or it takes or releases `m` | a `MutexGuard` held across a call | `void bump(void) _Requires(&stats_lock);` | Safe C (Clang's thread-safety attributes) |
| `_Until_next_call` | on a function: its result is valid until the next call into the library, as `getenv`'s is; copy what you keep | a borrow of the library's buffer | `const char *dl_last_error(void) _Until_next_call;` | Safe C |
| `_Thread_variable` | on the first declaration of a `static _Thread_local` number or struct: it is used only by name. No pointer to it is made, a call may change it without listing it in `_Writes`, and no fact about it is kept across one. In a types file, also on a function whose result is the address of a number each thread has its own copy of, as `errno`'s is | a `thread_local!` of `Cell`s | `static _Thread_local int last_error _Thread_variable;` | Safe C |
| `_Pre(cond)` | after the parameter list of a function, or of a pointer to one: every caller must prove `cond` when it is compiled, and the body can rely on it; `cond` compares sums of integer parameters, integers they point to (`*p`, `p->f`, as they are at the call) and constants, each times a constant, joined by `&&`; `p->a[lo ... hi]` is each element from `lo` to `hi` of an array that the struct's `_Invariant` bounds with `a[]` | a check in the callee that its callers already made | `__bounds_proven int get(const int *__counted_by(n) p, int n, int i) _Pre(0 <= i && i < n);` | Safe C |
| `_Post(cond)` | on a function: `return` names the result, and `*p` and `p->f` what a parameter points to when the function returns; each return must prove `cond`, and callers know it. `return == 0 || cond` promises `cond` only where the result is not 0 | a return type that carries a bound | `size_t find(const char *__counted_by(n) s, size_t n, char c) _Post(return < n);` | Safe C |
| `_Writes(p, ...)` | on a function: a call writes only what the named pointers point to (parameters, global pointers and arrays, or the address of a global or its field, as `&count`) or the elements `p->a[lo ... hi]`, and any `_Thread_variable`, such as errno; `_Writes()` names none. The body is checked against it. Without it, a call may write any memory a pointer reaches, so facts about that memory end | a parameter that is `&` instead of `&mut` | `void reset(int *__counted_by(n) p, int n) _Writes(p);` | Safe C |
| `_WritesZero(p, ...)` | as `_Writes`, and every byte written is 0 | none | `void wipe(char *__counted_by(n) p, int n) _WritesZero(p);` | Safe C |
| `_Terminated(p)` | in a `_Pre` or `_Post`: the bytes at `p` hold a 0. `_Terminated(p + i)`, there or in a loop's `_Invariant`: `i` is at least 0 and the bytes from `p + i` on hold a 0 in `p`'s bounds | returning a `CStr` | `int name(char *__counted_by(n) p, int n) _Post(return == 0 || _Terminated(p));` | Safe C |
| `_Invariant(cond)` | after a struct's closing brace: each write to the fields it names must keep `cond`, or the last of several writes in a row to one struct, with no call, branch or copy between them; every such struct is known to satisfy it. As a statement at the top level of a loop body: proven there on each arrival, known after it | a type whose constructor and setters keep a bound | `struct ring { size_t pos; unsigned char buf[64]; } _Invariant(pos < 64);` | Safe C |
| `__unsafe` | a block or function where Safe C's rules are lifted; a block's ownership is still checked, a function's is not (its callers are held to its signature, and a function whose body would pass gets a warning) | `unsafe { }` | `int first(va_list ap) { int v; __unsafe { v = va_arg(ap, int); } return v; }` | Safe C |
| `#pragma clang safe_c legacy` | in a header not yet ported: its declarations are trusted, its code unchecked | an `extern "C"` block over unaudited C | first line of a header not yet ported | Safe C |
| `_Slice(T, name, base, start, n)` | declares `name`, `n` elements of `base` from index `start`, and its count `name_n`; checked once where it is made, so a loop over it has no check per element (a slice that does not fit stops the program there) | `&buf[start..start + n]` | `void tail(const unsigned char *__counted_by(n) out, size_t n, size_t at) { _Slice(const unsigned char, from, out, at, 4); (void)from; }` | Safe C |
| `__unsafe _No_bounds_checks` | on a function: compiled without run-time bounds, null and integer checks, for an audited hot loop; say in a comment why every access is in bounds | `get_unchecked` | `__unsafe _No_bounds_checks static void zero(int *__counted_by(n) p, size_t n) { for (size_t i = 0; i < n; i++) p[i] = 0; }` | Safe C |
| `__bounds_proven` | on a function: no run-time bounds checks in its body; each access must be statically proven in bounds by the function itself, for example by `if (i < n)`, and one that isn't is an error that shows the check to write | indexing the optimizer has proven in bounds, as a requirement | `__bounds_proven static int total(const int *__counted_by(n) a, size_t n) { int s = 0; for (size_t i = 0; i < n; i++) s += a[i]; return s; }` | Safe C |
| `__bounds_unproven` | on a function: run-time bounds checks in its body even under `-fsafe-c-bounds=proven` (which makes every other function `__bounds_proven`), for code not yet worth proving | the default: indexing checked at run time | `__bounds_unproven static int at(const int *__counted_by(n) a, size_t n, size_t i) { return a[i]; }` | Safe C |

The Rust column is the closest equivalent, not an exact one. `T *` may free or replace what T owns, which ends
other borrows of it; `const T *` may not. Several `T *` to one object may coexist.
<!-- end generated:annotations -->

## A block can name its pool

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

## Defaults and helpers

- **`const char *` is a string, `char *` is one `char`.** With no annotation, a `const char *` is
  `__null_terminated` and a `char *` is `__single`. So `strlen(p)` on a plain `char *` is an error: declare
  it `const char *` or `char *__null_terminated`.
- **A local pointer holds its bounds, and only a local.** `int *p` in a function is three addresses: the pointer,
  and where its block starts and ends. That is why `p[i]` and `p++` are checked with no annotation. Everywhere else a
  pointer is one address, so structs and calls are the same as in C:

  | On a 64-bit machine | Size |
  |---|---|
  | local `int *p` | 24 bytes |
  | local `int *__single p` | 8 bytes |
  | parameter or struct field, any pointer | 8 bytes |
  | `sizeof(int *)`, the type | 8 |

  So write `sizeof(int *)` for the size of a stored pointer: `sizeof(p)` is 24, and the compiler warns about it.
  `sizeof(*p)` is the size of an `int`, as always.
- **`__null_terminated_to_indexable(s)`** turns a string into a pointer you can index and step with `p + i`,
  bounded by its terminator (it scans for the terminator once). A `__null_terminated` pointer on its own only allows
  `p++`. From Apple's `-fbounds-safety`.
- **`_Set(ptr, count, new_ptr, new_count)`** sets a `__counted_by` pointer and its count in one step. Both new values
  are checked against each other before either is set; setting them separately, with code between, is an error.

All of these come from `safec.h`, which `-fsafe-c` includes automatically, so
Safe C code does not need to include it.
