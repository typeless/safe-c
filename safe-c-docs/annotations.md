# What you annotate

> This page is about Safe C, for C. Safe C++ needs no annotations: see the [Safe C++ guide](safe-cxx.md).

[Back to the README](../README.md)

## What you annotate

Most pointers need nothing: unannotated means non-null and one element, which is the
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
| `_Send` | on an `_Owned` parameter: what it points to owns everything it reaches, so it can move to another thread (safe-c-std/thread.h) | `Send` | `struct job { int *_Owned _Nullable data; }; void spawn(struct job *_Owned _Send j);` | Safe C |
| `_Pre(cond)` | on a function: each call must prove `cond` (with the arguments for the parameters); the body starts knowing it | a check the callee would otherwise write, moved to the callers | `unsigned rd32(const unsigned char *__counted_by(n) p, size_t n, size_t off) _Pre(off + 4 <= n);` | Safe C |
| `_Post(cond)` | on a function: `return` names the result; each return must prove `cond`, and callers know it | a return type that carries a bound | `size_t find(const char *__counted_by(n) s, size_t n, char c) _Post(return < n);` | Safe C |
| `_Invariant(cond)` | after a struct's closing brace: each write to the fields it names must keep `cond`; every such struct is known to satisfy it | a type whose constructor and setters keep a bound | `struct ring { size_t pos; unsigned char buf[64]; } _Invariant(pos < 64);` | Safe C |
| `_Where(cond);` | a statement: the prover proves `cond` here and keeps it past joins and loop heads; `_Where(!x || cond)` gives `cond` back where a test shows `x` is not 0 | an `assert` the compiler proves | `int at3(const unsigned char *__counted_by(n) p, size_t n) { int found = 0; if (n >= 4) found = 1; _Where(!found || n >= 4); return found ? p[3] : 0; }` | Safe C |
| `__unsafe` | a block or function where Safe C's rules are lifted; a block's ownership is still checked, a function's is not (its callers are held to its signature, and a function whose body would pass is rejected) | `unsafe { }` | `int first(va_list ap) { int v; __unsafe { v = va_arg(ap, int); } return v; }` | Safe C |
| `#pragma clang safe_c legacy` | in a header not yet ported: its declarations are trusted, its code unchecked | an `extern "C"` block over unaudited C | first line of a header not yet ported | Safe C |
| `_Slice(T, name, base, start, n)` | declares `name`, `n` elements of `base` from index `start`, and its count `name_n`; checked once where it is made, so a loop over it has no check per element (a slice that does not fit stops the program there) | `&buf[start..start + n]` | `void tail(const unsigned char *__counted_by(n) out, size_t n, size_t at) { _Slice(const unsigned char, from, out, at, 4); (void)from; }` | Safe C |
| `__unsafe _No_bounds_checks` | on a function: compiled without run-time bounds, null and integer checks, for an audited hot loop; say in a comment why every access is in bounds | `get_unchecked` | `__unsafe _No_bounds_checks static void zero(int *__counted_by(n) p, size_t n) { for (size_t i = 0; i < n; i++) p[i] = 0; }` | Safe C |

The Rust column is the closest equivalent, not an exact one. `T *` may free or replace what T owns, which ends
other borrows of it; `const T *` may not. Several `T *` to one object may coexist.
<!-- end generated:annotations -->

## Defaults and helpers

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
