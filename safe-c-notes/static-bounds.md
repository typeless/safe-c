# Static bounds: no inserted checks

Decided 2026-12-03 (user): under `-fsafe-c` the default is compile-time bounds
only. The compiler inserts no bounds check. Every access it cannot prove in
bounds is an error that says which check to write. Runtime checks are opt-in:
`-fsafe-c-bounds=runtime` (today's behaviour). Reason: no hidden control flow.

## Model

- Every place CodeGen emits a bounds check today (about 30 call sites of
  `EmitBoundsSafety{Trap,Bounds,Range}Check` in CGExpr.cpp, CGExprAgg.cpp,
  CGExprScalar.cpp, plus Safe C's own: ctype range, libc call sizes) is a
  proof obligation in static mode.
- A front-end analysis (Sema, over the Clang CFG, run from
  AnalysisBasedWarnings so `-fsyntax-only` runs it) finds each obligation and
  tries to prove it. Proven: recorded so CodeGen emits no check. Not proven:
  error with a note showing the check to add.
- Backstop: in static mode, CodeGen reaching a check site that the analysis did
  not record as proven is a hard error ("unproven bounds check reached code
  generation", a compiler bug). Coverage gaps fail loudly, never become hidden
  control flow.
- Independent of optimization level and LLVM version: proofs come from the
  source only.
- A proven subscript through a pointer with bounds tests the pointer's lower
  bound for null, where Safe C's null check (`-fsanitize=null`) tested the
  element's address (2026-12-11). A lower bound that is not null, with the
  element inside the bounds, gives an address that is not null; a null lower
  bound traps, where the element's test trapped only at offset 0. The lower
  bound is often the same in every round of a loop (a counted parameter, an
  array), so the optimizer drops the repeated tests: in lz4's hash helpers
  80 tests went away and compression went from 708 to 770 MB/s. The other
  way round, `buf[4]` alone gains a test: the optimizer folded the old one
  away, since `buf + 16` is never 0, so a null `buf` passed from plain C
  read address 16 (SIGSEGV) where it now panics. `*p` and `p->f` still test
  the address.

## Prover (phase 1)

Flow-sensitive over the CFG. Facts: linear inequalities between integer
locals/params and constants (difference constraints `x - y <= c`, `x <= c`,
`x >= c`).

- Sources: integer constants, `unsigned`/`size_t` gives `>= 0`, local array
  `T a[N]` has N elements, `__counted_by(n)` / `__sized_by(n)` gives the count,
  branch conditions on the edge taken (`i < n`, `i >= n` then return/break,
  `&&`), loop conditions (`for (i = 0; i < n; i++)`), `x % n` in `[0, n)` for
  n > 0, `x & m` in `[0, m]` for unsigned/non-negative m, casts to
  `unsigned char` in `[0, 255]`.
- A `&&` or `||` condition whose value a block computes from both operands
  (the merge block of `do ... while (a || b)`, and of `a || b` under `!`,
  a cast or a comma in any condition) gives facts only on the
  edge where every operand's value is known: `&&` true and `||` false give
  each operand, and an operand is assumed only when nothing evaluated
  after it has side effects. The other edge gives none, since the right
  operand may not have been evaluated.
- A variable-length array `T a[n]` holds the `n` it had when declared (at
  least 1). A flexible array member `d[] __counted_by(n)` read through `p`
  holds `p->n` elements; facts on `p->n` hold until a store that may write it
  or a call that may write through `p`.
- Kills: assignment to a variable drops facts on it (except recognised
  `i++`/`i += c` updates, shifted); address-taken or escaped variables carry no
  facts; a call kills facts on globals and on counts reachable through
  pointers.
- Loops: facts at the head are those stable across the back edge. A bound
  that weakens rises to the next bound that a relational comparison (`<`,
  `<=`, `>`, `>=`) in any branch condition of the function states for the
  same two values (read through integral casts), or to one more than it;
  with none, it is dropped. `while (i < num - 1)` keeps `i <= num - 1` at
  the head whatever bound held at entry; `while (i != num - 1)` gives no
  bound. An operand `j++` or `j--` states the bound for j as it was before
  the condition, and `++j` or `--j` for j plus or minus one, so
  `while (j++ < n)` keeps `j <= n` at the head. A comparison elsewhere in
  the function can add a candidate; the fixed point checks every
  candidate, so this changes only what is proved.
  Dropping a bound at the head leaves the facts that implied it, and they
  are combined again before the block runs: with `int i = 0, j = 7;` and
  `while (i < j) i++;`, `i <= 0` is dropped, but `i - j <= -1` and
  `j <= 7` still give `i <= 6` in the body.
- A bound is proved from a stored fact, from the two variables' own bounds,
  or through one other variable (`i - num <= -1` and `num <= INT_MAX` give
  `i <= INT_MAX - 1`); there is no longer path search.
- Pointers: an indexable pointer local tracks (object, offset, count) when
  assigned from a known object plus a provable offset; unknown means unproven.
- Arithmetic: signed overflow wraps (`-fwrapv`) and nothing traps it, so a
  sum or difference, signed or unsigned, is exact in facts only where the
  facts show it does not wrap; otherwise it holds only its type's range.
  A `j++` or `j--` is the exception: its value is j's old value, and on
  each edge of its block where the facts then show the old value plus or
  minus one in range, j is that value (`while (j++ < b)` with `b <= 2`
  gives `j <= 2` in the body).
- A read of a local, a path or `*p` gives no facts when an operand that
  C leaves unsequenced with it (any operator but `,` `&&` `||` `?:`)
  stores to the same place: in `a[j + (k ? (j = 0) : 1)]` the program
  may use the value from before the store. A later store in the same
  block also cancels a held `j++`.
  In a 64-bit type, a sum the facts bound by 2^61 does not wrap. A
  `__counted_by(n)` parameter's count is at least 0 at entry: every Safe C
  caller proves it, and a plain C caller is trusted, as for `_Pre`.

## Obligation kinds

Each row is one kind of check CodeGen would emit in runtime mode. The prover
(clang/lib/Sema/SemaSafeCCore.cpp) finds them where CodeGen decides them,
and CodeGen keys each check on the innermost expression it is emitting.

| Kind | Where | Must prove | Error key |
|---|---|---|---|
| Subscript | `v[i]` on an indexable pointer or array | `0 <= off + i*size` and `off + (i+1)*size <= count` | `bounds-subscript` |
| Deref | `*p` on an indexable pointer | the element at `p` is inside the bounds | `bounds-deref` |
| Member | `p->f` on an indexable pointer, `&p->f` | the whole struct at `p` is inside the bounds | `bounds-member` |
| ToSingle | indexable to `__single` (argument, assignment, return) | one whole element at the pointer is inside | `bounds-single` |
| ToIndexable | indexable to `__indexable` | the pointer is not below its lower bound | `bounds-indexable` |
| IndexableArith | arithmetic on an `__indexable` pointer | the result is not below the lower bound | `bounds-indexable` |
| BoundsCheck | Sema-built checks: call with `__counted_by`/`__sized_by` parameters, libc size arguments, count assignment | the buffer holds the size or count given with it | `bounds-call`, `bounds-count-assign` |
| FlexCount | assignment to the count of a flexible array member | the new count fits the allocation | `bounds-flex` |
| Ctype | argument of `isalpha` and the rest of `<ctype.h>` | `-1 <= c <= 255` | `bounds-ctype` |
| TermStep | `p++` on a `__null_terminated` pointer | `*p` is not the terminator | `bounds-term-step` |
| TermAssign | write through a `__null_terminated` pointer | the terminator is not overwritten | `bounds-term-assign` |
| TermFromIndexable | indexable to `__null_terminated` (a char array passed as a string) | a terminator lies inside the bounds | `bounds-term-from` |

Phase 1 proves the first nine kinds except FlexCount, and TermFromIndexable
for a string literal (it holds its terminator; printf's format on glibc).
FlexCount and the other terminated-pointer cases are reported in static
mode: proving them needs facts about the size of an allocation or the contents of memory, not only
about indices. Reading a flexible array member (`p->d[i]` with
`__counted_by(n)`) is a Subscript and is proven from facts on `p->n`.

## Errors

```
error: Safe C cannot prove 'i < n' for 'v[i]' ('v' holds 'n' elements)
note: check it before the access, for example: if (i >= n) return -1;
```

Each obligation kind has its own wording (subscript, dereference, conversion to
a single pointer, passing to a `__counted_by` parameter, count assignment,
ctype argument range, libc size argument).

## Contracts

Done 2026-12-03. Three annotations let one visible check cover the accesses
below it. They are macros in safec.h that expand to GNU attributes
(`safec_pre`, `safec_post`, `safec_invariant`) under `-fsafe-c` and to nothing
for other compilers:

```c
uint32_t rd32(const uint8_t *__counted_by(n) p, size_t n, size_t off)
    _Pre(off + 4 <= n);
size_t last_word(const char *__counted_by(n) s, size_t n)
    _Pre(n > 0) _Post(return < n);
struct ring { unsigned char buf[64]; size_t pos, len; }
    _Invariant(pos < 64 && len <= 64);
```

`_Pre` and `_Post` go after the declarator, before the body on a definition
(parsed in the prototype's scope, like `enable_if`); several of each may be
written and all hold. `_Invariant` goes after the struct's closing brace, where
the fields are still in scope (`typedef struct { ... } _Invariant(...) name;`
works too).

### Conditions

Comparisons (`< <= > >= == !=`) joined by `&&`. Each side is a sum or
difference of parameters (`_Pre`, `_Post`), `return` (`_Post`), fields of the
struct (`_Invariant`), integer constants, enumerators and `sizeof`. Anything
else is an error at the annotation (multiplication, casts, globals, calls,
`||`, a bit-field, volatile or atomic field, a pointer). Each comparison is
read as atoms `X - Y <= c` (two for `==`) or `X - Y != c`, where X and Y are
leaves or nothing; one that relates more than two values, or a value twice
with coefficient other than 1 after cancelling (`a + b < n`, `2 * n`), is an
error, and so is one that names no parameter, `return` or field.

In an `_Invariant`, `f[]` names every element of an array field `f` of
constant length with integer elements: `int order[4]` with
`_Invariant(0 <= order[] && order[] < 4)` bounds each of the four. An
element is compared only with integer constants (`order[] < n` and
`a[] < b[]` are errors), so the bound holds for each element alone. An
array of structs, a 2-D array, a flexible array member and a volatile
element are errors. `f[]` does not parse in `_Pre` or `_Post`.

Integers are mathematical: implicit conversions in the condition are ignored,
constants are their own values, `+` and `-` do not wrap. `off + 4 <= n` with
`size_t off` near `SIZE_MAX` is false, as it should be. A caller proves the
atoms about the values its arguments have after conversion to the parameter
types; the callee assumes exactly those atoms about its parameters. Both sides
read the same atoms over the same values, so the fact assumed is the fact
proven. The C test `if (off + 4 > n)` can wrap and proves nothing; the note
suggests a form that cannot, `if (n < 4 || off > n - 4)`.

### Rules

- `_Pre`: each direct call proves it at the call (error at the call, a note
  at the condition, a note with the check); the body starts with it. A
  function with a `_Pre` is used only by direct calls, or converted to a
  function pointer type with the same contract (see function pointers
  below); any other conversion is an error, since a call through the pointer
  would prove nothing (as lock annotations). `main` cannot have one.
- `_Post`: each `return` proves it, with `return` the returned value after
  conversion to the result type and each parameter its value at entry. A
  parameter a `_Post` names may not be assigned, incremented or have its
  address taken in the body, so that holds; `return;` and the end of the body
  prove it too. After a call the result is a new value, and
  the argument values are recorded as they were at the call (the call may
  change what an argument expression reads); the atoms relate them, and the
  variable the result is stored in carries them. A call through a pointer
  without a contract gets nothing.
- Redeclarations: a contract is part of the function's type, so every
  declaration of a function has the same one. A later declaration repeats
  the contract as written (same conditions in the same order) or has none
  and takes the earlier one; a different contract is a "conflicting types"
  error. A declaration may add a contract to a function declared without
  one only before checked code uses the function (calls it, takes or
  converts its address, names it in an initializer) or defines it; after
  that it is an error, because what was checked before did not use it.
  This holds for a types-file restatement of a library function too. A use
  or a definition in a system header does not count: Safe C does not check
  that code, so a types file can add a contract after the header that
  defines the function inline (Apple's `<ctype.h>` defines `isspace`). safec.h is included
  first, so a contract written there is on the first declaration.
- Library calls: a call to a library function that no types file
  describes, or taking its address, is an error, whether or not it takes
  a pointer (`library-undescribed-function`). A described one is checked against
  the types file's declaration and its `_Pre`; that the library meets the
  declaration and its `_Post` is assumed, and the types file's author is
  responsible for it. C library functions are checked by the compiler's
  own rules, not by a types file.
- Function pointers: `_Pre` and `_Post` may also go on a declaration of a
  pointer to a function (a typedef, a field, a parameter or a variable),
  where the conditions name the parameters of the pointed-to type. The
  contract is part of the function type, also in C's type compatibility:
  two function types with the same parameters and result but different
  contracts are incompatible, whatever their names, so `_Generic` tells
  them apart and `__builtin_types_compatible_p` says no. A contracted
  type is not compatible with a function type without a prototype
  (`int f()`), which passes any arguments: such a declaration cannot gain
  a contract by a later one, a types-file restatement included. Safe C
  code does not call through a function pointer type without a
  prototype; a direct call to a function declared so is checked against
  its definition by the cross-file check below. Parameter names do not
  count; the written form of each condition does (`n >= 1` and `1 <= n`
  differ, as do `_Writes(a, b)` and `_Writes(b, a)`), except that an
  enumerator counts by its value and signedness, `sizeof` by its
  operand's type, and an integer or character literal with its type
  (`n >= 1u` is not `n >= 1`). Two files that disagree about a contract,
  of the function or of any function pointer type or struct invariant
  its signature reaches, do not link. A call
  through any expression of such a type proves and gets the contract as a
  direct call would, and so does the function's own body: a function
  declared with `__typeof__` of a contracted function has its contract.
  Assigning, passing, returning or initializing with a function of another
  contract is clang's "incompatible function pointer types", an error under
  Safe C, at every level of a type (a function returning or taking a
  contracted pointer); so is a redeclaration. An explicit cast between
  function pointer types with different contracts is an error. Two
  exceptions drop a contract: a function or pointer whose contract has no
  `_Pre` converts to the type without a contract and loses its facts, and
  a test or discard of any of them (`if (p)`, `p == 0`, `(void)p`) calls
  nothing. Comparing two pointers with different contracts is an error, as
  for other function pointer types. A function with a `_Pre` converts to no
  type without that contract (`void *`, an integer, the plain function
  type). A pointer to such a function pointer converts to `void *` and to
  nothing else of another type; `memcpy` between function pointers of
  different types is an error. A contract on any other declaration is an
  error, also on a declaration whose type is already a contracted typedef.
- Precompiled headers and modules do not keep contracts, so `-fsafe-c`
  rejects them (`-emit-pch`, `-include-pch`, `-fmodules`).
- `_Invariant`: see below.
- Contracts are checked and used only by the static prover. Under
  `-fsafe-c-bounds=runtime` nothing relies on them. Calls and writes inside
  `__unsafe` are not checked: keeping a contract there is the programmer's
  job, as is code compiled without Safe C calling a function with a `_Pre`
  (the same trust as a `__counted_by` parameter).

### Invariants: why they are sound

Claim: outside `__unsafe` code, every object of a struct with an invariant
satisfies it whenever no store to it is in progress. Every way its bytes can
change keeps it:

1. A store to a field the invariant names (`=`, compound assignment, `++`,
   `--`) is proven to keep it, from the invariant before the store and the
   value stored. Fields it does not name do not matter.
2. A whole-struct store (assignment, argument, return) copies a value of the
   type, which satisfies it by induction.
3. Creation: an initializer list is proven (unlisted fields are zero); memory
   that starts as zero bytes (globals, statics, implicit fills, `malloc` and
   `calloc`, which Safe C zeroes, `memset(p, 0, ...)` of whole elements,
   `alloc_size` functions) is checked to satisfy it as all zero; a local
   without an initializer is an error. Memory that is not zeroed (`realloc`,
   `aligned_alloc`, a VLA) is refused, as for a type that holds pointers. A
   variable read in its own initializer is an error (the prover would
   assume the invariant of its indeterminate value).
4. Bytes: a struct with an invariant is not plain data
   (`Sema::isSafeCPlainData`), so the rules that keep bytes from becoming
   pointers keep them from becoming it: no cast from or to a pointer to it
   (or to a type holding it) except to `void *` for the checked library
   calls, no `void *` to it except fresh zeroed memory, `memcpy` and
   `memmove` into it only from the same type in whole elements, `memset` only
   with 0, no `read`, `fread` or `recv` into it. A union with more than one
   member may not hold it at all, tagged or not: a write to another member
   would change its fields unchecked.
5. A named field's address is never taken, so no pointer writes it. For
   an array field `f[]` names, neither is an element's (`&s->f[i]`), and
   `s->f` never decays to a pointer (an argument, an initializer,
   `s->f + 1`, `memset(s->f, ...)`); `s->f[i]` and `sizeof s->f` are
   allowed. A store to `s->f[i]` is a store under rule 1, proven for the
   element comparisons; an initializer proves each listed element and
   the zeros of the rest.

The prover uses it lazily: reading a field of an object it tracks by path (a
local or parameter, `p->` for a local pointer) adds the invariant over that
object's field variables. Stores that may alias and calls drop field facts as
before; the next read adds the invariant back and nothing more. A call can
change the struct only through code held to rule 1, so the invariant (and
only it) holds after the call.

Reading an element `p->f[k]` of a field `f[]` names gives the value read
the element comparisons, with no path for the element.

Not covered: fields reached through an array element (`a[i].pos`, and
`a[i].f[k]`) get the invariant only for the write being checked, not as
facts at reads.

### Guarded facts

Added 2026-12-12 (design record: guarded-facts.md). Each State holds, beside
its bounds, one bound set for each flag (a local written only with
constants or truth values): the bounds that hold where the flag is not 0,
or "none" where no state it covers has the flag not 0. The code makes
every fact in them; nothing is stated.

```c
int found = 0;                 /* found's set: none */
if (n >= 4)
  found = 1;                   /* found's set: n >= 4 */
for (size_t i = 0; i < m; i++) /* the loop head joins the two: n >= 4 */
  if (found && c[i])           /* adds n >= 4 to the state */
    s += p[3];
```

- Every step on the bounds repeats on each set: a bound learned, a
  variable forgotten, a variable moved by a constant. So a write changes a
  guarded fact as it changes a plain one, as if the write were a call
  whose result is known: `f = (i + 2 < n); i += 1;` leaves `i + 1 < n`
  under f, where i is bounded so `i += 1` does not wrap. A set that
  becomes contradictory, or pins the flag to 0, becomes "none".
- `f = 1` (any nonzero constant) makes f's set the state's bounds; `f = 0`
  makes it none. `f = E`, E a truth value with no side effects, makes it
  the state before the write with E assumed and f = 1. Any other change of
  f (a truth value with a side effect, a declaration run again) makes it
  the state's bounds.
- A branch that shows f is not 0 (`if (f)`, `f != 0`, `f && ...`, `f == 0`
  false) adds f's set to the state; a set that is none makes the branch
  dead.
- At a join each set is the join of the two sides' sets, none being the
  identity; at a loop head it is widened as the bounds are, with the same
  thresholds. A test `x == c` also gives the thresholds c, so
  `if (j == 7) j = 4; else j++;` keeps `j <= 7`.
- Where f is not live at a block, its set is dropped to "unknown" (no
  facts, nothing to update) until f is written again: lz4.c checks in
  6.2 s, against 5.4 s with no sets and 8.6 s with every set kept.
- A state keeps at most 8 sets after a join; past that, the flags used
  last (in order of first use) get "unknown". 40 flags live in one loop
  check in 9.1 s, against 42 s with no cap and 0.92 s with no sets.
- Limits: only "f is not 0" is a guard, so a flag that starts at 1 and is
  cleared keeps nothing for "f is 0"; one flag per guard; the sets hold
  bounds, not pointer objects or terminators; only flags have sets, so a
  local also written from a call keeps nothing under its truth-value
  writes.

### Stated facts (removed)

`_Where(cond);` (added 2026-12-11, design record: fact-terms.md) was a
statement whose condition the prover proved where it was written and then
kept. It was removed on 2026-12-12 (user: "If there needs a proof/fact, it
should be provided by a dominating node (like a if control statement)").
The guarded facts above keep every fact its examples stated. Its test
programs that do not test `_Where` itself are in
safe-c-guarded-facts-accept.c and -reject.c. Proof terms are not
represented either: whether a condition holds in a state is decidable, so
a term saying how adds nothing. A fact cannot be named, passed or stored;
`_Pre`, `_Post` and `_Invariant` carry facts across calls and in
structs. A loop's `_Invariant` (below) states a fact in a loop, proven
where it is written (R7, closing-fact-gaps.md).

### Loop invariants

Done 2026-12-15 (R7, closing-fact-gaps.md). `_Invariant(cond);` is a
statement at the top level of a loop body, in braces:

```c
for (;;) {
  _Invariant(pal_len <= 256);
  ...
}
```

The prover proves `cond` where it is written, against the state that
reaches it: from the code before the loop on the first arrival, after a
pass on each other; after it, `cond` is known. A run that reaches it has
`cond` already, so knowing it adds nothing unsound (safe-c-lean,
`loop_cut`). Its comparisons are also widening thresholds at the loop
head, so a bound a store sets on one pass (`pal_len = c.length / 3`)
survives the head's join.

The condition is a `_Pre`'s, with locals, parameters and fields reached
from them through `.` and `->` in place of parameters. A global is an
error at the statement; a condition on a local whose address is taken, or
on a value reached through two pointers, is an error when the prover
cannot prove it, as for any other condition. It is also an error anywhere but the top level of a loop
body, after a `continue` of its loop, and in a loop body that holds a
label (a `goto` could skip it); every pass goes through it. It need not
hold on entry to the loop or where the loop exits before it. Under
`-fsafe-c-bounds=runtime` nothing proves it and nothing relies on it.
In an `__unsafe` block it is not proven and is still known after it,
the code after the block included: as for the other contracts, keeping it
there is the programmer's job. Unlike a `_Pre` or `_Post`, nothing on the
safe side checks it, so it is an assumption for the rest of the function.

### Library facts

C library results Safe C knows, as if declared with `_Post`, for a function
declared in a system header (by name and parameter count, in the prover):
`read`, `pread`, `recv`, `recvfrom` return at most their count and at least
-1; `fread` and `fwrite` at most their element count; `strnlen` at most its
limit; `getc`, `fgetc`, `getchar` and their `_unlocked` forms return -1
to 255 (C 7.21.7.1: an unsigned char converted to int, or EOF, which is -1
in all four). Each holds for glibc, musl, picolibc and Apple's libc (POSIX and C
say so). A declaration's own `_Pre` or `_Post` replaces them, except a
`_Writes`, which states no result (`fread` and `fwrite` carry one in the
libc types file). `snprintf` gets nothing: it returns the length it would have
written, which can exceed the buffer, and only "a negative value" on error.
`strlen`'s result relates to nothing the prover tracks. They are in the
prover rather than in safec.h because a redeclaration there would have to
match each libc's prototype, bounds annotations included.

### Types files for a codebase

A codebase states its contracts in types files under one `safe-c/`
directory and leaves its C sources as upstream wrote them, as the compiler
does for libc (`safe-c-libc`). Each types file is passed with
`-include`, so it comes before the source's own code. For a header,
`safe-c/<header>.h` includes the real header and then restates its
functions with their contracts; a restatement after a prototype is accepted
as long as no call or definition came before it, and the header's include
guard makes the source's own `#include` a no-op. The header form is
tested only on two-file probes. A header whose inline function calls the
function before the restatement fails: the inline call is unproven and
the restatement is `contract-late`. A source that defines macros before
its first `#include` (stb_image's `STB_IMAGE_IMPLEMENTATION`; `-include`
reads the types file before them) works for functions whose parameters
name types the types file can restate, and fails for a type the header
defines as an unnamed struct (`typedef redefinition with different
types`); a types file that includes the header itself puts the contract
after the definition (`contract-late`) (port-specification.md,
Prerequisites by port). Not yet tried: the relative path a types file
named like its header must use to include it. A shadowing header on
`-I safe-c` with `#include_next`, as libc's types files are, does not work
for a codebase: a source includes its own headers with quotes from the same
directory, which the compiler searches before any `-I` path. A source
file's own `static` functions are declared in `safe-c/<file>.c.h`, passed
to that file's compile (a gate line that builds the file and its tests in one command, as parson's and inih's do, passes it to the tests too, which declare the `static` function and do not use it); it holds each function's first declaration,
so its contract is in place before any use (no `contract-late`). The build
passes these flags; the driver does not look for `safe-c/`. A caller proves with the
callee's `_Post` alone, never with its body, and the callee's body is
proven against the `_Post` where it is compiled. What a types file cannot
hold stays in the sources: struct field bounds and `_Invariant` (a struct
cannot be defined twice: "redefinition") and annotations in function bodies. First use:
parson's `num_bytes_in_utf8_sequence` returns 0 to 4, which proves the
`string[1]` to `string[3]` reads in `verify_utf8_sequence` (parson 174 to
158).

### Prover changes that came with contracts

- A `p->f = v`, `p->f += v` or `p->f++` store gives the path `p->f` its new
  value (before, it only lost its facts); `p->f += c` keeps its facts,
  shifted. Other paths, of every integer size, still lose theirs.
- `x != y` where `x <= y` is known gives `x < y` (the `if (i == n) return;`
  idiom).
- `x + y` and `x - y` (or `c - y`) of two variables, which a term cannot
  hold, get a temp bounded relative to each operand by the other's bounds,
  when the result provably does not wrap. The domain is still differences
  of two values, so `x + y <= c` itself is not kept; heatshrink's `sink`
  was rewritten to check room per byte for that reason. Since 2026-12-10
  `c - y` keeps `t + y == c` for its temp t as a derived variable (see
  below), so `512 - m` stays tied to m.
- A call wrapped in its arguments' bounds check (`f(p, n)` with
  `__counted_by` parameters) is seen through, so its `_Post` reaches the
  result.

### What a call or store kills

A field path keeps its facts across a call or a store through a pointer
when nothing the call or store writes can overlap it:

- A call to a C library function the prover knows writes nothing
  (`strlen`, `memcmp`, `malloc`, `free`, ...) kills no path; one known to
  write only through its arguments (`memcpy`, `memset`, `snprintf`,
  `strtol`, ...) is a store of each non-const argument's pointee type,
  taken before `-fbounds-safety` turns it into `void *`. Any other call
  kills every path reached through a pointer.
- A store that writes any scalar kills the paths of every integer size;
  one that writes only pointers kills none. Safe C bans pointer and
  integer punning, and unions hold no pointers, so a pointer store cannot
  change an integer. Integer punning is allowed, and a narrower store can
  change part of a wider field (`((int *)&v->len)[1] = 1` changes the high
  half of a size_t), so a size does not decide (holes/audit/s07).
- A field an `_Invariant` names survives any store whose type cannot hold
  its struct (see "Invariants: why they are sound": its address is never
  taken and its bytes are reached through no other type).
- A field of a local struct whose address is never taken survives every
  store through a pointer and every call: `isLocal` refuses a path rooted at
  such a local otherwise.
- A store or library call into a local that only ever held null or a fresh
  allocation (an alloc_size libc function without pointer arguments)
  leaves paths rooted elsewhere: that memory overlaps no other object.
- `_Take(lv)` sets lv's count to 0 by a store: the count path is killed.
  A count an `_Invariant` names makes the take an invariant write, proved
  with the count at 0 right before it (`len <= cap` needs `len = 0`
  first; holes/audit/s08). `_Set` writes the count by an assignment, which
  is already checked.
- Any write of a local pointer (an initializer, an assignment, `q += k`,
  `q++`, `q--`) kills every path rooted at it, `*q` and `q->f`: they name
  another object after it. Before 2026-12-12 an increment of a bidi or
  indexable local kept them, so `if (*q < n) { q++; return p[*q]; }` was
  proven and its check removed (fact_on_star_q_outlives_q_increment).
- A compound literal writes its object each time it runs, so it is a
  store of its type: after a backward `goto` runs it again, a pointer
  set to it in the pass before sees the new value. Before 2026-12-14 it
  killed nothing, so `if (*q < 4) ... goto` with `q = &(int){9}` proved
  `a[*q]` (deref_after_literal).
- A declaration with an initializer of a local array that becomes a
  pointer, or of a local whose address is taken, is a store of its type
  into that object only: it kills the integer paths a store of the type
  kills, and the terminators of what may point into the object (not
  another array's), before the declared object's own facts (its
  terminator). Before 2026-12-14 such an array, declared again after a
  backward `goto`, killed nothing (deref_after_redeclaration), and the
  address-taken case killed every terminator.
- A field read through a pointer to a volatile struct (`r->n` with
  `volatile struct box *r`) is no path: two reads may differ. Before
  2026-12-14 only a field declared volatile was refused, so a test of
  `r->n` proved a later `a[r->n]` (volatile_pointee).
- Which locals a pointer may reach is one answer, made in one walk of
  the body: a local whose address is taken, or with an array in it that
  becomes a pointer other than to be subscripted, through `.` members of
  structs and unions, including in the size of a variable-length array
  type a `sizeof` evaluates and in a `sizeof` operand of such a type.
  Every store, call and declaration kill asks it, and so does the test
  that keeps a path in a local's own storage (`s.f`, and `t->f` of a
  local array `t`) across a store or call. A decayed array still keeps
  its own facts (its terminator after `snprintf`): a store through a
  pointer reaches them through the pointer's objects. Before 2026-12-15
  the answer was two sets that each kill site tested on its own: an
  assignment to a whole local (`s = o`) asked only the first, so a fact
  on `*p` with `p = s.arr` held across it (deref_after_struct_assignment);
  the decay walk stopped at a union member, so `deref_after_redeclaration`
  with the array in a union was accepted (deref_after_union_redeclaration);
  and the keep test asked neither, so `t->n` of a local array of structs
  held across a call given `t` (field_of_array_after_call) and a store
  through `&t->n` (field_of_array_after_store). The first version of the
  one walk skipped every `sizeof`, so a decay in `sizeof(int[(r = t, n)])`
  or `sizeof(*(r = t, vl))` was no escape for a day
  (deref_after_decay_in_vla_sizeof, deref_after_decay_in_vla_operand);
  an address taken in an evaluated `sizeof` operand was no escape before
  either (deref_after_address_in_vla_operand).
- A CFG element of a class that no kill arm names and that is not on the
  reviewed list of classes that write nothing (reads, casts, literals,
  operators other than assignment and increment, returns, an
  initializer's parts) kills every path and terminator fact, as inline
  assembly does. Before 2026-12-15 such an element killed nothing: an
  `atomic_store` through a pointer kept the fact on `r->m` it may write
  (read_after_atomic_store) and the fact that a string's first byte is
  not the terminator (step_after_atomic_store). Over the lit suite, the
  ports and the corpus, the classes that write and reached no arm were
  atomic operations and `va_arg`; the ports' count did not change. A
  `sizeof`, `_Countof`, explicit cast or declaration whose variably
  modified type makes CodeGen evaluate an expression with side effects
  counts as such an element too: the CFG holds only the sizes of VLA
  types written directly (deref_after_store_in_vla_operand,
  deref_after_store_in_vla_typeof). A size with no side effects keeps
  the facts (field_after_vla_declaration). A write of a local, an escape
  or a jump there is rejected by a rule instead (cir-prover.md, Decision
  and build).

The value domain gained, for the same programs:

- When a variable is killed and another variable equal to it is known (`old
  = t->len` before `t->len` changes), derived sums over it are rebased on
  the other first. The facts moved hold for equal values, so this only
  renames.
- `proveLin` pairs opposite terms through one difference fact each and
  bounds the rest by constants, and replaces a term by a derived variable
  bounding it (`w <= len - at`), expanded. Each step uses a fact that holds,
  on the side that keeps an upper bound.
- `a + b` of unsigned type does not wrap when the sum is at most a variable
  of an unsigned type no wider (`old - n + w` with `w == len - old` is at
  most `len`).
- `x + c` in a type too wide for facts fits when it is at most a variable
  of a type no wider: one a fact bounds x by, or one that shares a
  derived variable with x (`incnt + 1 <= inlen` after `inlen - incnt <
  len` and `len >= 1`, where the loop's join has dropped `incnt <=
  inlen` itself).
- A scaled value `k * x` fits its type only when x's bounds, scaled, do: an
  upper bound alone said nothing of the product, a hole this fixed
  (`x * 1000 < 500` with x near 2^60).
- A conversion that keeps every value of the source type (or keeps a value
  proved not negative) keeps the term.
- A pointer's ghost offset and terminator are mathematical integers, with
  no C type (2026-12-11): `buf + a` with an unsigned `a` near 2^64 has
  offset a, which no `ptrdiff_t` holds. When the ghosts were typed
  `ptrdiff_t`, a cast `(long)a` counted as keeping a, since a was at most
  an offset of that type, and `q = buf + a; if ((long)a > (long)n - 12)
  return 0; q[11]` proved with a near 2^64 (the reject test
  `signed_test_of_an_index_past_ptrdiff_max`). A placed pointer still
  equals its address: a placed offset is within [0, count]. The count
  keeps its type. Lost: the same program with `(long)a < 0 ||` before the
  test, since `(long)a >= 0` does not show `(long)a == a`.
- A read of an integer element of a const, non-volatile, non-weak array
  with static storage whose initializer is seen lies between the least and
  the greatest value of that initializer, and 0 when it leaves elements out
  (2026-12-11): after `if (offset >= 8) return 0;`, `p[step64table[offset]
  + 8]` proves where `step64table` is lz4's `{0, 1, 2, 2, 4, 3, 2, 1}`. A
  writable, volatile or weak table, one declared without its initializer,
  or one with a value that needs more than 62 bits gives the element type's
  range as before (the reject tests `table_reads` and the weak-table test).
  Two reads give two independent ranges: `step[i] - back[i]` is bounded by
  the ranges' extremes, not by the element-wise difference, so lz4's
  difference of two tables became one table of differences. Unproven
  sites: puff 27 to 25, stb_image 601 to 582. A table's range is computed
  once per function that reads it: 301 reads of a 200,000-entry table check
  in 0.18 s (0.16 s without the rule, 4.4 s when each read evaluated the
  initializer). lz4.c (2.5 s) and stb_image.c (0.35 s) check in the same
  time with and without it.
- Two reads of the same local pointer in one state compare and subtract:
  they share its ghost offset and count.
- Two pointers set from one lower bound compare and subtract too
  (2026-12-11): a pointer local, an array, and a `__counted_by` parameter
  the body never writes have a ghost base, the address their offset and
  count count from; `q = p + k` makes the two bases equal, and an
  assignment from anything else kills it. A comparison or difference
  gives facts only when both offsets are already proven within [0, count]:
  there the offset is the address less the base, since no arithmetic
  wrapped to reach it. So `while (ip < iend) s += *ip++;`, `ip + 1 < iend`
  and `iend - ip >= 2` prove, and `ip < iend - 16` or `p + k > upper`
  proves nothing (the wrapped form is the reject test
  `stored_index_wraps`).
- `p++` and `p--` on a pointer local shift its ghost offset, and the
  expression's value is the old pointer, so `*op++ = x` keeps its bounds.
- A branch reads `__builtin_expect(c, v)` as `c` and `(c) != 0` or
  `(c) == 0` as `c` or `!c`, in facts and in loop-widening thresholds.
  Thresholds include comparisons between pointer locals of one element
  size.
- A pointer read keeps its ghost offset as a variable even where the state
  pins it to one value: the constant in a loop's first round and the
  variable in later ones made the join drop facts derived from it. Only an
  assignment in another unit (`(unsigned char *)ints`) pins it to a
  constant. `p = p + i` keeps what `p + i` is by definition (its
  differences from each part) before the old offset is killed.
- A step by a variable, `ip += ll` or `ip = ip - ll`, keeps what was known
  of each difference over ip (`iend - ip`): its new value is the old one
  less (or plus) ll, bounded by the facts between the old value and ll, so
  `if ((size_t)(iend - ip) < ll) return; ip += ll;` leaves `iend - ip >=
  0` (2026-12-11). A difference whose other part is one of ip's own ghosts
  is left out: the same assignment may change that part.
- `q = p + k` keeps, for each difference `e - p` the state bounds k by, the
  bound on `e - q`: `if (step > (size_t)(iend - ip) - 8) return 0; fwd =
  ip + step;` leaves `fwd + 8 <= iend` (2026-12-11). Cost: a checking run
  over lz4.c's two cores went from 1.5 s to 2.1 s, with the offsets'
  change above.
- A pointer difference `a - b` of two pointer locals in a branch condition
  (`(size_t)(oend - op) < ml`) gives the loop head the threshold `b <= a`,
  as a comparison `b < a` already did: without it, a loop that steps op
  by a checked length widened `op <= oend` away.
- A pointer difference compared with a constant (`iend - ip < 17`) gives the
  loop head the threshold `ip + 17 <= iend`, and a difference `a - b` also
  gives the strict form `b < a`: without them, a token loop that breaks when
  fewer than 17 bytes remain widened ip's position away.
- `&` and `|` of two truth values (comparisons, `!`, `&&`, `||`, or `&` and
  `|` of such) are read as `&&` and `||`, in branch conditions and in the
  loop thresholds: lz4 writes `likely((ip < shortiend) & (op <= shortoend))`
  to save a branch.
- Before two states join, both get the definitions of the derived variables
  either one bounds: `offset <= reach || offset <= op - lowPrefix` (with
  lowPrefix a copy of the base) keeps `offset <= op`, where one branch held
  it only through `op - lowPrefix` and the other only through `reach`.
- A block keeps one state for each value of its flags (2026-12-11). A flag
  is a local integer whose address is not taken and whose every write is a
  constant or a truth value (a comparison, `!`, `&&`, `||`). A state that
  pins a flag to a written value stays apart at a join from the states that
  do not, so `int found = 0; if (n >= 4) found = 1; if (found) return p[3];`
  proves: the `found == 0` state dies on the true edge, and the `found == 1`
  state keeps `n >= 4`. `found = (a == b)` gives the flag no value and keeps
  its path apart from the `found == 0` ones, which is lz4's second chance in
  its `found` form. A site is proven only when every state of its block
  proves it. Only flags live at the block are keys. A block a back edge
  reaches holds one state: with a state per key there, lz4's compressor
  lost 26 sites, the states at its match-search loop head lacking lower
  bounds of the pointer offsets (`ip`'s offset at least 1) that the one
  state holds. The cause is not diagnosed; widening depends on the order
  states arrive in, and that is the suspect, but giving a key's first
  state at a head the head's other facts did not restore the sites. A
  block whose states would be more than 8 holds one state from then on:
  n independent flags make 2^n states, and 12 took 10.8 s and 16 more
  than 10 minutes (the accept test `many_independent_flags`, 16 flags,
  now checks in 0.02 s). A flag set before a loop and tested in or after
  it, whose states join at the loop head, keeps its facts through its
  guard set (Guarded facts, above). Cost:
  lz4.c checks in 5.2 s instead of 2.8 s, all from `maybe_extMem`, a
  `const` truth value its loop's tests pin to 0 or 1 (2 to 3 states per
  block there); stb_image.c is unchanged at 0.35 s. The census, the
  corpus and the give-up count (0) are unchanged.
- A `__counted_by(n)` parameter's count is at most 2^61 / sizeof(element),
  as a constant array's size already was: no object holds more bytes, so a
  `size_t` count no longer leaves `(size_t)(oend - op) - 65` out of the
  facts' range.
- A 64-bit value less a constant (`(size_t)(oend - op) - 64`) stays a linear
  term once it is proven at least 0: the upper side is checked on the value
  before the subtraction, since a bound above 2^61 is out of the facts' range.
- `x >> c` for a constant c below the width of its type and x not negative
  is at most x's upper bound shifted, as `x / c` already was, so `token >>
  4` of a byte is at most 15. At or above the width the count is masked by
  the hardware (`int x >> 32` reads as x), so no such bound.
- `c << n` for a constant c not negative and n in [lo, hi], with lo not
  negative and `c << hi` at most its type's maximum, is in
  [`c << lo`, `c << hi`], so `(1L << need) - 1` with need at most 13 is
  at most 8191. A shift that could reach the sign bit gets no bound.
- A bound on a difference `x - y` is also asserted between x and y, so it
  survives a join with a state that had no such variable; `two_before_end`
  (`i - argc == -2`, then `argv[i + 1]`) proves.
- A bounds check's room, `n <= (size_t)(upper - p)` with p at a variable
  offset into an array (`memset(&buf[m], 0, n)`), is proved as `n + m <=
  size`: the difference `size - m` is no one term, so before this every
  such call was unproven. n is not negative, so a difference at least n is
  too and the conversion keeps it; a narrowing conversion is not read
  through (2026-12-10).
- `c - y` (an integer) gives its temp t the derived sum `t + y == c`, and
  temps dropped at the end of an element rebase derived sums on a variable
  equal to them, as other kills do, so `room = 512 - m` keeps the relation
  in room (2026-12-10). Still open: a pointer `buf + 512 - m`, whose offset
  is the same shape in `evalPtr`.
- A `__bidi_indexable` parameter has a ghost offset and count from entry,
  with no fact on them, so an access through it proves only from the
  function's own tests of its bounds (`if (p < lower(p) || p >= upper(p))
  return 0;`). A branch on a pointer comparison whose sides have one root
  now gives the positions' relation, as a bounds check already read it;
  before this, `assume` read only integer comparisons. Still open:
  `__indexable` parameters get no ghosts (2026-12-11).
- `__unsafe_forge_bidi_indexable(T *, p, n)` has offset 0 and n bytes, and
  `__unsafe_forge_single(T *, p)` one T: the bounds runtime mode gives
  them, which the `__unsafe` code vouches for (2026-12-11). Still open: a
  pointer that is null on one path and `&s->f` on another loses its bounds
  at the join, even after a null test (lz4's `LZ4_attach_dictionary` was
  rewritten for it).
- `c ? a : b` (integer or pointer) is a variable (an offset and a size for
  a pointer) that each arm's CFG block sets to the arm's value; the block
  that branches on c forgets it first, so an arm that is not an element of
  its own, or has side effects, leaves it unknown. At the join it keeps what
  holds on both paths, which is the ordinary join. A pointer `?:` has a ghost
  base too, set by each arm that has one and killed by an arm that has not,
  so after `if (pre > n) return 0;`, `low = whole ? buf : buf + pre; if (m >
  low) m[-1]` proves when m is from buf; arms from two buffers stay apart. An arm that is a counted
  parameter is seen through the wrappers of its conversion (2026-12-11).
  Cost: the checking run named above went from 2.1 s to 2.6 s.
- A local null-terminated pointer p whose current element a branch showed
  is not the terminator (`*p`, `*p != 0`, `p[0] == 'x'`) may step once
  (`p++`, `p + 1`). So may a null-terminated field of a path through a
  local pointer (`r->p`, `r->a.p`; pathKey), not of a local struct (2026-12-14,
  term-step-path.md; Lean: SafeC/TermStep.lean). The fact is a set in the
  state, intersected at joins and at loop heads. It is dropped when p (or
  r) is written, and dropped for every pointer by a store anywhere except
  to a local (or its `.` fields, or its arrays' elements) whose address is
  never taken and none of whose arrays becomes a pointer except to be
  subscripted, by a declaration of a local that is not such a local, by a
  compound literal, and by any call other than a C library function that
  writes nothing. Only such a store, declaration, literal or call could
  write the byte p points to: a declaration or a literal evaluated again
  after a backward `goto` writes an object a pointer may already reach.
- `__null_terminated_to_indexable(x)` points at offset 0 of bounds of some
  length of at least 0. For a local byte string p, that length is a ghost
  variable that `strlen(p)` also reads; the same writes and calls that drop
  the fact above kill it, since only they could move p's terminator.
  `__indexable` locals use the ghosts of `__bidi_indexable` ones: an
  `__indexable` pointer is a bidi one whose lower bound is itself.
- `snprintf(a, n, ...)` into a local byte array a, with a constant n from 1
  to a's size, leaves a holding a terminator while its result is at least
  0 (C11 7.21.6.5; a negative result promises nothing), so `a` may then be
  passed as a string. The fact ends with any store into a (or anywhere, if
  a pointer may reach a) and any call that may write a byte array: a call
  that writes only through its arguments keeps it when each non-const
  argument points to a type holding a pointer (a complete `FILE`), which
  Safe C never lets point into a byte array. `fwrite`, `fread`, `fclose`,
  `fflush`, `fputs`, `fputc` and `putc` write only through their arguments;
  `__error` and `__errno_location` (errno) write nothing.
- A branch showing `s.p[i] == 0` for a byte pointer field of a local
  struct whose address is never taken, with i proven within s.p's bounds,
  lets `s.p` be passed as a string. Any write to s (which could change the
  bounds) and the stores and calls above end it.
- `&p[i]` for a pointer p no longer counts as taking p's address (it is an
  address in what p points to), so p's ghosts stay tracked. An array base,
  or anything not plainly a pointer variable, still marks its root.
- `*p` for a local pointer p is a path: killed by any write to p, by every
  store through memory and every call (as `Deref`), and by writes to
  variables whose address is taken or to globals, which p may point to.

### Suggestions in errors

An unproven index that is a parameter suggests `_Pre(i < n)` beside the `if`
(when the count is a constant or a parameter), one that is a field suggests
`_Invariant(pos < len)`, and one that is a call's result (directly or through
the local it initialized) suggests a `_Post`.

## Phase 2

- The same rule for Safe C++: container sizes, with libc++ hardening off.
- The same rule for the other inserted traps: division by zero (and
  `INT_MIN / -1`), shift range.
- Null, division by zero, shift range, vla-bound sanitizer traps are hidden
  checks too. Signed overflow wraps (`-fwrapv`); nothing traps it. A proven subscript still gets the null
  sanitizer's check at -O0 (`icmp ne ptr %arrayidx, null`, then
  `safec.panic`).

## Gates

- corpus: verdicts flip to rejected (tightening needs no sign-off); holes stays
  at 0; the ASan audit of accepted programs is what catches a prover bug.
- ports, std, docs examples: run with `-fsafe-c-bounds=runtime` until ported;
  the number of unproven sites per port is the progress number.

## Progress

Unproven sites per port in static mode (2026-12-03, `-fsyntax-only
-ferror-limit=0 -mllvm -safe-c-ownership=false`, the port's library sources
only: no tests, harnesses or benchmarks). The ports gate still builds them with
`-fsafe-c-bounds=runtime`; a port moves to static mode when its count is 0.
heatshrink's decoder is the first: the ports gate checks it in static mode and
its run.sh builds it that way.
minmea is the second (2026-12-10): the prover changes had brought it from 10
to 3, three port edits (its PORT.md) took it to 0, and the ports gate checks
it in static mode, with ownership on, and runs its run.sh on that build.
heatshrink's encoder is the third (2026-12-10): port edits in the decoder's
style and the room check above took it from 16 to 0 (its PORT.md), so all of
heatshrink builds in static mode.

lz4 (2026-12-11) went from 12 to 5 with the bidi parameter, comparison and
forge changes above and three port edits; the 5 are `LZ4_copyMatchExact`'s
copies. Its count leaves out the two cores marked `LZ4_AUDITED` (`__unsafe
_No_bounds_checks`, see its PORT.md), which already run without bounds
checks on an audit and hold 103 more unproven sites, so lz4 at 0 would not
be proven as heatshrink and minmea are. With `LZ4_AUDITED` defined empty in
a scratch copy, the cores measure 100; the pointer-comparison changes take
them to 98. A miniature of the decoder's two loops, written with
differences that cannot wrap (`iend - ip < 17` for `ip > iend - 17`), then
needed three more prover changes (the room across `ip += ll`, a range for
`token >> 4`, and loop thresholds from pointer differences) and now proves.
lz4 itself also needs port edits: its comparisons that may wrap, its wild
copies (a stated slack), `read_variable_length(&ip, ...)` (taking ip's
address leaves ip untracked), and its prefix modes, where a match reads
before `dst` through the separate `lowPrefix`.

Those edits and the four prover changes above (thresholds from differences
against constants, counts bounded by the largest object, definitions before a
join, `&` and `|` of truth values) prove lz4's decompressor core:
`LZ4_decompress_generic` and `read_variable_length` lost `LZ4_AUDITED`, and the
ports gate builds lz4.c in static mode. 68 sites stay unproven, all in
audited functions: the compressor (46) and the decoder's overlap copies (22).
`LZ4_copyMatchExact`'s 5 keep run-time checks in an `__unsafe` block. lz4's
PORT.md lists the edits and the speed (the static decoder runs within 2% of the
audited one). Later the same day the compressor core and then the overlap copies
were proven (the copies with const-table ranges), then `LZ4_count`, and lz4.c
has no audited function left.

| Port | Unproven before contracts | After contracts | 2026-12-10 | 2026-12-11 | Other errors |
|---|---|---|---|---|---|
| cjson | 324 | 325 | 146 | 146 | 0 |
| heatshrink | 22 | 17 (decoder 0, static mode; encoder 17) | 0 (static mode) | 0 (static mode) | 0 |
| inih | 41 | 41 | 36 | 36 | 0 |
| jsmn | (header only, not counted) | | | | |
| lwrb | 17 | 17 | 17 | 17 | 6 (atomics, unchanged from runtime mode) |
| lz4 | 13 | 13 | 12 | 0 (static mode; no audited function) | 0 |
| minmea | 10 | 10 | 0 (static mode) | 0 (static mode) | 0 |
| parson | 300 | 299 | 176 | 174 | 0 |
| puff | 30 | 28 | 27 | 25 | 0 |
| stb_image | 669 | 668 | 604 | 582 | 0 |
| zlib | 1659 | 1623 | not measured | not measured | 105 (not fully ported, unchanged from runtime mode) |

The 2026-12-11 column is recounted at f12cc77. The const-table range takes puff
from 27 to 25 and stb_image from 601 to 582; parson's 174 and stb_image's 601
predate it. On 2026-12-12 parson is at 158 with its types file
(`ports/parson/safe-c/parson.c.h`, see Types files for a codebase); the
counts come from `ports/census.sh`, which passes each source's types file.

"After" is 2026-12-03 with contracts and the prover changes above; only
heatshrink's decoder uses contracts (see its PORT.md), the other drops come
from the prover changes. cjson and parson measure 325 and 299 with those
changes switched off as well, so their one-site differences predate them (the
"before" column was counted earlier the same day).

Libc gates: under static bounds a program that macOS now rejects must be
rejected against glibc, musl and picolibc too. That exposed strftime, which
Safe C exempts by name and which glibc and musl declare with no bounds: their
builds read any format and wrote past the buffer (in runtime mode as well).
Fixed: its buffer is sized from safec-libc.apinotes, and its format must be
a string literal or terminated. Open: five ctype programs (spatial/p/w9/i113
to i118) are accepted against musl, whose isalpha, isdigit and isupper are
arithmetic macros and isspace an inline compare, so no table is indexed. They
need a maintainer's line in libc-accepted.txt.
