# Static bounds: `__bounds_proven`, opt-in per function

RFC: safe-c-project/safe-c#256. A function marked `__bounds_proven` (safec.h)
gets no run-time bounds checks. Every access in it must be proven in bounds
when it is compiled; one that cannot be is an error that shows the check to
write. Every other function is unchanged: same diagnostics, same run-time
checks.

Bounds fall in three categories:

| Where | What happens to an access Safe C cannot prove |
|---|---|
| no check: `__unsafe`, or code not compiled with Safe C | nothing; the access is not checked |
| run-time check: ordinary Safe C code (the default) | a check that stops the program |
| compile-time check: a `__bounds_proven` function (the only way to require it) | a compile error naming the check to write |

```
error: Safe C cannot prove 'i < n' for 'v[i]' ('v' holds 'n' elements)
note: check it first, for example: if (i >= n) return -1;
```

History: the prover was first written (2026-12-03, branch `static-bounds`) as
the default for all of `-fsafe-c`, with `_Pre`, `_Post` and `_Invariant`
contracts. It went back to a branch the same day. This version keeps the
prover, drops the contracts, and turns it on per function.

Since then C has its own prover (SemaSafeCCore.cpp, core-language.md), with
the contracts back. The prover this page describes (SemaSafeCBounds.cpp) proves
C++ container accesses. How functions are marked, the errors and the CodeGen
backstop are the same for both. Contracts are proven in every C function, also
in one that keeps its run-time checks: it may call a function that relies on a
`_Pre`, or write a field an `_Invariant` names.

## Spelling

`__bounds_proven` is a macro in safec.h (both copies), like `__unsafe`. Under
Safe C it expands to `__attribute__((annotate("safec_bounds_proven")))`, the
same way `_No_bounds_checks` is spelled; elsewhere to nothing, so other
compilers see no unknown attribute. The compiler reads only the annotation
(`safec::boundsProven` in clang/AST/SafeCTypes.h), never the macro name.

## Model

- Every place CodeGen emits a bounds check (`EmitBoundsSafety{Trap,Bounds,
  Range}Check` and their callers in CGExpr.cpp, CGExprAgg.cpp,
  CGExprScalar.cpp, plus Safe C's own: ctype range, libc call sizes) is a proof
  obligation in a marked function.
- Sema (clang/lib/Sema/SemaSafeCBounds.cpp, run from AnalysisBasedWarnings so
  `-fsyntax-only` runs it) finds each obligation in a marked function and tries
  to prove it over the CFG. Proven: recorded in
  `ASTContext::SafeCBoundsVerdicts`, and CodeGen emits no check. Not proven:
  the error above.
- In `__unsafe` code inside a marked function an unproven access is not
  reported and keeps its run-time check.
- Backstop: in a marked function, CodeGen reaching a check the prover did not
  record is an error ("unproven bounds check reached code generation", a
  compiler bug), never a silently dropped check.
- A block inside a marked function is not analyzed and keeps its checks
  (CodeGen keys on `CurCodeDecl`).
- Proofs come from the source only: independent of optimization level.

## Prover

Flow-sensitive over the CFG. Facts are difference constraints `x - y <= c`
between integer locals, parameters, field paths, ghost variables for the offset
and count of local pointers, and derived variables for sums and differences of
two values. Values are mathematical integers: signed arithmetic of int rank or
more is exact because Safe C traps signed overflow; unsigned arithmetic only
where the facts show it does not wrap.

- Sources: constants, unsigned types, array sizes, `__counted_by` and
  `__sized_by` counts, branch conditions on the edge taken, loop conditions,
  `x % n`, `x & m`, casts to `unsigned char`, VLA sizes, `calloc(n, size)`, a
  `__single` pointer made wide (one element), `c ? a : b` (each arm sets a
  variable the join keeps).
- Loops: facts at the head are those stable across the back edge.
- Strings: a null-terminated pointer a branch showed is not at its
  terminator may step once; `__null_terminated_to_indexable(p)` shares a
  length with `strlen(p)`; `snprintf` into a local array leaves a terminator
  while its result is not negative; a string literal holds its terminator.

### Library facts

For a function declared in a system header (by name and parameter count):
`read`, `pread`, `recv`, `recvfrom` return at most their count and at least
-1; `fread` and `fwrite` at most their element count; `strnlen` at most its
limit; `getc`, `fgetc`, `getchar` and their `_unlocked` forms return -1 to
255. Each holds for glibc, musl, picolibc and Apple's libc.

### What a call or store kills

- A call to a C library function known to write nothing (`strlen`, `memcmp`,
  `malloc`, `free`, ...) kills no path; one known to write only through its
  arguments (`memcpy`, `memset`, `snprintf`, `strtol`, ...) is a store of each
  non-const argument's pointee type. Any other call kills every path reached
  through a pointer.
- A store that writes any scalar kills the paths of every integer size; one
  that writes only pointers kills none (Safe C bans pointer and integer
  punning). A narrower store can change part of a wider field
  (`((int *)&v->len)[1] = 1`), so size does not decide (holes/audit/s07).
- A field of a local struct whose address is never taken survives stores
  through pointers and calls.
- A store into a local that only ever held null or a fresh allocation leaves
  paths rooted elsewhere.
- `_Take(lv)` kills the count of lv.

## Obligation kinds

| Kind | Where | Must prove | Error key |
|---|---|---|---|
| Subscript | `v[i]` on an indexable pointer or array | `0 <= off + i*size` and `off + (i+1)*size <= count` | `bounds-subscript` |
| Deref | `*p` on an indexable pointer | the element at `p` is inside the bounds | `bounds-deref` |
| Member | `p->f` on an indexable pointer | the whole struct at `p` is inside the bounds | `bounds-member` |
| ToSingle | indexable to `__single` | one whole element at the pointer is inside | `bounds-single` |
| ToIndexable, IndexableArith | to or on `__indexable` | the pointer is not below its lower bound | `bounds-indexable` |
| BoundsCheck | calls with `__counted_by`/`__sized_by` parameters, libc sizes, count assignment | the buffer holds the size or count given with it, whose `*` and `+` do not wrap | `bounds-call`, `bounds-count-assign`, `bounds-count-wraps` |
| FlexCount | assignment to a flexible array member's count | the new count fits | `bounds-flex` (never proven yet) |
| Ctype | argument of `<ctype.h>` functions | `-1 <= c <= 255` | `bounds-ctype` |
| TermStep | `p++` on a `__null_terminated` pointer | `*p` is not the terminator | `bounds-term-step` |
| TermAssign | write through a `__null_terminated` pointer | the terminator is not overwritten | `bounds-term-assign` (never proven yet) |
| TermFromIndexable | indexable to `__null_terminated` | a terminator lies inside the bounds | `bounds-term-from` |

## Gaps

- No contracts: an index passed in by a caller needs a check in the function
  (RFC: `_Pre` is a possible later step).
- `x + y <= c` of two variables is not kept (the domain is differences).
- FlexCount and TermAssign are never proven.
- Only bounds checks: null, signed overflow, division by zero and shift range
  traps stay in a marked function.
- C only: Safe C++ containers are not covered.
