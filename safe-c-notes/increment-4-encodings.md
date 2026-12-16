# Increment 4: encodings

The cut-over criterion (core-language.md, approved 2026-12-16): the old
prover is removed when every difference is listed with its cause, no
lost key remains with ownership on, and each gained key is checked
against its Lean rule.

## c9, a pointer that may be null (draft 2026-12-17)

Problem: in the census at ed9a94f (ownership on), 24,701 of the 41,336
lost keys have a base declared `_Nullable`. By the base's initialiser
(corpus only, a regex over the declaration, an estimate): an allocator
result 16,576; null, then assigned 6,268; `_Take` 736; a field 487; an
uninitialised local or a parameter 193; another call 160; other 61. A
further 6,218 corpus keys have a base not declared `_Nullable` and 536
were not parsed.

Facts:

- F1. The old prover proves `c->v` for `struct node *_Nullable c =
  find();` with no null test (n1.c, nullability checking off): it reads
  the bounds the conversion gives, not a null test.
- F2. CodeGen gives a `__single` converted to a bounded pointer `{p, p,
  p + sizeof T}` for every p, null included
  (EmitBoundsSafetyPointerConversion, CGExprAgg.cpp). A promotion with
  `getNullCheck()` (an `_or_null` count, such as calloc's
  `__sized_by_or_null`) gives a null pointer when its source is null and
  the counted bounds otherwise (CGExprAgg.cpp:526-537).
- F3. In the Lean model null is `.int 0`, `bounds p n` is false for it,
  and `narrow` of a value that is not a pointer is UB
  (BoundsCore.lean:169-171). An `assume bounds(v, n)` at a nullable
  value's definition is false on its null runs, and a `narrow` there is
  UB on them.
- F4. The lowering makes a null-checking promotion an unknown call (the
  calloc case lowers to `call unknown<BoundsSafetyPointerPromotionExpr>`;
  SemaSafeCCore.cpp lowerPromotion, the `!Inner->getNullCheck()` guard).
  The prover records nothing from a pointer null test: `compare` returns
  true for `ne` (SemaSafeCCore.cpp:3317), and `if (!n)` arrives as `%c =
  eq p, 0; cond_br ne %c, 0`, a comparison as a value.
- F5. ddd8280's conversion narrow, and every `narrow` whose source may
  be null, is UB in the model on a null run; the C++ prover leaves such
  a result without bounds, so no verdict depends on it, but the C++
  prover is not an instance of the model there.

- F6. Of the 24,481 lost keys with a `_Nullable` local base, 74 sit on
  a line where the same run reports a nullability error (44 allocator
  results, 30 others): an untested use, which no candidate reaches and
  the program is rejected for. The rest follow a null test. Of all
  41,338 lost keys, 30,922 have a local base and one access step (`n`,
  `n->v`, `*n`, `n[i]`), 7,850 pass through a call or a cast, 669
  through a field or element, 1,897 other (regex over the key text).
- F7. A null test held in a variable (`ok = p != 0; if (ok)`) occurs in
  6 corpus files, all attack programs; `if (!n)` occurs throughout
  (al.c: `n->v` lost after `if (!n) return;` on a calloc result).

Requirement (core-language.md:469-471, zero lost keys with ownership
on): a check on a value of one of two sources is proven where the path
shows it non-null and its non-null bounds are stated:
- S1, a `__single` that may be null (a `_Nullable` declaration),
  converted or used. CodeGen's converted bounds hold on null too (F2);
  the model's null is `.int 0` (F3), so the model is stricter there.
- S2, a null-checking promotion (`__sized_by_or_null`, calloc): zero
  bounds on null (F2), so its bounds hold only off null.
The 74 untested keys of F6 are outside the requirement's reach: the
user decides whether "zero lost keys" counts keys in a program
nullability checking rejects.

Candidates:

- A (with the attorney's K1). Elements:
  - A1: Lean's `narrow` of `.int 0` gives `.int 0` (a change in place,
    no second form); every other non-pointer stays UB.
  - A6: a Cond `bounds_or_null(p, n)`, true when p is `.int 0` or
    `bounds(p, n)` holds; C++ `InBounds` gains the same choice, and a
    PointerValue may be "null or these bounds".
  - A3: a `_Nullable` `__single` at entry, from a call, or from a field
    load gets `assume bounds_or_null(v, sizeof T) single` where a
    `_Nonnull` one gets `assume bounds(v, sizeof T) single`; the
    conversion's narrow then carries the choice to its result.
  - A4: a null-checking promotion lowers as `assume bounds_or_null(p,
    n * k) count`, then `narrow` (A1 makes it defined on null).
  - A7, A8, A10, A11: State holds the terms the path shows non-null,
    from `cond_br` on `eq`/`ne` of a pointer with 0, intersected at
    joins; `within` reads a null-or-bounds value as its bounds only
    where the State holds its term.
  - L1: `!e` in branch position lowers as `cond_br eq e, 0`, as a
    written comparison does (SemaSafeCCore.cpp:1093-1104), so no
    comparison held as a value is needed.
  - Lean: the Cond constructor and the narrow step; the branch fact
    needs no rule (`OkT .condBr` gives each edge its condition).
  Reaches: a test on the local the use reads (F6's 30,922-shape), not
  a test through a field path or a call.
- B. Values as in A (A1, A6, A3, A4). In place of A7-A11, the lowering
  emits `assume ne p, 0 nonnull` before each check and each conversion
  the nullability analysis accepts as non-null, trusting its flow; this
  needs the analysis's per-use result as a shared API (c8's C4 shares
  declaration predicates only). Reaches every use the analysis accepts.
  One more trusted link.
- C (dropped): re-deriving bounds on the non-null arm needs bounds the
  reloaded value does not have (`inst(Narrow)` :3545); a bounded local's
  size is not in its type.

Not taken: A9 (a comparison held as a value: F7 finds no non-attack
case); a Lean rule for the branch fact (none is missing).

Open: whether the 669 field-path keys and the 7,850 call or cast keys
include null tests A cannot see; the share of the 6,218 keys whose base
is not declared `_Nullable`.

Verdict (surface-compare, 2026-12-17): A. Rule 1 does not separate A
and B; rule 2 does: B fetches the fact at each of 8 producer sites and
repeats the analysis's base walk, A reads it at `within` alone; rule 3
agrees: B's "accepted flow implies non-null in the run" is refuted by
the analysis's own call rule (NullabilitySafety.cpp:36-38, a variable
stays narrowed across a call that may store null), and B needs the
analysis's per-use result before the lowering runs (c8's C2). Totals 6
against 8. Within A, the State set over a non-null-by-edge-dominance
pass (5): the set keeps the per-block, per-edge shape of every other
fact (D1) and its three sites (`operator==`, `join`, the `define` kill)
each get a case; the dominance form rests on a lemma not yet proven and
loses a pointer tested separately on each arm of a join.

Settled with the verdict:
- A6 is its own alternative of the pointer value and of the assume's
  Cond, not a flag, so a reader not updated fails closed.
- A6's value names the term whose non-nullness discharges it: a sum
  `p + k` keeps the condition on p's term (`ne (p + k), 0` says nothing
  about p).
- The branch gate opens for a pointer `eq`/`ne` against 0 only;
  pointer comparisons stay out of the difference bounds.
- L1 names `!e`; other shapes (C++ `if (p)`, `!!p`,
  `__builtin_expect`) stay comparisons held as values and lose their
  keys.

Residual: in Lean, `bounds_or_null(p, n)` and `ne(p, 0)` give
`bounds(p, n)`, and A1's null case in `OkI.narrow` and the soundness
proof; the join of the set is intersection; per shape, a print-core or
census case; reassignment or escape between test and use rejected; a
load from a local whose address escaped has no held term, so F6's
30,922 includes keys A does not reach.
