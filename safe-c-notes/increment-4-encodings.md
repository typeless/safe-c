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

## c10, a pointer held in a cell across a join (draft 2026-12-17)

Problem: at a join, a cell whose arms hold different terms gets a
name (SemaSafeCCore.cpp `join`, `nameFor`), and the join gives a name
integer facts (difference bounds against its arms' terms and
constants) but no pointer value. A check on a pointer read from such a
cell has no bounds. A temporary probe at `inst(Check)` (run once over
the census at 62c5d72 and removed) attributed the 14,054 lost keys:
5,852 check a pointer whose term is a join name (2,699 deref, 2,530
member, 599 to-single, the rest subscript); 1,252 have no value at all,
most a conversion's `narrow` of such a name (`c ? p : q` converted to
`__bidi_indexable`); 5,588 are not a pointer's bounds (3,754 call-site
conditions, P4; term-from-indexable, inv-write, term-step, ctype,
pre); 899 have bounds that do not reach (`within`); 463 are a
may-be-null value with no test.

Samples: `int *p = y ? &y : u; *p` (attack4 a-25); `for (q = &a; q;
q = q->up) use(q->v)` (a-39); cJSON's `while (tail && tail->next) tail
= tail->next;` (cJSON.c:379); `T *_Nullable n = 0; ... n = calloc(...);
if (!n) ...` (F6's 6,268 null-then-assigned keys).

Requirement: core-language.md:469-471, zero lost keys with ownership
on; soundness against the semantics (:190-191).

Facts:
- G1. Lean needs no rule: an assertion is any predicate on the state,
  and `OkT .br` asks the target's assertion of each arm, so a join's
  assertion may be any predicate every arm implies; a hull of the arms'
  pointer values is one. The obligation is the C++ instance (D1).
- G2. A name is not a register, so a value for it lives in the State,
  per block and per fixpoint sweep, as the difference bounds do.
- G3. The arms' pointer values are relative to their own terms (offset
  from the pointer, size from the pointer); arms may point into
  different objects, so only the relative shape joins: offset interval
  hull, size the least of the arms' sizes when each is a constant.
- G4. An arm holding constant 0 is null; an arm whose value is
  null-or-bounds is non-null only where its term is in that arm's
  non-null set (c9).
- G5. A loop head joins the entry arm with back edges whose names are
  the head's own (`isNameOf`), so a value for a name must reach a
  fixpoint (widening, as `widenAt` does for the bounds).

Candidates:
- J-A, a State map from a name to a pointer value. At a join, each
  arm's held term gives its value in that arm (its PointerValue, a
  null-or-bounds value with the arm's non-null set deciding, constant
  0 as null); the name gets the hull: a PointerValue when no arm may be
  null, else a null-or-bounds value guarded by the name itself, and the
  name enters the joined non-null set only when every arm shows its
  term non-null. Equality, join and widening carry the map; a loop
  head's name drops its value and its non-null mark when a sweep
  changes an arm.
- J-B, the type's own fact for a `__single` cell only: a name whose
  cell type is `T *__single` gets null-or-`sizeof T` (link 6), with no
  arm values read. Reaches no `__bidi_indexable` local, which is the
  default for a local pointer under -fbounds-safety.
- J-C, a phi in the core: the lowering gives a join block an explicit
  `r := phi(a, b)` per cell the arms write differently, and the prover
  rules for it read the arms' register values. A new core form (C2:
  added only where a construct cannot lower without it) and a Lean
  step.

Open: the RED pair (a test before a loop, an advance inside with no
new test, then a use: rejected; a walk tested in the loop condition:
proven); whether the 1,252 no-value keys follow from J-A through the
conversion's narrow; whether the parson count range (c9's open item)
rides on the same guard.

### c10 after attorney round 8 (2026-12-17)

The attorney judged J-A over J-C (C2, core-language.md:49-53: a join
lowers as stores, so a phi form is not needed) and J-A over J-B (the
removal condition, :470-471: cJSON.c:2550 `after_inserted->next` reads
a `__bidi_indexable` cell, which J-B does not reach). J-A was
OVER-BUILT by one element and its guard rule unsound; J-A as revised:

- J1. A State map from a join name to a value, held where `valueOf`
  reads it.
- J2. Each arm's value for its held term is read through `valueOf`,
  so an arm whose may-be-null value has its guard in that arm's
  non-null set reads as a plain PointerValue.
- J3. The hull: offset interval hull; size the least constant size.
- J4. The name's value: a PointerValue when every arm reads as one; a
  null-or-bounds value guarded by the name itself only when every other
  arm holds constant 0 or a may-be-null value one of whose guards is the
  arm's held term itself (restated after round 9, below); any
  other arm (no value, a nonzero constant, `p + k` of a may-be-null p)
  gives the name no value. The attorney's counter-example for the
  dropped condition: `T *q = c ? g : p + 1; if (q) q->v` with p null
  at run time gives q = sizeof T, non-null, out of every object.
- Cut: J5 (the name entering the joined non-null set when every arm
  shows its term non-null); J2 and J4 already give a plain PointerValue
  there, and the set's only reader reads it for a null-or-bounds value.
- J6. State equality compares the map (the fixpoint compares States).
- J7. A later join carries the map entries of other blocks' names.
- J8. At a loop head, a name whose hull changes between sweeps loses
  its value for the rest of the run, so the map cannot oscillate and
  the fixpoint is reached (a failed fixpoint drops every verdict).
- J9. The kill rule, at one site: before a join, a block's own names
  leave every arm's non-null set and map, except where an arm's cell
  still holds the name and J2 reads it (one fix at the enforcement
  point, C9's rule, core-language.md:73-74). Today the facts have that
  filter and the set has not, safe only because no name enters the set.
- J10. `nullTested` admits a name, so `if (q)` and a loop condition on
  a joined cell mark it.
- J11. `widenAt`'s names follow J8.

Open choice ch3, for surface-compare: the map in each State (J1, J6,
J7) against one table per name beside `Values`, written at the name's
join with a change flag. Valid states of a name's value: held by its
cell on every path since its block; dropped for the run.

RED set, before the build: the attorney's `c ? g : p + 1` case
(rejected); a walk tested in the loop condition (proven); a test before
the loop, an advance with no new test, then a use (rejected); a
`c ? &y : u` join (proven, a-25's shape); cJSON.c:2550 rechecked as
lost at HEAD.

### c10 after attorney round 9 (2026-12-17)

J4, J8, J9 and J10 are JUSTIFIED; J11 is withdrawn into J8 (a name
`widenAt` creates has a map entry only when the join wrote one). Settled
by the round's findings:

- J4's guard condition, restated: an arm may be may-be-null only when
  its held term is among its own value's guards: a narrow's result, or a
  loaded register its `assume bounds_or_null` guards by itself (the
  cJSON.c:2550 case). The prover's zero-step add rule (the result
  joined its own guards whatever the source's guards held) was unsound
  for `add (p + k), 0`; no lowering emits a zero-step pointer add, so
  attorney round 10 judged a conditioned push over-cited, and the push
  is removed: an add's result carries the source's guards only.
- J7: a later join keeps another block's name entry only when present
  and equal on every arm, the rule the non-null set uses.
- J8: "changes" is a present entry replaced by a different one;
  absent to present is not a change (a loop head's name gets its first
  value one sweep late). The record of dropped names lives beside
  `Changes`, where `fixpoint` compares `In[B]`, outside the State,
  because `join` rebuilds the State from the arms each sweep. The facts
  widen after two changes; a pointer hull has no widening target short
  of no value, so J8 drops on the first change, and a `p++` walk gets
  no value (no cited key needs one).
- J9's order: read every arm's held terms (J2) first, then strip the
  block's own names from each arm's set and map.

Open: ch3 (surface-compare dispatched).

### c10 ch3 verdict (surface-compare, 2026-12-17)

Verdict: T, one table from a name to its value beside `Values`, over M,
a map in each State; ledger totals T 3, M 6 (M: two States holding
different entries for one name, the drop record outside the State
coupled to the join's writer, the carry, a fourth own-name filter, the
hand-written State equality, a map change bringing the facts' widening
forward; T: a stale entry for a name `widenAt` renames to with no hull,
the change flag, `In`/`Out` equality no longer covering what `valueOf`
reads). The deciding fact: a name's value has no writer that depends on
the path; a test feeds the non-null set only, and J3's hull keeps no
term, so the value holds of every content the name denotes, as
`Values[R]` does for a register. Only the name's non-null mark (J10)
depends on the path, and it stays in the State. G2 ("a value for it
lives in the State") is withdrawn; core-language.md's "a name, which
has no pointer value, so no pointer hull is needed" is overturned by
c10. J6 and J7 leave the design; T2 (a change flag read by `fixpoint`)
replaces J6.

Settled for the build:
- An entry is unset, held, or dropped. Dropped absorbs. A hull with no
  value leaves an unset entry unset (an arm may lack a value only
  because another name is still unset this sweep); a held entry
  replaced by a different hull, or by no value, is dropped, at any
  join (J8 generalized off loop heads: one rule, and an entry that
  changes off a head can only lose a key, never prove one).
- One writer: the join's hull of its arms' held terms; `widenAt`'s
  rename of a cell to a name hulls the two operands it renames from
  (the old and the new State's), through the same writer, so a renamed
  name has no stale entry (T1).
- Each write that changes an entry sets the flag; `fixpoint` reads it
  as a change of the sweep. Recording runs no join and reads the table
  of the last sweep, which wrote nothing.
- Residual: the hull laws (an upper bound of each arm; order-free;
  dropped absorbs; a repeat sweep writes nothing) are properties of
  the writer; the entry grid {unset, held, dropped} x {hull equal,
  hull differs, no value, rename} is enumerated in the RED set's unit
  cases where a source program reaches them.

## c11, ranges of `/ % & << >>` (draft 2026-12-17)

Problem: the core prover gives an `op` result a range only for `add`,
`sub` and `mul` (SemaSafeCCore.cpp `inst(const Op &)`); every other
arithmetic op gives no value, so an index `x % 10`, `x & 15`,
`(1 << n) - 1` or `i / 2` has none and its check is lost. Lean `Op`
has the same three constructors (BoundsCore.lean:38). The old prover
has a rule for each (SemaSafeCBounds.cpp `binop`, :3821-3888). In the
c10 census (tmp.BCxwGK1f4k) 15 of the 382 distinct lost subscript
keys have one of `% & << >> /` in the index expression (read from the
source at the key's column; 8 of them in the static-bounds lit file);
an index computed by such an op on an earlier line is not counted.
The static-bounds lit file
loses `a[x % 10]`, `b[x & 15]`, `t[(1 << need) - 1]`,
`t[(int)(val & ((1L << need) - 1))]`, `t[1 << (n - 1)]`, `a[i / 2]`
(safe-c-static-bounds-accept.c:50-73).

Requirement: core-language.md:469-471, zero lost keys with ownership
on; soundness against the semantics (:190-191).

Reference (the old prover's rules, which the core's must reach):
- R1. `x % y`: `x % y ≤ y - 1` when `y ≥ 1`; also `0 ≤ x % y ≤ x`
  when `x ≥ 0`.
- R2. `x & m`, either operand: `0 ≤ x & m ≤ m` when `m ≥ 0`.
- R3. `c << n`, constant `c ≥ 0`, `n` in `[lo, hi]` with
  `0 ≤ lo`: `[c << lo, c << hi]` when `c << hi` is at most the type's
  maximum.
- R4. `x / c` with `c ≥ 1`, and `x >> c` with `c ≥ 0`: `0 ≤ r ≤ x`
  when `x ≥ 0`, and `r ≤ ⌊hi(x) / c⌋` (`⌊hi(x) / 2^c⌋`) for a
  constant `c`.

Facts:
- H1. C `/` and `%` truncate (C11 6.5.5p6): Lean `Int.tdiv`,
  `Int.tmod`; a zero divisor and `INT_MIN / -1` are UB, so `apply`
  gives none for a zero divisor and the wrapped quotient otherwise.
- H2. Lean core has no `Int.land`; `x & y` in the model's one width
  `2M` is `wrap` of `Nat.land` of the two residues mod `2M`;
  `Nat.land_le_right` gives R2 when `0 ≤ m < M`.
- H3. `<<` of a negative value or by a count outside `[0, width)` is
  UB (6.5.7p3-4); R3 needs only `c ≥ 0`, `n ≥ 0` and no wrap.
- H4. R1's `x % y ≤ y - 1` and R2's `x & m ≤ m` and R4's `r ≤ x` are
  difference facts between registers, as `add`'s shift is; the
  intervals alone reach a constant divisor or mask only.

Candidates:
- K-A, intervals only: each op's result gets the interval R1-R4 give
  from the operands' intervals; no difference facts. Reaches constant
  divisors and masks (`a[x % 10]`); misses `a[i % n]` with `n` the
  count.
- K-B, intervals and difference facts: K-A plus, where the bounding
  operand is a register term, the difference fact `r - y ≤ -1` (R1),
  `r - m ≤ 0` (R2), `r - x ≤ 0` (R1, R4), as `shift` adds `add`'s.
- K-C, one Lean `Op` constructor per op with one interval lemma each,
  against a single `Op.bits` constructor with a table of laws.

Each of the 15 keys reaches with K-A: `x % 10`, `x & 15`, `i & 1`,
`i & 63`, `f(...) & 1`, `a[1] & 1`, `i / 2`, `t >> 4` bound by a
constant; `(1 << need) - 1`, `1 << (n - 1)`, `(1U << n) - 1` by R3
from the count's interval; `val & ((1L << need) - 1)` by R2 from the
mask's R3 interval `[0, 8191]`. None has a register divisor or mask.

Open: whether any key outside the 15 needs K-B over K-A (a non-constant
divisor or mask); whether `|` and `^` need a rule (the old prover has
none: `binop` gives them only the type range).

### c11 after attorney round 1 (2026-12-17)

The attorney ruled the draft OVER-BUILT with counter-design K5:
prover clauses R1a (`x % y ≤ y - 1` under `y ≥ 1`), R1b (`0 ≤ x % y`
under `y ≥ 1` and `x ≥ 0`), R2, R3, R4 (`0 ≤ r` and the floor bound
for a constant divisor or count), and the difference facts D1
(`r - y ≤ -1`) and D2 (`r - m ≤ 0`); no Lean constructor, with
core-language.md's gap row for these ops restated beside the verdict
(:1311-1314 permits a slice or a stated gap). K-B over K-A is
required: 11 lost keys need a register bound (map.h:57-112 `i = h %
cap` into `__counted_by(cap)`; parson.c:625-626 `ix & (cell_capacity -
1)`). R1c (`r ≤ x`) and D3 are cut; K-C's choice is uncited, and moot once
the Lean slice is cut.

Findings the next revision must answer: the draft's 382 is 820
distinct lost subscript keys (808 locations), and 27, not 15, have an
op in the index (12 more in lz4, lz4/test.c, heatshrink, stb_image);
an op with no rule gives no value, not its type range, while the old
prover gives the type range; a premise the facts do not show has no
stated result; `unsigned x % 10` is negative in the one-width model
for x ≥ 2^31, so a Lean slice would need unsigned ops. Parked: c11
reaches 38 keys, and the loop fix (Ne prune) goes first.

## c12, the count of a field read through a held cell (2026-12-17)

Problem: the largest lost group after the strlen commit was text.h:72
and :74 (str_trim, 40 keys each): `if (b < s.len) return s.p[b];` on
a `struct str` passed by value. A load of a held cell is the held
operand (core-language.md, "`load` of a held cell"), so the use's
`assume bounds(load, len) count` named a term another block defines,
which increment 3's source rule refuses.

Candidates:
- A: after the havoc of a record's leaves at entry and after a call,
  each counted pointer field gets a fresh value, `assume bounds(v, n *
  K) count`, and a store. Built and measured: 255 lost keys gone, none
  new. Lost under A, accepted programs: a join of different values
  (`r = s; if (c) r = trim(s); r.p[b]`) and a value reassigned on a
  loop's back edge (tsort.c:91). Lost under A, programs rejected for
  another reason: a copy from memory, a nested field, a global, an
  uninitialised local.
- B: the state records the term's bytes from the use's own assume,
  kept until the term or its size is redefined, joined by
  intersection as NonNull is.

Verdict (surface-compare, 2026-12-17): B, for a domain that lists a
struct value reassigned in a loop as valid; the totals tie, A's misses
are lost keys the lowering cannot reach (a join), and B's are sites
where a miss gives a wrong proof, each with a NonNull or ZeroWithin
sibling. Design attorney rounds 3 to 5: a join name may be a key; the
or-null assume is covered by reading the entry as null-or-bounds
guarded by its own term; the term's own pointer value reads first,
since an entry that won lost `w[i]` after `struct str c = {w, 4};
c.p[0]` (8 bytes replaced by 4). Lean first: `Cond.bounds_frame`.

Result: against the strlen commit, 277 lost keys gone (A: 255),
none new, 0 crashes; one-sided unproven 38 to 37; 35 gained keys,
all in rejected fuzz programs, from the C9 `single` assume on a
call result's `_Nullable` field (core-language.md, increment 3; lit
`last_value`). A first reduction of them kept only dead code where
`d` holds null, which gains without this rule; reducing on the
difference with the rule switched off found the field. A census on an
intermediate build lost 4 keys in fz-16-19.c, a rejected program:
`v.p` and `b` only ever hold null, and the entry read before the
facts' exact 0; the facts now read first (lit `always_null`).
