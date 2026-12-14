# Array contents: a bound on every element (design note, 2026-12-14)

Status: built 2026-12-14; stb_image 452 to 418, as predicted (design
attorney: OVER-BUILT, then cut to E1a). Decision: E1a with constant
bounds only; E1b dropped; E2 dropped and replaced by its own row with
the probed cause (below).

## Review result

- E1a closes 35 sites, not 27: a stand-in test on `n` at each of the four
  reads closes 31 `img_comp[n]` subscripts and the 4 calls (452 to 417)
  and opens none. Alone it opens the store at 3226 (`which < 4`), which
  needs the P2 fact. Conditions name constants only: the one site that
  needs another field (parson, `cells[j] < item_capacity`) is outside
  this element. `order[]` is new syntax (`[]` in a condition does not
  parse today), so the form goes to the surface comparison before it is
  fixed (closing-fact-gaps.md, Phase 2 onward).
- E1b closes no counted site: the store and the reads are in different
  functions, and a call kills facts reached through pointers.
- E2's cause is refuted. The loop head keeps a relation between a local
  and a field today: a read of the field after the call and before the
  loop makes the copy prove, and in stb_image a read of `s->img_n` before
  the loop at 3220 closes the 4 lines (452 to 448). The fact missing is
  the field's invariant in the state before the loop: the invariant is
  added at a read, and the first read is in the loop's own test. This is
  its own row (4 lines; rows of 4 or fewer are left out of the order),
  and E1a needs it for 3226.
- 12 more errors on the same lines need bounds on `ha`, `hd` and `tq`,
  fields of an `img_comp[]` element, whose stores precede their tests
  (3224, 3225, 3288); `order[]` does not reach them.
- An array field's address: static-bounds.md, Invariants, rule 5 says a
  named field's address is never taken; an array field decays to a
  pointer, so E1a needs that rule for arrays (in stb_image `order` is
  never used as a pointer).
- Not taken: wrapping each element in a struct with today's `_Invariant`
  (`typedef struct { int v; } _Invariant(0 <= v && v < 4)`), with the
  four reads through a pointer to the element, closes the 35 with no
  prover change (452 to 418, and 413 with the P2 fact). It changes the
  field's type and its five uses. port-specification.md, Edit classes,
  class 4 allows "Two rewrites the prover can follow with no change in
  behavior, and no others": an index stepped in place of a pointer, and a
  struct with an invariant built by an initializer, which is creation by
  an initializer list (static-bounds.md, Invariants, rule 3); the wrapper
  builds nothing by an initializer, since its elements start as the zero
  fill of the enclosing struct. It is not class 1 either: class 1 puts an
  `_Invariant` on a declaration the port has, and the wrapper also edits
  the field's type and its uses. A mask `& 3` at each read (452 to 417)
  is a rewrite outside class 4's two, and it turns an out-of-range read
  into a wrapped index. A test at each read
  (class 3) is a test that never fails, which the user's decision below
  the edit classes leaves unproven.

## Form (surface comparison, 2026-12-14)

Verdict: F1, `_Invariant(0 <= order[] && order[] < 4)`, over a bound
variable (`_Each(k, ...)`, which F1 dominates) and a field attribute
(`__elements_in(0, 4)`, which needs every reader of "this struct has an
invariant" to learn a second source: SemaSafeCBounds.cpp `invariantOf`,
`safeCInvariantIn`, zero creation, and SemaCast.cpp's plain-data test).
F1's own costs: `[]` parses only inside `_Invariant` (ParseExpr.cpp, the
`[` branch; ParseDecl.cpp sets the mode for `_Invariant` the way it sets
`SafeCContractResult` for `AT_SafeCPost`);
the condition reader rejects an element against a field or another
element, and `[]` after anything but a field name; the leaf cast in the
condition reader takes a subscript.

The tests the element must pass, from the same comparison:

- Stores: `=`, compound assignment, `++` and `--` on `a[i]`; for
  `0 <= a[] && a[] < 4`, stores of -1, 0, 3 and 4.
- Two places where an element store could pass with no error, each
  pinned by a test: a comparison with no source text is reported as
  nothing (`reportContract`, `!C[I].Src` returns no location), and a
  condition whose atoms do not use the stored leaf is skipped
  (`proveCond`'s `Only`).
- Reads: `n = z->order[k]` adds the bound with no path. Reads through
  an element of another array (`a[j].order[i]`) get no fact, as for
  scalar fields (static-bounds.md, Invariants); no counted site needs
  them.
- Address (rule 5 for arrays): `&z->order[i]`, `&z->order`, and the
  array's decay (argument, assignment, arithmetic, `memset`, `memcpy`)
  are refused; today only `&s.field` is.
- Creation: zero fill; initializer lists with explicit elements, a
  filler, designators, and an implicit zero array.
- Refused field types: an array of structs, a 2-D array, a flexible array
  member, a volatile or atomic element.
- Cross-file: two declarations with different element bounds do not link.
- Lean (R6): done in `safe-c-lean/SafeC/Bounds.lean`. The state gains
  array contents (`St.mem`), with `load` and `store` and a predicate `I`
  per array. `sound_inv` shows that a checked program has no UB and keeps
  `Inv I`, the bound on every element, calls included, given `Inv I` at
  entry. `need_storeProved` shows that a store the bound refuses
  reaches UB if accepted, and `need_inv` that the entry hypothesis
  cannot be dropped. It is a statement about a bound per array, not
  about a struct field. It assumes, and does not prove, the three things
  the compiler must give: creation establishes the bound (zero fill,
  initializer lists); no pointer reaches an element (address, decay);
  no library writes the array. Those are the creation, address and
  `memcpy` rows of this grid.

## Prediction

Measured before the build, on stb_image at 452: the element alone gives
418 (it closes the 35 and opens the store at 3226, `which < 4`); with the
field's invariant in the state before the search loop (its own row) it
gives 413; `other` stays 0, because only stb_image's `order` will carry an
element bound and the port never uses it as a pointer, so no port meets
the new address refusal.

## Problem

Counted at ee7453d (closing-fact-gaps.md, Phase 2 step 1, the `gone`
table and the loop-row table):

- P1, stb_image's `z->order[]`, 27 sites. `n = z->order[k]` indexes
  `img_comp[n]` (2983 and 3053 groups, 23 lines), and `n` is passed to
  `stbi__jpeg_decode_block` and `stbi__jpeg_decode_block_prog_dc`, whose
  `_Pre(0 <= b && b < 4)` the calls at 2955, 2986, 3024 and 3058 do not
  prove (stb_image/PORT.md, second edit). Every value stored in `order`
  is below 4: the one store is `z->order[i] = which` (3226), after a
  search with `which < s->img_n` and `img_n <= 4` (stb_image's fifth
  edit).
- P2, the store's own fact, 4 lines plus the store. After
  `for (which = 0; which < s->img_n; ++which) ... break;` and
  `if (which == s->img_n) return 0;`, `which < s->img_n` is unproven
  (3224, 3225). A reduced copy proves the same code with a local `n` in
  place of the field, and with `>=` in place of `==` after the loop; with
  the field and `==` it fails, and the census drops the fact at the loop
  head (`carried`): the relation between a local and a field path is not
  kept across the loop head.
- Not in this element: parson's `cells[j] < item_capacity` (2), whose
  bound is another field that a grow changes, so each grow must re-prove
  every element; loops ended by a sentinel (11) and walks to a NUL (8),
  which need a fact on where a value is, not a bound on every value.

## Requirements (the corpus)

- R1, R3, R6, C, G, Order: as in products-element.md, Requirements, from
  closing-fact-gaps.md, Requirements and Phase 2 onward.
- R2 (closing-fact-gaps.md, Requirements): "array partitioning and content
  domains" are in the element list.
- The Phase 2 element table row "Facts on array contents (every `a[k]`
  below n), as a domain or an annotation form, chosen in its design note".
- static-bounds.md, Invariants: how a field invariant is kept sound (each
  store proven, creation zeroed or initialized, no byte writes).
- port-specification.md, edit class 1: contracts go in the source or the
  types file; the user's decision of 2026-12-14 bars tests that never fail.

## Candidates

- E1a. An element invariant: `_Invariant` names an array field's elements
  (for example `_Invariant(0 <= order[] && order[] < 4)`). Each store to
  an element is proven to keep it, as a field store is today; a read of
  an element adds it. Creation follows the field rules (zero satisfies
  `0 <= x < 4`).
- E1b. A content domain: the prover keeps, for each array field it tracks
  by path, one interval for all elements, from the stores it sees. A
  store in another function, or a call that may store, makes it unknown;
  in stb_image the store (3226) and the reads (2944-3047) are in
  different functions with calls between, so E1b closes none of P1
  without a summary of every store in the translation unit.
- E2. The loop head keeps a relation between a local and a field path
  when the loop body does not write the field and calls nothing that may
  write it (P2).

## Open for the review

- Whether E2 is part of this element or its own (4 lines, and the store
  that E1a needs).
- The grammar of E1a: `order[]` in an `_Invariant` is a new form; which
  conditions it allows (constants only, or other fields).
- The Lean statement: E1a needs the heap model the plan names
  (closing-fact-gaps.md, Phase 2 onward: "objects with integer fields and
  a length"), extended with array fields.
