# Closing the prover's fact gaps: plan (draft, 2026-12-13, decisions 2026-12-14)

Status: a plan, not built. Each phase gets its own design note before
code, as the census (dependence-census.md) and guarded facts
(guarded-facts.md) did.

## Problem

The ports have 964 unproven sites (dependence-census.md, Result). A site
is unproven for one of three reasons:

- No check in the source: nothing the source shows bounds the index, so
  the fix is a port edit that writes the check (static-bounds.md,
  opening; stb_image 6537, `revbuf[--revind]`, relies on the length of a
  chain in the `prefix` table, which no test in the loop states).
- Modeling gap: the prover assumes a larger program than the real one. No
  `_Pre` on a parameter, a call with no `_Post` or frame, or memory it
  does not track (array elements, globals) lets values in that cannot
  occur. Fixed by specification.
- Abstraction gap: an operator of the prover is weaker than the best one
  its domain allows, or the domain cannot express the set. Rows:
  transfer, join, widening, domain, bookkeeping. Fixed by stronger
  operators or a stronger domain.

The census does not split the 964 sites by reason. It prints a line at
570 of them (594 lines; 24 are in `__unsafe` code, where no error is
given). 435 lines end `never`, which names no cause; 156 end `merge`,
which does not separate a join, a widening, a merge past the state cap,
or a drop inside a loop; 5 end `call`; 2 lines have two endings. 394
errors have no line. The census counts kinds on the slices
(dependence-census.md, Result), but no element below has a count of the
sites it would close. (At the plan's draft; the Phase 0 result below now
splits all 964.)

## Requirements

- R1 (static-bounds.md, Gates): "the number of unproven sites per port is
  the progress number". The PoC goal is that count at 0 (static-bounds.md,
  Progress: "a port moves to static mode when its count is 0").
- R2 (user, 2026-12-13): "draft a plan to design and implement those
  elements to close these modeling and abstraction gaps". The elements
  are the rows of the reply before it: preconditions; a frame clause,
  with `_Writes` extended to name fields and globals and `killPaths`
  using it; ownership as a frame; global and module invariants;
  congruence and bit-field domains; wrapped intervals; octagons or
  zones on small variable packs; array partitioning and content
  domains; trace partitioning; widening thresholds, delayed widening,
  narrowing and lookahead widening; user loop invariants (R7); SSA form
  for locals; an SMT query as a fallback.
- R3 (static-bounds.md, Stated facts (removed); user, 2026-12-12): "If
  there needs a proof/fact, it should be provided by a dominating node
  (like a if control statement)".
- R4 (bounds-from-ownership.md, Open questions 1; the census's R3): "How many unproven
  sites in the ports and the corpus are path facts that a call or a store
  killed?"
- R5 (user's working rule, Root cause over workaround): "Diagnose the real cause
  before fixing; never patch by assumption."
- R6 (user, 2026-12-14): "Lean first", answering "A Lean proof before an
  element that keeps more facts".
- R7 (user, 2026-12-15): "user-stated facts for loop invariants shall be
  supported (But _Where is not the best keyword choice imo)". It reverses
  the 2026-12-14 exclusion and narrows R3 for loops: a fact the user
  states in a loop is proven, not assumed, and then holds where it is
  written. `_Where` stays removed as a statement anywhere
  (static-bounds.md, Stated facts (removed)). Keyword (user, 2026-12-15,
  "option 1 agreed"): `_Invariant`, whose position separates it from a
  struct's. Placement (user, 2026-12-15, "the body form agreed", after a
  comparison with SPARK's `pragma Loop_Invariant`): a statement
  `_Invariant(cond);` at the top level of the loop body, as in
  `for (;;) { c = next(); if (!c) break; _Invariant(i <= len); ... }`.
  It is proven where it is written, on the first arrival from the loop
  entry and on each arrival after a pass; it need not hold on entry to
  the loop or where the loop exits before it. Every pass of the loop
  goes through it (no `goto` around it).

Constraints the plan keeps: proofs come from the source only, and an
unproven access is an error that names the check to write
(static-bounds.md, Model and opening).

## Measure of success

The unproven count per port (`ports/census.sh`). A census line that
changes ending is not progress unless a count drops.

## Phase 0: measure (no change to verdicts)

Output: a table of the 570 port sites with a census line by reason and
gap row, and the 394 without one by skip reason, each reason mapped to a
next step: bounds the prover does not know to a Phase 1 annotation, a
kind or a check form the census does not cover to a census extension, no
CFG node to a hand read. Every later element cites its count from it
(R5).

1. `merge` split. Print which kind of merge block it is: a plain join, a
   merge past the state cap, or a widened loop head. The census records
   no cap merge today (`MaxStatesPerBlock`), so that kind needs a new
   record. At a widened head, iterate the loop from the entry state
   without widening for at most K passes (K set in its design note). A
   fact that dies within them is reported with D8's ending at the node
   that drops it: `call` for a call or a store outside the locals,
   `step` for another write. D8 carries a local write and does not test
   it as a drop, so a fact the loop's own writes break ends at the head
   (`carried` in D9), and no Phase 0 item names the loop's own write
   on a `carried` line. D8
   classes a call by its node, and the prover also drops facts at a call
   through kills that record no event (dependence-census.md, D8), so a
   `call` ending also prints whether a `killPaths` event is there; R4
   and the `callEffect` row count the ones that have it. A fact that
   holds for all K passes and dies at the widened head is either a
   widening loss or a site with no check in the source (stb_image 6537,
   `revbuf[--revind]`, is expected to keep `revind >= 0` for K passes);
   it prints one ending, and a hand read decides which.
   This is a new analysis, not a print.
2. `never` roots. Print the kinds of the slice's roots, the definitions
   in the slice with no definition before them: parameter, global, array
   element, field, call result, constant. The error's suggestion already
   covers parameters, fields and call results (static-bounds.md,
   Suggestions in errors); array elements and globals have none. For a
   root whose state holds a bound on it where it is defined, also print
   the first node on the slice after which the bound is gone, with its AST
   kind (a new analysis). Separating a transfer loss from a domain loss at
   that node is done by hand, by kind.
3. The 394 errors with no line. Print the reason the census skips each
   one: a kind it does not cover, bounds the prover does not know, a
   check with no `x <= upper(p) - p`, or no CFG node (the census decides
   this today and prints nothing).

No Phase 0 item tells a parameter root with no bound apart from a site
with no check in the source: Phase 1 does, when the callers do or do not
prove the `_Pre`. No item counts sites for the SSA or the SMT row, nor a
guard's loss, which also ends `never`; those rows are counted by a
prototype in their design notes, or stay unbuilt.

No element here closes parson 670-674: the fact `count < item_capacity`
holds on the path that compares it and never on the path through the
grow call, and a `_Post` names only parameters and `return`, not fields
reached through them (static-bounds.md, Conditions).

(The option was removed 2026-12-22 with the old prover.) Each change is
census-only, behind `-safe-c-bounds-census`, and keeps the
errors equal with the option on and off.

### Phase 0 result (2026-12-14, at 7e72ccc)

The 964 port errors by the census line at each one (dependence-census.md,
D9-D11), each line in the first row that holds, in the order below.
"Decided" says whether the census line fixes the gap row or a hand read
must.

| Census line | Sites | Gap row or next step | Decided |
|---|---|---|---|
| `skip bounds` | 305 | modeling: a pointer whose bounds the prover does not know; Phase 1 annotation, which closes only some (Phase 1 result) | yes (no function gave up or had no CFG) |
| `skip kind` | 89 | census extension: 44 terminator steps, 35 indexable arithmetic, 10 terminator searches | yes |
| `skip form`, `skip node` | 0 | | |
| `carried` | 128 | the loop's own write breaks the fact on the next pass, found without widening: transfer or domain, or no check in the source | hand read |
| `unbounded` | 18 | widening, or no check in the source (stb_image 6537) | hand read |
| `merge` | 8 | join or widening; the census did not decide | hand read |
| `call` | 2 | call effect: at cJSON 260 and parson 1529 the call before a `memcpy` of a terminated string (`allocate_bytes`, `new_bytes`) drops the fact; a `_Writes` on the callee would frame it (`killNulsMeeting` reads it today) | yes |
| `never` with a `gone` at a node | 69 | transfer or domain at that node, by its kind | hand read |
| `never` with `gone` only `before` a use | 105 | a loss on a path between a definition and its use, not located | hand read |
| `never`, `element` or `global` root, no `gone` | 99 | untracked memory, by root; all 99 also have a `param` root | by root only |
| `never`, other roots only, no `gone` | 141 | precondition, invariant or postcondition (Phase 1), or no check in the source | Phase 1 |
| total | 964 | | |

The 141 split by roots: `call field param` 51, `call param` 31, `field
param` 24, `param` 19, `constant param` 8, `call constant field param` 4,
`call constant param` 4. The 24 slice lines at locations with no error
(`__unsafe` code) are not in the table. Decided by the census: 305 + 89 +
2 = 396 sites; by root only: 99. Owing a hand read: 128 + 18 + 8 + 69 +
105 = 328.
Owing Phase 1: 141. A row names the gap the census line shows, in the
table's order of rows, not that closing it closes the site: a site can
have more than one gap. "By root only" means the slice reads that root,
and whether tracking it closes the site is not decided.

## Phase 1: specification with the annotations that exist

`_Pre`, `_Post` and `_Writes` in each port's types files
(`ports/<port>/safe-c/`); `_Invariant` in the port's source, since a types
file cannot redefine a struct (static-bounds.md, Types files for a
codebase). Targets come from Phase 0: parameter roots get `_Pre`,
call-result roots get `_Post`, struct relations get `_Invariant`. Sites with no check in the source get the check, as
a port edit.

A `_Pre` moves an obligation to each caller, so a port's count can move
both ways; a `_Pre` on a public function moves it to the port's tests and
harnesses, which must still build. A `_Pre` the callers cannot prove
marks a site with no check in the source: the check goes in the callee or
the callers.

### Phase 1 result (2026-12-14)

Each port's edits, the sites they close and open, and the sites examined
and left are in its PORT.md, Static bounds; the classes are
port-specification.md's.

| Port | Before | After | Edits |
|---|---|---|---|
| puff | 25 | 21 (16 after the shift step, 13 after the step through a difference, Phase 2) | an `_Invariant`, an initializer, a test rewritten so it cannot wrap; a `_Pre` and a `_Post` on `bits()` in its first types file |
| cJSON | 146 | 121 (104 after a size check and an index walk, Phase 2) | a count on `ensure`'s result, its first test rewritten; `__single` on five locals |
| inih | 36 | 33 | an `_Invariant`; a `_Pre` in its first types file |
| stb_image | 582 | 551 (452 after Phase 2 step 1, 418 after the element bound, 412 after the shift step, 409 after a loop invariant) | counts on the resample kernels' inputs; five `_Pre`; a `_Pre` on the resampler pointer; an `_Invariant` |
| lwrb | 17 | 17 | none (6 `other` errors, before and after) |
| parson | 158 | 158 (146 after the terminator step through a field, Phase 2) | none: the invariant tried raised the count |
| total | 964 | 901 (802 after Phase 2 step 1, 768 after the element bound, 751 after cJSON's size check and index walk, 739 after the terminator step through a field, 728 after the shift step, 725 after the step through a difference, 722 after R7) | |

Sites left by a gap the existing annotations cannot state, read at the
site or at the pointer's declaration:

| Gap | Sites | Where |
|---|---|---|
| Products, of two variables or by a constant | 37 | stb_image: the 10 `out` writes in the resample kernels (`i < w * hs`), and 26 `src` reads in `stbi__convert_format`, which with a count on `data` need the offset `j * x * img_n`; cJSON: `ensure`'s last return (`total * 2`) |
| A result that points into an argument | 11 | inih `start` and `end`, set from three functions that return a pointer into their argument found by a terminator scan |
| Facts on array contents | 4 | stb_image 2955, 2986, 3024, 3058: a `_Pre` call whose argument is read from `z->order[]` |
| Division | 1 | stb_image 3956: `w_lores = (img_x + hs - 1) / hs`, at least 1 |
| A C library function's result bound | 1 | inih 215: `strlen(abyss)` below the buffer's size |
| A result bound through a parameter's field, on some returns | 2 | parson 688 and 716: `json_object_get_cell_ix` returns an index below `object->cell_capacity`, or `OBJECT_INVALID_IX` with `*out_found` false; 742 and 746 (`cells[i]`, from `i = cell`) also need it |

Not examined: 92 stb_image sites whose pointers would need a product as
their count (`dest` 30 in `stbi__convert_format`; `dest` 6 and `src` 4 in
`stbi__create_png_alpha_expand8`, at offsets `i * 2`, `i * 3` and `i * 4`; `p` 31 from
`z->out`, `cur` 21 from `filter_buf`), read at the declaration only; `cur`
cannot take a count without a rewrite, since its count must be declared
in its own scope. The other `out` sites in stb_image (53); 70 sites with
"the buffer passed to the C library function" in four ports (lwrb's 12
`?:` sites among them); and the rows other ports' PORT.md leave (lwrb: 5 atomic-index sites;
cJSON: 24 accesses whose bounds are now known and whose offset is not).

A count `n + 1` on `size_t n`: in a reduced probe, `s[n]` after
`s = get(n + 1)` is unproven and `s[n - 1]` after `get(n)` with `n > 0`
proves; `n + 1` can wrap to 0. cJSON's `number_c_string` (482-491) has
this shape.

The census rows at Phase 0 and now (same flags; a site moves between
rows when an edit changes what the prover knows of it): `skip bounds` 305
to 246; `skip kind` 89 to 94; `carried` 128 to 144; `unbounded` 18 to 18;
`merge` 8 to 8; `call` 2 to 3; `never` with a `gone` at a node 69 to 74,
`gone` only before 105 to 106; `element` or `global` root 99 to 93; other
roots (the Phase 1 row) 141 to 115. Total 964 to 901. The 74 `gone` at a node lines by the node
class they name (a line can name more than one): `BinaryOperator` 44,
`ArraySubscriptExpr` 24, `ConditionalOperator` 15,
`CompoundAssignOperator` 13, a cast 1, a call 1. The bit-field row's
port sites are parson 735, 738, 741 and 742 (`cells[j]` after
`j = (j + 1) & (cell_capacity - 1)`); `cells[ix]` at 626, masked the
same way inside a loop on `i < cell_capacity`, proves, and a test
`cell_capacity == 0` added before the calls in `json_object_remove_internal`
closes none of the four (158 both).

The error text "does not know where Q points in its bounds" (101 sites
now) is not a prover defect by itself: in a reduced probe, a local set
from a counted parameter at offset 0 proves `a[0]` once the count is
known to be above 0; without that fact the error has this text, though
the offset is known and the count is not. In stb_image's `h_2` such reads
had no fact that `w >= 1`, which a `_Pre` gave.

## Phase 2 onward: one element per phase, in the order of the Phase 0 counts

An element is built when Phase 0 counts port sites it would close; its
design note cites that count, and the design-attorney review and, for a
new type or annotation form, the surface comparison check it. An element
that keeps more facts (frames, memory facts, a new transfer) is proven
sound in Lean before its code (R6). For frames and memory facts this
first adds a heap to `safe-c-lean/SafeC/Bounds.lean`, whose state holds
only integer locals and arrays of fixed length: objects with integer
fields and a length, and pointers as values, threaded through `exec` as
the state is now; `SafeC/Core.lean`'s `Heap` is the starting point. A
call's effect is then a function from memory to memory, and a frame is a
theorem about it. The element also gets these gates beside the usual
ones: holes at 0 and the ASan audit of accepted
programs (static-bounds.md, Gates), and, for each corpus program the
change newly accepts, a one-past variant that must stay rejected (the
corpus sign-off rule).

| Element | Gap row | Evidence today |
|---|---|---|
| `callEffect` uses `_Writes` for path facts: a call kills only the paths whose objects meet the listed arguments' objects (`callWrites` feeds only `killNulsMeeting` today; `checkWrites` checks the callee's body); then `_Writes` names fields and globals | call effect | parson 2136: `array->items[ix]` is counted by `capacity` and the code compares `ix` with `count`. With `_Invariant(count <= capacity)` a reduced copy proves the access before the call `json_value_free(...)` and not after it (`drop call@` at the call): the call kills the path fact `ix < count`. Its callee would need a `_Writes` its body passes. The 5 port `call` lines are not evidence: 3 are lz4 lines in `__unsafe` code, and cJSON 260 and parson 1529 lose a terminator fact (`killNulsMeeting`), which `_Writes` already frames |
| Global and module invariants | untracked memory | none counted |
| Facts on array contents (every `a[k]` below n): built as an element bound with constant ends, `_Invariant(0 <= order[] && order[] < 4)` (array-contents-element.md); stb_image 452 to 418, opening the store at 3226 (`which < 4`), which needs the field's invariant in the state before the search loop. Not built: a content domain, and bounds that name another field (parson `cells[j] < item_capacity`) | untracked memory | stb_image 2955, 2986 (`n = z->order[0]` or `z->order[k]`, and `ha`, read from array elements; the lines hold other unproven accesses too); `a[i].pos` gets an invariant only for the write checked (static-bounds.md, Invariants) |
| A terminator step through a field: the fact that `*r->p` is not the terminator, kept for a null-terminated field of a path through a local pointer (term-step-path.md); built, parson 158 to 146. It adds two kills for every fact, a declaration of a local a pointer may reach and a compound literal, evaluated again after a backward `goto`; the first closes a hole local pointers had. Not built: `.` paths of a local struct (no counted site), and `isspace(c)` true implying `c != 0` (parson's 10 `SKIP_WHITESPACES` steps) | domain | parson: 24 of the 43 terminator steps are `reader->p`; 12 have a test of `*reader->p` before them with no store or call between, 10 more have an `isspace` test, 1 a store between, 1 no test (a sweep of the 43, 2026-12-14) |
| Bit-field transfers (`x & m <= m` for unsigned x and m; `j & (c - 1) < c` needs `c != 0`) and congruences | transfer | stb_image 5215 and 5301 need `img_n <= 3` from `img_n & 1` and `img_n <= 4` (Phase 2 step 1); parson 742, `cells[j]` after `j = (j + 1) & (cell_capacity - 1)`; the same line's `cells[i]` needs `i = cell` bounded, which holds only when `json_object_get_cell_ix` sets `*out_found` (Phase 1 result) |
| Products by a constant: `k*x + c` against a count `k*y` (`out_n = 2*w` with `i < w`) | domain | 15 sites: stb_image `hv_2`'s 6 `out` sites (3507-3519, count `2*w`), 2484's 8 reads (`v += 8` with `i < 8`), cJSON `ensure`'s `total * 2`; not yet reviewed |
| Products of two variables (`j * x * img_n` against `img_n * x * y`; `i*hs + j` against `w * hs`) | domain | 36 sites: stb_image's 26 `src` reads in `stbi__convert_format` and the 10 `out` writes in the resample kernels, whose count is `w * hs` with `hs` a parameter; about 92 more likely (Phase 1 result, Not examined); not yet reviewed. Reduced copies (2026-12-14): neither kind can be stated today. A `_Pre` refuses `2 * w`; a test `if (i*2 >= n) return` does not prove `out[i*2]`, since `i*2` is not a term; an index stepped by 2 (`j += 2`) does not prove `out[j]` against `n` with `n` twice the loop bound; only an additive rewrite with tests on each offset proves (`off += row`, `k += img_n`, each tested against `n`). So both rows need terms with a constant factor first, and the second also products of terms |
| An annotation that a result points into an argument's bounds, as a new form chosen in its design note | modeling | inih 11 (Phase 1 result); added after the design review of Phase 1, not yet reviewed |
| Wrapped intervals | transfer | none counted |
| Sums of two variables, `x + y <= c` (octagons). The domain keeps differences of two values, which zones also give | domain | none counted; heatshrink's `sink` was rewritten for this before it reached 0 (static-bounds.md, Prover changes that came with contracts) |
| Widening: thresholds exist; delayed widening, narrowing after the widened fixpoint, and lookahead widening are new | widening | none counted. The widened heads stb_image 2109 and 4269 have no test on the index in the loop, so they are sites with no check in the source |
| Path splitting at a chosen branch until a later merge | join | none counted |
| Widening at a loop head that depends on the order states arrive in (a block that a back edge reaches holds one state); candidates: a flag's states kept apart there, or a flag's written values as thresholds, chosen in its design note | join, widening | stb_image 5234, 5292, 5301, the writes that block the `img_n` invariant, and 5209 (`pal_len`) (Phase 2 step 1); not yet reviewed. 5234, 5292 and 5209 closed by R7's loop invariant (2026-12-15); 5301 open |
| Shifts: `1 << x` and `2 << (x & 7)` with x bounded, and `_Post` bounds that name a shift | transfer | 8 loop-row lines (Phase 2 step 1); not yet reviewed |
| SSA form for locals | bookkeeping | none counted |
| An SMT query where the domain gives up | bookkeeping | none counted |

Ownership as a frame stays in bounds-from-ownership.md, whose first step
is its own measurement. It needs three things first: a guarantee that no
other pointer writes the path (the ownership checker does not give one);
the ownership facts in the bounds pass, which runs in Sema before the
ownership check on ClangIR; and port counts taken with ownership on
(`ports/census.sh` runs with `-mllvm -safe-c-ownership=false`).

### R7 count: sites a body loop invariant closes (2026-12-15, at d4cb096)

The census's loop rows (`carried`, `unbounded`, `merge`) hold 57 lines.
Each candidate was probed in a scratch copy by writing the invariant's
assumption as a check that returns at the top of the loop body (what
the prover would know after the cut), then the census of that file:

| Site | Invariant | Result |
|---|---|---|
| stb_image 5209 `palette[i*4+3]` | `pal_len <= 256` on the PNG chunk loop | closes 1 (418 to 417); inductive: the only write is `c.length / 3` after `c.length > 768` returns, which the prover bounds |
| stb_image 4475, 4482 `header[k++]` | `0 <= k && k <= 3` | closes 2, but not inductive alone; the inductive form `a->num_bits + 8*k <= 32` closes nothing (a sum of a path and a scaled local) |
| puff 287 `*next++` | `next == h->count + len && len + left <= 14` | closes nothing (a pointer relation and a sum) |
| puff 716, 732 `lengths[index++]` | `index + symbol + 1 <= nlen + ndist` | closes nothing; the cause was not a sum: `bits()`'s result had no bound, and with a `_Post` on it and the shift step both close with no invariant (2026-12-15) |
| stb_image 3224 `img_comp[which]` | `which <= s->img_n` | not a loop invariant: the head joins the entry state, which has no fact on the path |
| cJSON 1192-1234 | the escapes of a prefix | facts on array contents |
| the rest | | shifts, products, sentinels, call kills inside the body, no check in the source |

In the present domain R7 closes 1 port site (built 2026-12-15:
stb_image 5210 (5209 above, before the invariant's line was added) with
`_Invariant(pal_len <= 256 && pal_img_n <= 4);` in the chunk loop, which
also closes 5235 and 5293 (5234 and 5292), two sites the count
above did not file under R7; 412 to 409). The others need a sum of
two or three variables or a scaled sum (the octagon or zone row), and
an invariant would then state the fact those elements cannot infer.
puff 190:35, 190:49 and 194 need no invariant: with the test at 184
rewritten (class 3) they close once a step past a bound read through a
difference proves (sums-element.md, Step through a difference; 728 to
725).

### Phase 2 step 1: the loop rows (2026-12-14)

The `carried`, `unbounded` and `merge` rows hold 169 lines at
2f71e5e, from 31 points where a fact drops. Read by hand and by probe:

| Cause | Lines | Drop points |
|---|---|---|
| No bound on `stbi__context`'s `img_n` | 100 | stb_image 3089, 3280, 3295, 3302, 3316, 3914, 3947 and others |
| cJSON: probed at 8a627f1, 7 lines need `output_length` bounded; neither of its terms is (the escape counter has no bound, and the distance to the NUL has none for an `__indexable` copy), and the sum given to `ensure` can wrap; a check that can fail closes them (cJSON third edit, 121 to 114), and the cause read before, a pointer difference, is refuted as the whole cause (a reduced copy with a `__counted_by` input proves). The NUL walk through an `__indexable` copy (a sentinel) closes by an index against `strlen` (cJSON fourth edit, 114 to 104). Left: the copy loop's writes, whose bound relates the escapes of two loops (a user loop invariant, R7); the walk's reads were `gone` lines, not lines of this row | 9 | cJSON 1153 |
| A sentinel in the array ends the loop (array contents) | 11 | stb_image 2008, 2020, 2109, 4269 |
| Products or strides (`v += 8` with `i`; not isolated: `v = val + i*8` changes the text to "does not know the bounds of 'v'") | 8 | stb_image 2484 |
| Shifts: `1 << x`, `2 << (x & 7)`, and the bound of `stbi__zreceive`'s and `bits`'s result, a mask `(1 << n) - 1` (4436 also needs a sum, not isolated; puff 696 needs the result below `1 << need`, which a `_Post` cannot state). Built 2026-12-15 as the shift step: a constant shifted by a bounded count; with `bits()`'s `_Post` it closes stb_image 6428, 6477, 6478, 6542, 6543, 6680 and puff 515, 716, 722, 732, 741 (739 to 728) | 8 | stb_image 4429, 4436, 6393, 6476; puff 696 |
| cJSON: the count `n + 1` can wrap | 5 | cJSON 443 |
| A strict bound from `!=` after a search loop: the field's invariant is not in the state before the loop, whose first read of the field is its own test (array-contents-element.md) | 5 | stb_image 3220 (4 lines), and the store at 3226 the element bound opened; a probe with a read of `s->img_n` before the loop and the element wrapped in a struct gave 413, not yet measured with the element bound |
| Sums of two variables | 3 | puff 284, 731 (731 closed by the shift step with no sum, 2026-12-15) |
| `scan_n` written before its check | 3 | stb_image 2976, 3046, 3217 |
| No check in the source | 3 | stb_image 6536 |
| A counter with no bound of its own, tied to another (`k++` while `num_bits -= 8`) | 2 | stb_image 4474 |
| A fact from an earlier pass of the chunk loop (`pal_len <= 256`). Built 2026-12-15 as R7, a loop invariant in the port (5210 closed) | 1 | stb_image 5208 |
| A field fact killed by a call (`i < img_n` and `img_n == 3` across `stbi__get8(s)`) | 1 | stb_image 3280 (`rgb[i]`) |
| parson `count <= capacity` (call effect) | 1 | parson 819 |
| Not read | 3 | stb_image 5147, 6488 |

The `carried` label in the census does not say the loop's own write
broke the fact here: the bound was never there. `_Invariant(0 <= img_n
&& img_n <= 4)` on `stbi__context` takes stb_image from 551 to 455 (other
0): it closes 100 census lines and opens 4 writes. It is made, with the
two contracts below, as stb_image's fifth edit (551 to 452), since
`unproven` drops and `other` stays 0 (the Phase 1 rule); its 4 writes
and the 3 the other two contracts open stay unproven (7, stb_image/PORT.md).
5234 and 5292 write `pal_img_n`, which the chunk loop sets to 0, 3 or 4;
the values are lost at the loop head (5147). A reduced copy
(`for (;;)`, an `unsigned char` set to 0, 3 or 4, then written to an
invariant field) proves with two branches writing 3 and 4, and fails with
a `switch`, with one more branch (even an empty one), or with other
values (3 and 2), so the result depends on the order states arrive at
the loop head, where the prover keeps one state and widens; the cause is
not yet located, and the copy cannot say the real loop fails the same way; a branch on `pal_img_n > 4` in the loop, as a stand-in for a
threshold, closes both. 5215 needs `img_n <= 3` from `img_n & 1`; a test
`img_n > 3` as a stand-in closes it. 5301 (`++img_n` under `has_trans`)
stays open with both stand-ins: it needs `has_trans` to carry
`img_n <= 3` across the loop head. Each stand-in is a test that never
fails, so none is made (the decision of 2026-12-14).

Two other contracts were probed and made with it. `_Pre(num_entries <= 256)`
on `stbi__gif_parse_colortable` closes 3 and opens its 2 callers, which
pass `2 << (flags & 7)`: 551 to 550. `_Invariant(0 <= scan_n && scan_n
<= 4)` on `stbi__jpeg` closes 3 and opens 3214, which writes
`stbi__get8(s)` to `scan_n` before the check: 551 to 549, and closing
3214 needs a rewrite. With the three, the order of Phase 2 by sites
left: products (37 counted), cJSON's offsets (16 loop lines), array
contents and sentinels, shifts; widening at a loop head and parity
close 4 writes. Rows of 4 lines or fewer are left out of the order.

The `gone` lines, read at 28b701e (802 sites): 166 lines whose fact a
node or a point before the site drops, in 56 groups by the last drop
point. The ten largest hold 91 (2983 and 3053 share a row), read by hand and not isolated by probe
except where a count is given:

| Lines | Drop point | Cause read |
|---|---|---|
| 23 | stb_image 2983, 3053 | `n = z->order[k]`, an array element (array contents) |
| 15 | stb_image 4046 | `co1`, `co2`, `co3` are `stbi__jpeg_out_row`'s result or `stbi__no_row`, and the result type states no bounds (the result-points-into-argument row); a copy that calls `stbi__jpeg_out_row` without the `?:` closes 1 and changes the other texts to "does not know the bounds" |
| 10 | cJSON 1016 | `input_pointer` walks to `input_end`, a relation between two pointers (3 lines); `*output_pointer++` (7) is bounded by `input_end - content - skipped_bytes`, a relation of three terms |
| 10 | parson 581 | 4 need `count <= item_capacity` (the invariant on `json_object_t` closes them and gives 158 to 162, parson/PORT.md); 6 index the new arrays with the mask or against the new capacities |
| 8 | cJSON 1165 | a walk to the string's NUL (array contents) |
| 8 | parson 733 | 4 `j & (cell_capacity - 1)` (bit-field transfers); 2 `cells[j] < item_capacity` (array contents); 2 `i` from `json_object_get_cell_ix` (the 688 and 716 row) |
| 6 | stb_image 3503 | `hv_2`'s slice of `2*w` (products by a constant) |
| 6 | stb_image 4389 | the copy's `zout` and `dist` after `stbi__zexpand`, a result bound through a parameter's field |
| 5 | stb_image 4784 | `memcpy` of `width * filter_bytes`, a product |

No group hides a contract the way `img_n` did: the one contract probed
here opens more than it closes. With the loop rows, array contents (the
`z->order` reads, sentinels and NUL walks: 42 lines, 44 with parson 733) led the Phase 2
order; the element bound built for it closes the 35 `z->order` sites
(array-contents-element.md), and the sentinels and NUL walks (19 lines)
stay open, since a sentinel is a fact about where a value is, not a bound
on every element. Products by a constant close at most 11 sites after the design
review (products-element.md), and products of terms have no counted site
yet; a loop counting down while a pointer steps up (`stbi__convert_format`)
is unproven with no product, a gap of its own.

## Every phase

- A RED lit case, run and failing, before the prover change.
- Gates: the lit suite; those in static-bounds.md, Gates: corpus
  (holes 0, the ASan audit), ports, std, docs examples; and the libc
  gates (static-bounds.md, Progress: a program macOS rejects must be
  rejected against glibc, musl and picolibc too).
- A review by a second model before each push.

## Excluded

Nothing at present. User loop invariants were excluded from 2026-12-14
("A. _Where is dropped") to 2026-12-15, when R7 brought them back.
