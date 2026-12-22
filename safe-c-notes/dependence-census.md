# Dependence census: where each unproven access loses its fact (design, 2026-12-12)

## Problem
The prover reports an unproven access with the state at the access only. It
does not say whether the code compares the index with the bound and the
prover loses the fact on the way to the access. The ports have 964 unproven
sites (static-bounds.md, the ports census table, with parson at 158).

## Requirements
- R1 (user, 2026-12-12): "I'd argue that a dependence-based design would
  narrow our problem sapce and unlock (or at least, reveal) the limits of
  our prover".
- R2 (user, 2026-12-12): "Let's give Option A a shot", the option being,
  of "two ways to find where a fact was lost": "build the PDG (a new
  reaching-definitions pass) and walk each site's slice backward".
- R3 (bounds-from-ownership.md, Open questions 1): "How many unproven sites
  in the ports and the corpus are path facts that a call or a store killed?"
- R4 (user, 2026-12-12), answering "Should the census also report slice
  size (how many of the function's statements each access depends on)?
  That would measure your point that the dependence view narrows the
  problem.": "Yes".

- R5 (user, 2026-12-12): "yes", to "A census built on the unified model
  would compare, at each node, the state before and after the step, and
  report the first step whose result no longer implies the fact. That gives
  one cause per site, not a set of candidates. It needs the prover's states
  for each node, so it is the alternative that c3 rejected." The sentence
  answered "do the lost facts haev a unified model behind them?", and
  the "yes" is read as a request to build it (said so to the user at the
  time; no objection since).
- R6 (closing-fact-gaps.md, Phase 0 item 1; user, 2026-12-14, "Go" to
  starting it): print which kind of merge block a `merge` ending is, with
  a new record for a merge past the state cap; at a widened head, iterate
  the loop without widening for at most K passes, report a drop inside
  them with D8's ending, and print whether a `killPaths` event is at a
  `call` ending, so that R3 counts those.

## Specification
Removed 2026-12-22 with the prover it read (core-language.md, Cut-over):
the option and its output are gone, and this note is the record.

With `-mllvm -safe-c-bounds-census` (from the driver,
`-mllvm -safe-c-bounds-census=true`: the driver refuses a `-safe-c-*`
option that does not turn a rule on), the bounds pass prints one line to
standard error for each unproven site of a covered kind, and one for each
other error that says `Safe C cannot prove`:

    safe-c-census: FILE:LINE:COL slice N/M drop STEPS [ROOTS]
    safe-c-census: FILE:LINE:COL slice N/M drop STEPS [ROOTS] lost KINDS
    safe-c-census: FILE:LINE:COL skip REASON

N/M is D7's slice size; STEPS is D8's and D9's list of observed drops;
ROOTS, on a line whose STEPS end `never`, is D10's `roots` and `gone`
fields. The second form is for a site where the code compares the two
sides (D5); KINDS is the list of D6's edge kinds, in D6's order. A line
with no `lost` part is a covered site with no comparison D5 counts.
Covered kinds: a subscript, a dereference, a member access, a pointer made
single, a library call's size, a count assignment. Any other error of the
pass that says `Safe C cannot prove` prints the third form, with D11's
REASON: a site of another kind, a site of the first four kinds whose
pointer's bounds the prover does not know, a library call's size or a
count assignment with no comparison of D4's shape, and a site with no CFG
node. A library call's size and a count assignment print a slice line when
bounds are not known. An unproven site in `__unsafe` code gives no error
and prints a slice line, never a skip line. Without the option nothing is
printed; with it, every verdict and error is the same.

## Design
D1. Nodes and locations. A node is a CFG statement or a block's branch
    condition. A location is a value the prover tracks: a local whose
    address is never taken (`isLocal`; an integer, or a pointer whose
    definitions carry the index side of a dereference), or a field path or `*p`
    (`VarInfo::Path`, `VarInfo::Deref`), by the prover's own key
    (`pathKey`, `storageKey`). Any other read (a global, an array element,
    a local whose address is taken, a union field) is untracked: it has no
    definitions. An operand that is not evaluated (`sizeof`, `offsetof`)
    reads nothing.

D2. Reaching definitions (data dependence). A definition of a local is its
    initializer, an assignment or an increment. A definition of a path is a
    store to the path, or a statement at which the prover kills the path in
    its checking pass, recorded as the prover applies its rules (c1), with
    the cause: a call or a store, or other (a write of the path's root, an
    asm statement, `__unsafe` code). Function entry defines
    every parameter and path. A use's data edges go to the definitions of
    its location that reach it.

D3. Control dependence. `ControlDependencyCalculator` (Dominators.h) gives
    each block the branch blocks it depends on; a node's control edges go
    to their branch conditions.

D4. Slice and sides. From the site, the backward closure over D2 and D3
    edges. The index side is the closure from the value the error says is
    not proven: the index of a subscript; the pointer of a dereference,
    member access or single pointer; the size argument of a library call;
    the new count of a count assignment. The bound side is the closure from
    the variables the pointer's count names; for the lower bound it is the
    constant 0.

D5. Comparison. A node of the slice, a branch condition or a definition's
    value, holds a comparison the program writes: the conditions of
    `-fbounds-safety`'s own checks and assumptions (`BoundsCheckExpr`,
    `AssumptionExpr`, a pointer promotion's bounds) are not comparisons.
    It compares the two sides of the failing bound
    (`Failure::LowerFails`, `UpperFails`) when one operand reads the index
    side and the other the bound side. A constant is on the index side when
    the index is a constant, and on the bound side when the count is a
    constant or for the lower bound; a comparison with a constant counts
    only when it implies the failing bound for that constant (for `p[8]`,
    `n > 8` or `n >= 9`, not `n > 3`). The comparison counts only when no
    definition of an index-side location it reads, other than a prover
    kill by a call or a store, is on a CFG path from it to the site that does not pass it again:
    otherwise it compares another value (a check from the previous
    iteration is not a lost fact). A loop counter's increment reaches the
    site only through the loop's test, so it does not stop that test from
    counting.

D6. Edge kinds, each present at a node between a counted comparison and
    the site: a node on a dependence path from the site to the comparison,
    or a definition of a location the comparison reads that is on a CFG
    path from the comparison to the site that does not pass it again, and
    reaches a read in the slice
    (`if (i < b->len) { touch(); ... b->data[i] }`: the kill at `touch()`).
    A node only in another part of the slice, such as a loop counter that
    controls the site, does not count.
    - `kill`: a path definition the prover made at a call or a store (R3);
    - `join`: a use that two or more definitions reach;
    - `loop`: a definition inside a loop that reaches its use around that
      loop's back edge (a flag set before the loop is not one);
    - `op`: a definition with an operator other than `+`, `-`, a cast, a
      comparison, or `%` and `&` with a constant (static-bounds.md, Prover,
      Sources);
    - `untracked`: an untracked read;
    - none of these: `other`.

D7. Slice size (R4). A statement is a CFG node's outermost enclosing
    expression, `DeclStmt` or `ReturnStmt`: `return p[i];` is one
    statement, and a condition, a for loop's init and its increment are one
    each. M is the number of the function's statements that hold a CFG
    node (`break`, `continue`, `goto`, a label and an empty statement hold
    none), N the number that hold a node of the site's slice (D4: data and
    control edges from the site, the bound seeds included). The Result
    gives the quartiles of N/M, the ports and the corpus apart.

D8. Observed drop (R5), read from the prover's own states, beside D6.
    - States: in the checking pass, with the option on, the prover keeps
      a copy of its states (one for each flag key) before each CFG node
      and after the edge to each successor (the block's end states with
      the edge's condition assumed, computed there as the fixed point
      computes them).
    - Holds at a point P on a path to the site: the site's obligation,
      proved as the checking pass proves it, succeeds in every live state
      at P after the prover's own step (the checking pass's per-node
      body) of each carried write between P and the site on the path, in
      order. A carried write is a write node (a declaration with an
      initializer, an assignment, an increment) to a local, or to another
      location the path reads: the site's index and bound, and the reads
      and count locations of the writes already carried. A carried write
      is a step
      at which the fact can drop only through a kill it makes (a store
      that may write a path the fact names): one at which the prover
      killed a path for a store, with the fact holding before it without
      its step, is a `call` drop; any other is carried, its result being
      the prover's step on both sides. A store the path does not read is
      tested as any other node. The obligation stays in the site's own
      locations; the steps carry a copy `j = i` or a shift `i++` back to
      the earlier locations.
    - Walk: from the point before the site, backward over nodes and
      blocks, each block once. A path ends at the first of:
      - `call@L:C`: a node with the fact holding before it and not after
        that is a call, a store to a location other than a local, or a
        node at which the prover killed a path for a call or a store (c1's
        events, cause `CallOrStore`; R3), or the carried store write above.
        A call or a store is classed by the node, not by events: the
        prover also drops facts there through kills that record no event
        (the review found `touch()` dropping the bound `strlen` gives a
        string, with no event at the call; which kill drops it is not
        identified);
      - `step@L:C`: any other node with the fact holding before it and
        not after;
      - `merge@L:C`: a block entry (L:C its first node) where the fact
        holds after the edge from every predecessor and not at the
        entry: a join, a widening, or a merge past the state cap;
      - `never`: the function's entry with the fact not holding.
      - `merge@L:C` also at a block the fixed point widened, where the
        fact holds after the edge from some predecessor: the edges from
        the loop are computed from the widened state, so they cannot hold
        a fact the widening dropped. At such a block `merge` says the fact
        held on entry to the loop and not at its head; it does not tell
        the widening from the loop's own writes, calls or stores
        (Limits).
      A predecessor whose edge state does not hold the fact is walked
      into; one whose edge state holds it is not: where the fact holds on
      some incoming edges only, outside a widened block, the exact join
      does not imply it either, so it is not dropped there.
    - A node at which no state changes (the checking pass compares each
      state before and after it) is not tested: the fact cannot drop
      there.
    - The line prints each ending found, in the order above; `none` when
      every path reached a block already walked. `gaveup`
      when the fixed point gave up (no states; only library-call and
      count-assignment sites print a line then). `mismatch` when the fact
      holds at the site's own point, which the checking pass found it does
      not.
    - The names differ from D6's on purpose: D6 lists candidates on the
      slice, D8 the steps observed; neither is meant to equal the other.
D9. Merge kinds and loop passes (R6). D8's endings change as follows.
    - `call@L:C` becomes `call+kill@L:C` when the prover recorded a kill
      event for a call or a store (c1) at that node on a location the
      walk reads (the site's index and bound, and the reads of the
      carried writes). R3 counts these.
    - `merge@L:C` at a block that is not widened becomes `cap@L:C` when
      the fixed point merged the block's States past MaxStatesPerBlock
      (a new record), and `plain@L:C` otherwise.
    - A back edge is the fixed point's own: an edge from B to a block
      that comes no later than B in its reverse post order. At a widened
      block H, where the fact holds after the edge from some
      predecessor, the fixed point is run again over H's loop, without
      widening at H, for at most K = 8 passes of H (MaxStatesPerBlock,
      MaxRefinements and MaxBoundedGuards are 8; the visit bound below
      is 40). H's loop is the blocks
      from which a back edge to H is reached without passing H. Pass k
      starts at H with S_k and runs the loop's blocks with the fixed
      point's arrival (join, refinement and widening as there, widening
      at any head other than H), then records each block's states and
      edges once, as the checking pass records them (D8, States), with
      no kill events. S_1 is the arrival at H of the edges that are not
      back edges; S_k+1 is the arrival at H of S_1 and the back edges of
      pass k. A pass that exceeds the fixed point's 40 visits of a block
      gives up and ends the passes.
    - The walk at H then reads the passes. When the fact does not hold in
      S_1, H is walked as a block that is not widened. Otherwise, for the
      first pass k whose S_k+1 does not hold the fact, the walk goes on
      from the back edges of pass k that do not hold it, over pass k's
      states, with a visited set of its own, and stops at H; its endings
      are D8's, `plain@L:C` at H when every back edge of pass k holds
      the fact and their arrival at H does not, and `carried@L:C` (L:C
      H's first node) when a path reaches H's entry with the fact not
      holding: D8 carries a local write and does not test it as a drop,
      so the loop's own writes, carried, break the fact on the next pass
      (no Phase 0 item names the write). When every S_k holds the fact,
      the line prints `unbounded@L:C` (a widening loss or a site with no
      check in the source; a hand read decides). A widened block met
      inside a pass, and H when its passes gave up, print `merge@L:C` as
      before.
    - The passes run after the checking pass, each time a walk meets H;
      nothing is kept between walks. They write no verdict, so the
      errors stay the same with the option on and off. They save and
      restore the State and the set of single-state blocks, so a cap in
      one pass does not change the keying of later passes. Like D8's
      steps, they can add derived variables to the shared table. The
      walk reaches the fixed point's blocks, order and edge states
      through the analyzer, so the passes run only while the fixed
      point's run is live (the census prints inside it).
    - Endings print in the order `call`, `call+kill`, `step`, `plain`,
      `cap`, `carried`, `unbounded`, `merge`, then as in D8. The names
      are not D6's kinds (`join`, `loop`), for the reason D8 gives.

D10. Roots and first loss (closing-fact-gaps.md, Phase 0 item 2). On a
    line that ends `never`, two fields follow the endings and come before
    ` lost`, so the line still ends with its kinds (c6): `slice N/M drop
    ENDINGS roots KIND... gone@L:C:CLASS... lost KINDS`.
    - `roots KIND...`: the kinds of the roots of D4's slice (control edges
      included), each once, in the plan's order `param`, `global`,
      `element`, `field`, `call`, `constant`. A root is a value in the
      slice that no definition in the slice gives: an Entry definition
      that reaches a slice node's read (`param` for a parameter, `field`
      for a path key; a local with no initializer prints nothing); a kill
      (c1) that reaches a slice node's read of a path, `field`, since the
      kill leaves the field's value unknown; an untracked read in a slice
      node (D1: it has no definitions), `global` for a global, `element`
      for an array subscript or a pointer's target, `field` for a member
      that is not a path key; a call whose result a slice node uses,
      `call` (a call statement whose value is discarded, such as
      `touch();`, gives no root); and a slice node that writes a tracked
      location and reads nothing and calls nothing, `constant`. `field` is
      a field's value in each case. A line with no root kind prints no
      `roots`.
    - `gone@L:C:CLASS`, for each root that defines a tracked integer
      location (an Entry definition, or a slice node that writes one) and
      has a bound there: every live State after the root holds, for its
      location x, a bound in the direction of a failing fact, against a
      constant or the other side, tighter than the type ranges and the
      other variable's bound imply. The walk below runs once for each
      failing fact: the upper one (`i < n`, D5's upper; a site that sets
      neither, a library call's size or a count assignment, counts as
      upper, as D5 takes it) and the lower one (`i >= 0`). For the upper
      fact, a location on the index side (D4's index seeds and what they
      reach; a location on both sides counts as index side) needs `x - y
      <= c`, with y `Zero` or a variable only on the bound side; a
      location only on the bound side needs `y - x <= c`, with y `Zero` or
      a variable only on the index side; a location on neither side needs
      either form against `Zero`. For the lower fact, a location on the
      index side needs `Zero - x <= c`, a location on neither side needs
      either form against `Zero`, and a location only on the bound side is
      not tested (D4: the lower fact's bound side is the constant 0). The
      closure (`closeBounds`) states every bound a chain of constraints
      implies, so one constraint is enough to look for. A constraint
      counts when c is below what the ends imply: for `x - y <= c`, the
      top of x's C type (`typeRange`) minus y's least value in that State
      (the larger of its type minimum and its lower bound there; `Zero`'s
      is 0); for `y - x <= c`, y's greatest value in that State minus the
      bottom of x's type. The tested location takes its type end and the
      other variable its bound in the State. An end that is unknown
      implies nothing. The state after a node is the next node's state in
      its block, or the block's edge states when it is the last; at an
      Entry definition it is the function's entry state. From the root the
      walk follows the slice's def-use edges toward the site in reverse
      post order and stops at the first edge, a definition of L at A and
      its use at M, where L's bound is gone: CLASS is the AST class of the
      value M computes (the initializer, the right side of an assignment,
      or M itself; `BinaryOperator`, `CallExpr`, ...) when the States
      before M bound L and the States after M do not bound the location M
      writes, and `before` when the States after A bound L and the States
      before M do not; L:C is M's in both, and with `before` the loss is
      on a path between A and M, which the line does not locate. A root
      none of whose def-use edges loses the bound prints no `gone`; a
      `gone` that two roots or the two facts find at one node with one
      CLASS prints once, and the two facts' walks can print two at one
      node with two CLASSes (`BinaryOperator` for one fact and `before`
      for the other). Tokens print in order of line, column, then CLASS
      text. An edge state assumes its branch condition, so a bound the
      condition restores hides a loss before it.
    - Both fields read the recorded States (D8, States) and run no step of
      the prover, so the errors stay the same with the option on and off.

D11. Skip reasons (closing-fact-gaps.md, Phase 0 item 3). For each error
of the bounds pass that says `Safe C cannot prove` and that D1-D10 print
no line for (decided by the code path the error takes, not by location),
print `safe-c-census: FILE:LINE:COL skip REASON` at the error's location.
REASON is where the census leaves that error, taken in the order the code
takes: `kind` for a contract's `_Pre`, `_Post` or `_Invariant` or a
`restrict` call, which never reach the census; `node` when the function
has no CFG, where the census is not run (a global's initializer reports
only `_Invariant` errors, so `kind`); then, inside the census, `kind` for
a kind it does not cover (a flexible array count, a `ctype` argument, a
terminator step, write or search, a pointer made indexable, indexable
arithmetic), `form` for a library call's size or a count assignment whose
check has no comparison `x <= upper(p) - p` (D4's sides come from that
comparison), `bounds` when the prover does not know the pointer's bounds
(a subscript, a dereference, a member access, a pointer made single; the
error says so), and `node` when the site's statement is not a CFG node.
The three middle reasons are told apart by the obligation's kind, so only
`node` depends on the order. The plan maps `kind` and `form` to a census
extension, `bounds` to a Phase 1 annotation, and `node` to a hand read. A
skip line has no slice, STEPS or ROOTS: a `node` site has no node, and the
others have no sides (D4). The REASON is the census's, not the cause:
where the prover gave up on a function, no checking pass runs, its
subscripts print `bounds`, and a library call's size there prints a slice
line ending `gaveup`. Every error then has a line: at each location with
an error the census and skip lines number exactly the errors (an
`__unsafe` site's line is at a location with no error), and the Result
checks that this holds.

## Choices
- c1: path definitions are the prover's own kill events (one site decides
  what a kill is, CLAUDE.md, Encoding instincts), not a single Memory
  location (counts stores and calls that kill nothing, static-bounds.md,
  "What a call or store kills") and not a restated kill rule. Conformance:
  the checking pass already writes its per-site results to Analyzer members
  (`Verdict`, `Failures`); the kill events are one more such member,
  written only when the option is on.
- c3: the PDG slice, not a backward search through the prover's states (R2);
  R5 adds the search beside it (D8); no user sentence withdraws R2, so D6
  stays. `drop STEPS` goes before `lost KINDS`, by c6's recorded reason:
  a line still ends with its kinds.
- c6 (decided 2026-12-12; the attorney found no requirement that settles
  it): `slice N/M` before `lost KINDS`, not after. KINDS has one to five
  words, so a field after it has no fixed word position; before it, N/M
  is the fourth word of every line, and a line still ends with its kinds,
  as the first census lines did.

## Limits
- KINDS lists the kinds present after the comparison, not the one edge that
  lost the fact: the `kill` count is an upper bound for R3, over the covered
  kinds only. A call's `__counted_by` argument and the kinds the
  Specification leaves out are not counted.
- A comparison of two variables counts whatever it implies, and D5 does not
  look at which branch leads to the site: `comparison_flag_reads_too_far`
  (tests `i + 1 < n`, reads `p[i + 2]`) and `flag_shown_zero` (reads under
  `found == 0`) print a `lost` line where no fact was lost. With the first
  limit, a `lost` line is an upper bound in two ways.
- N follows tracked locations only: an untracked read adds no definition,
  so N undercounts where the index or bound reads one; every read under
  the site seeds the slice, a read that does not reach the index or the
  bound included.
- D8 sees a fact only where the main bound set holds it. A fact kept
  under a flag's guard (guarded-facts.md) and dropped from the guard, by
  the cap or a write the guard rules do not follow, shows as `never`; so
  does a fact the prover never holds (a write it cannot follow, such as
  `j = i ^ 1`, an untracked read, a wrapping sum): one step D8 cannot
  see, since the step is the prover's own transfer on both sides.
- D9 splits a widened head's `merge` for the outermost loop the walk
  meets with the fact held on entry; an inner loop met inside its passes
  prints `merge`. A pass widens the other loops, so a fact one of them
  drops by widening shows there as `merge`. K decides between `carried`
  and `unbounded`: a loop with no check that runs past its array in
  more than K passes prints `unbounded`.
- D9's back edges are the reverse post order's retreating edges; in a
  CFG that is not reducible (a `goto` or a `switch` into a loop) H's
  loop holds blocks entered from outside H, which a pass seeds only
  through H, so a walk there can print `never` or `unbounded` for a
  fact the loop does not keep.
- D10 does not say which bound failed, and a `gone` does not say which
  fact's walk found it; the error says which fact fails. `roots` lists
  `param` for every parameter the slice reads, a pointer read through
  and a controlling condition's included.
- A call is a `call` root when Clang's `isConsumedExpr` says its value
  is used; that holds for the arms of a `?:`, so `c ? touch() : touch();`
  as a statement prints `call`.
- `gone` marks a bound that is gone, not one that is too weak: after
  `k = k - u` with `u` an `unsigned char`, `k >= -250` remains, so a site
  failing `k >= 0` prints no `gone` there.
- `cap` marks a loss at a capped block where every incoming state holds
  the fact; a fact the cap drops because one flag's state lacks it
  prints `never`, as above.
- `call+kill` is an upper bound: the read set takes the reads of every
  carried write, and every local write is carried, so an event on a
  location an unrelated write reads also counts.
- `never` is what is left when no step on a path drops the fact: it rules
  out a call, a store and a join, and names no cause. A write the prover
  cannot follow, an untracked read, a wrap, a guard's loss and a
  one-sided join all print `never`.
- D8's walk visits each block once, along the first path that reaches
  it; a block reached again by another path, with other writes to carry,
  is not walked again.
- D8 carries a write by the checking pass's per-node step, outside the
  pass's run of the block; a step that reads what the pass keeps for the
  block it is in (an increment's earlier value) can differ; `mismatch`
  checks the site's own point only.
- M counts the statements of reachable blocks only: code after a `return`
  that nothing jumps to holds no node.
- A skip line (D11) names where the census leaves an error, not why the
  prover failed: in a function the prover gave up on, `bounds` is the
  census's reason, and an annotation does not help there.
- Losses with no kind print as `other` or under a kind that is present: a
  sum that may wrap, a proof that needs two other variables, a local that
  is not a flag (guarded-facts.md, Limits).
- A check followed by a write of the index (even a shift the prover
  follows) is not counted (D5).
- The index side follows data edges only: in `while (i < b->len) { q++;
  touch(); i++; } return *q;` the census does not connect q to i: the
  line has no `lost` (`slice 6/6`).
- `op` and `untracked` are judged on the whole statement that holds the
  definition or the site, so an operator or a global read next to the
  index counts. An operator on the index before the comparison is not on
  a path from the site to it and is not counted: `i = a * 2; if (a < n)
  p[i]` prints `lost other`.
- An unproven site in `__unsafe` code keeps a run-time check and shows no
  error; the census prints a line for it, as for any unproven site.
- After a file's first uncompilable error, `-fbounds-safety` builds no
  count-assignment checks (DynamicCountPointerAssignmentAnalysis.cpp,
  `hasUncompilableErrorOccurred`), so the census sees only those before
  it.
- For a library call's size or a count assignment, the census reads only
  the check's size comparison, `size <= upper(p) - p`, found under the
  condition's `&&` and `||`; the comparisons of the pointer's own position
  and of a signed size with 0 are not looked at.
- A call with a constant size and an offset pointer (`if (i + 4 <=
  b->len) { touch(); memcpy(d, b->data + i, 4); }`) has no `lost`
  (`slice 3/4`): the
  check is `4 <= upper(p) - (p + i)`, the index side is the constant, and
  the offset `i` is on the pointer side, which D4 does not take as index
  (about 28 of the 625 check conditions in the ports have this shape).

## Result (2026-12-12)

With the option on, the ports and the 10,400 corpus programs give the same
errors as without it. A `lost` line is an upper bound (Limits); a line
lists every kind present, so the kind rows overlap. Each of the 164 port
`lost` lines is at the location of an error; the corpus lines were not
matched to errors.

| | ports | corpus |
|---|---|---|
| unproven sites (`cannot prove` errors) | 964 | 34,930 |
| `lost` lines (a check the code wrote reaches the site) | 164 | 16 |
| with `kill` | 107 | 6 |
| with `join` | 121 | 11 |
| with `loop` | 114 | 11 |
| with `op` | 71 | 5 |
| with `untracked` | 102 | 3 |
| `other` (no kind) | 21 | 5 |

By port: stb_image 90 of 582, parson 32 of 158, cJSON 21 of 146, lwrb 12
of 17 (6 `kill`, 6 `other`, all library-call sizes), puff 6 of 25, inih
3 of 36. The most common line is `kill join
loop op untracked` (61 in the ports): a check whose fact meets every kind
on its way to the site, so the census does not separate the cause there.

Slice size (D7, R4). The census prints 594 lines in the ports
(570 at an error's location, 24 in `__unsafe` code, which keeps a run-time
check and shows no error; 10 of those are in lz4) and 5,411 in the
corpus.

| | ports | corpus |
|---|---|---|
| lines | 594 | 5,411 |
| N/M, quartiles | 0.21, 0.37, 0.56 | 0.03, 0.20, 0.43 |
| N (statements), quartiles | 6, 14, 25 | 2, 3, 10 |
| M (statements), quartiles | 21, 43, 102 | 6, 9, 407 |

For the median port site, the slice holds 37% of its function's
statements; a quarter of the sites have a slice of a fifth of their
function or less, and some have all of it (N/M up to 1). The slice
counts tracked locations only (Limits), so a site that reads a global or
an array element depends on more than N says. 394 of the 964 port errors
have no line at their location (each error counted: cJSON 57, inih 22 at
19 locations, parson 44, stb_image 271). Before D11 they were outside the census: a kind it does
not cover, bounds the prover does not know, a check with no `x <=
upper(p) - p`, or a site with no CFG node.

Observed drops (D8, R5), from the same runs, at the D8 build (D9 below
changes the `merge` and `call` endings); errors are the same with
the option on and off (ports 10 of 10, corpus 0 programs differ).

| Ending (lines with it) | ports | corpus |
|---|---|---|
| lines | 594 | 5,411 |
| `never` | 435 | 5,100 |
| `merge` | 156 | 362 |
| `call` | 5 | 3 |
| `step` | 0 | 0 |

592 port lines have one ending, 2 have two. Of the 164 port lines with
`lost`, 157 end `never` and 7 `merge`; the 61 lines with `lost kill join
loop op untracked` all end `never`. `never` names no cause (Limits): it
says that on some path to the site the fact the access needs is never in
the prover's main bound set, and that no call, store or join on the
walked paths drops it. A call or a store drops a held fact at 5 port
sites and 3 corpus sites; that is a lower bound for R3, since a drop at a
call inside a loop prints `merge` at the head (guarded facts not seen
either). The three `lost` port lines that end `merge` outside the
widened `for (k ...)` head, read by hand, are loop heads whose loops write
the index (stb_image 4440, `lencodes[n++]` in `while (n < ntot)`; 6536
and 6537, `g->prefix[cur]` and `g->suffix[cur]` in a loop that writes
`cur = g->prefix[cur]`, an array element; their head is the outer loop's
at 6486), with no call in the loop that the fact needs. `revbuf[--revind]`
at 6537 is not a `lost` line. D6's `kill` names a
kill on the slice, not a drop: parson's `array->items[ix]` (2136) is
counted by `capacity` while the code compares `ix` with `count`, and
`count <= capacity` is never known; lwrb's second copies (244, 337, 495)
need `n` within the buffer's size, which no state holds. At parson
670-674 the fact holds on the path that compared `count < item_capacity`
and never on the path through the grow call, whose effect the prover does
not know; the join of the two is not a drop (D8).

The 5 `call` lines in the ports are drops at a call that records no
kill event (D8 classes a call by its node): lz4 1680 (in `__unsafe`
code), and cJSON 253 and parson 1525, where the bound `strlen` gives the
source string holds before the allocation call and not after it (the
review reproduced the drop with `touch()` in place of the allocation).
The 4 `merge` lines in stb_image (2109, 4269) are at a widened
loop head, `for (k = FAST_BITS + 1; ; ++k)`.

Three of the 61 five-kind `never` lines, read by hand: at parson 742
(`object->cells[j]`), `j = (j + 1) & (cell_capacity - 1)` masks with a
non-constant, a write the prover does not follow; at stb_image 2955
(`z->img_comp[n]`, `z->fast_ac[ha]`) and 2986, `n` (`z->order[0]` at
2944, `z->order[k]` for 2986) and `ha` are read from array elements,
which are untracked; both lines hold more unproven accesses than these
(`z->dequant[z->img_comp[n].tq]`, the `huff_dc` and `huff_ac` sums). In each the
comparisons in the source (the loop tests on `i`, `j`, `x`; read from the
code, not from the census) do not bound the failing index, so the fact
holds on no path.

Check time without and with the option, at 196b296 (a node at which no
state changes is not tested, D8): lz4 6.2 s and 7.1 s, stb_image 0.4 s
and 2.7 s, parson 0.1 s and 4.6 s, cJSON 0.07 s and 0.11 s. Before that
skip, parson took 37.8 s with the option.

Merge kinds and loop passes (D9), on the working tree of 2026-12-14
over the same ports and corpus programs; errors are the same with the
option on and off (ports 10 of 10, corpus 0 programs differ), and every
line has one ending.

| Ending (lines with it) | ports | corpus |
|---|---|---|
| lines | 594 | 5,411 |
| `never` | 435 | 5,100 |
| `carried` | 128 | 308 |
| `unbounded` | 18 | 0 |
| `merge` | 8 | 0 |
| `call` | 5 | 0 |
| `call+kill` | 0 | 3 |
| `plain`, `cap`, `step` | 0 | 0 |

Every port `merge` line of D8 is at a widened head. D9 decides 146 of
them: `carried` (the loop's own writes break the fact on the next pass)
or `unbounded` (the fact holds for all 8 passes). Two leave `merge` for
`never`: at parson 584 and 587 the fact does not hold in the entry state
of the widened `for (i = 0; i < cell_capacity; i++)` head at 577, so D9
walks it as a block that is not widened (the fact was not identified
by hand).
In the corpus, the 54 lines that D8 ended `merge` and `never` end
`never` alone (lines paired by location; none read by hand). The 8 port lines left at `merge` (puff 287,
716, 732; stb_image 2007-2009, 6536 and 6537 at the inner `while` head
6488) meet an inner widened head in
a pass or a pass that gave up (the line does not say which), so the
census did not decide them. stb_image 6537:13, `revbuf[--revind]`, prints `unbounded@6536:17`, and
so does 6540, the last `revbuf[--revind]`. `revind` starts at 4096, so
any K below that gives `unbounded` there; the ending does not decide
between a widening loss and no check in the source. The stb_image lines at the
`for (k = FAST_BITS + 1; ; ++k)` heads (2122 and 4274, two each) and
4440 print `carried`. No port `call` line has a kill event on a location the walk
reads; the 3 corpus `call` lines all have one. Check time with the
option: lz4 7.5 s, stb_image 17.4 s, parson 4.6 s, cJSON 0.15 s (D9
runs a head's passes each time a walk meets it).

Roots and first loss (D10), on the working tree of 2026-12-14 over the
same ports and corpus programs; errors are the same with the option on
and off (ports 10 of 10, corpus 0 programs differ), and the endings are
D9's.

| `never` lines | ports | corpus |
|---|---|---|
| lines | 435 | 5,100 |
| with `roots` | 435 | 4,168 |
| with `param` | 435 | 494 |
| with `call` | 332 | 2,946 |
| with `field` | 290 | 666 |
| with `element` | 229 | 39 |
| with `constant` | 198 | 2,124 |
| with `global` | 0 | 31 |
| with `gone` | 175 | 49 |
| `gone` tokens | 494 | 49 |
| of which `before` | 363 | 44 |

A root kind row counts the lines that list the kind. On the ports
`param` is on every `never` line and 363 of the 494 `gone` tokens are
`before`, which does not locate the loss (Limits), so there the fields
narrow a hand read less than the counts suggest. Of the port lines
with `gone`, 85 print one token, 90 print 2 to 12; the 14 lines with 12
are in stb_image 3978-4037 (all `slice N/169`), every token
`before`. The 131
port tokens with a CLASS are `BinaryOperator` 66, `ArraySubscriptExpr`
24, `CompoundAssignOperator` 23, `ConditionalOperator` 15, `CallExpr` 2,
`CStyleCastExpr` 1. Read by hand: lwrb 237 and 244 print
`gone@236:5:ConditionalOperator`, `tocopy = BUF_MIN(buff->size - w_ptr,
n)`, whose value feeds the copy at 237; cJSON 965 prints
`gone@962:10:CStyleCastExpr`, the `(unsigned char)` cast of
`utf8_length - 1` that is the index at 965. The other `gone` tokens were
not read. The 932 corpus `never` lines without `roots` have no root
kind; the two read (`holes/count-address-taken-before.c`, where `m` has
its address taken, and `p/a1_cnt_anon.c`, a member of an anonymous
struct) write constants to locations the census does not track. Check
time with the option: lz4 7.4 s, stb_image 17.5 s, parson 4.6 s, cJSON
0.16 s, as at D9.

Skip reasons (D11), on the working tree of 2026-12-14 over the same
ports and corpus programs (the corpus with no error limit, each program's
output kept apart); errors are the same with the option on and off
(ports 10 of 10 with no error limit; corpus 0 programs differ, compared
under clang's default limit of 20 errors, so later errors of a program
are not compared).

| `skip` lines | ports | corpus |
|---|---|---|
| `cannot prove` errors | 964 | 34,930 |
| census and skip lines at error locations | 964 | 34,930 |
| `skip` | 394 | 29,519 |
| `bounds` | 305 | 28,589 |
| `kind` | 89 | 872 |
| `form` | 0 | 58 |
| `node` | 0 | 0 |

At every error location the lines number exactly the errors; the 24
other port lines are at 17 `__unsafe` locations with no error. 170 corpus
errors have no source location (member accesses such as `f->d` and
`f->n`, in 80 programs; the read one, `spatial/p/w3/c051.c`, has a
flexible array member, and where the access comes from was not traced);
each prints `skip bounds` at `<invalid loc>`, and the counts match. The 394
port skips equal in number the 394 errors with no line before D11. By error text the
port `kind` lines are 44 terminator steps, 35 indexable arithmetic and
10 terminator searches, and the `bounds` lines are 286 subscripts,
dereferences or member accesses and 19 pointers made single. No function
of either set has no CFG (no `node` line), and none gave up: no line
ends `gaveup`, and a build that marked a skip line in a gave-up function
marked none. So every `bounds` row is a pointer whose bounds the prover
does not know in a function it checked, the row the plan sends to a
Phase 1 annotation. Check time with the option: lz4 7.2 s, stb_image
17.0 s, parson 4.5 s, cJSON 0.15 s.

## Checks
- Lit test, written first and seen failing (the option did not exist),
  revised after each attorney round and run again before the build, the
  output of each program stated before the run:
  - `p[i]` with a parameter i and no test: no `lost` (`slice 1/1`);
  - `if (i < b->len) { touch(); return b->data[i]; }`: `lost kill`;
  - a pointer from a call with unknown bounds: no line;
  - fact_from_the_previous_iteration: no `lost` (D5; `slice 8/11`);
  - flag_also_written_from_a_call: `lost other` (only `ok = (i < n)`
    reaches `if (ok)`; the prover's loss is the flag rule, F1);
  - flag_past_the_cap_keeps_nothing: `lost join`;
  - `if (s->pos < n) { touch(); return p[s->pos]; }`: `lost kill`;
  - `for (i = 0; i < b->len; i++) { touch(); s += b->data[i]; }`:
    `lost kill join loop`.
  - added after the corpus run: `p[i] != (unsigned long)-1` (a constant
    wider than int64 crashed the census): no `lost` (`slice 2/3`);
    `&h[pick()]` after
    `h = make(sizeof *h)` (the census counted the compiler's assumption
    `n >= 0`, and `sizeof *h` as a read of h): no `lost` (`slice 3/5`).
    Each seen failing
    first.
  - added after the review: `if (k <= b->len) { touch(); read_from(b->data,
    k); }` and `if (j <= s->len) { touch(); t->len = j; t->data = s->data;
    }`: `lost kill` each (both printed nothing: the census read only a
    check's whole condition, an `&&`, as a comparison); `if (i < n) { j = i
    ^ 1; return p[j]; }`: `lost op`; `if (i < n) return p[i + shift];` with
    a global shift: `lost untracked`.
  - added after the second review: a call with an `int` size (the check
    ends `&& 0 <= k`) and one with a `__counted_by_or_null` size (the
    check holds `||`): `lost kill` each (both printed nothing while the
    census took the check's last conjunct).
  - `TWICE(b->data[i])` after a check and a kill: `lost kill` at the
    error's location (the line printed the macro expansion's location
    with a `<Spelling=...>` suffix).
  - slice size (R4), each line's N/M stated before the run for two
    functions and seen failing first (the line had no `slice` field):
    `return p[i];` alone gives `slice 1/1`; `if (i < b->len) { touch();
    return b->data[i]; } return 0;` gives `slice 3/4 lost kill`. The other
    values, checked by hand for `loop_test_killed_by_a_call` (5/7) and
    `compare_with_the_largest_size` (2/3), were pinned from the output.
  - observed drops (D8, R5): every line's `drop` field stated before the
    build and seen failing first (the line had no `drop` field); each
    passed as stated: `call@` at the call for the eight kill cases,
    `never` for the other eight, and the attorney's trace `touch(); j =
    i; return b->data[j];` gives `call@` at `touch()` (the copy is
    carried). Added after the design review, each seen failing first: a
    store `c->pos = 0` that kills `b->len` gives `call@` at the store
    (was `never`); a loop whose widening drops `i <= 8` gives `merge@` at
    its head (was `none`). Added after the code review, seen failing
    first: `touch()` after `length = strlen(string)` and `length > m`
    gives `call@` at `touch()` (was `step@`, the call records no kill
    event). Added after the advisor's review: the same with a store
    `c->pos = 0` in place of `touch()`, `terminator_after_a_store`, gives
    `call@` at the store (seen failing with `merge@` on an earlier build
    of this work; which commit that build was is not recorded). Two cases pin faults made and
    fixed inside that follow-up, failing only on its unpushed builds: a
    write `r = next_slot()` in the block before the test `r == w` is
    carried (gives `never`; was `call@` at the call, the walk not passing
    the reads on to the earlier block); a pointer `__counted_by(n)` with
    `n = m` in a loop that sets `m = 9` gives `merge@` at the head (was
    `never`, with `n = m` not carried; why the read set missed `n` was not
    checked, and the rule now carries every local write instead).
    Passed when first run, so not tests of a change: `touch()` in a loop
    after the test gives `merge@` at the head (`kill_in_a_loop_shows_at_
    the_head`), and a test on one path only gives `call@` and `never`.
    The `merge@` endings in this item are the D8 build's.
  - merge kinds and loop passes (D9): every line's `drop` field stated
    before the build. Seen failing first: the widening case printed
    `merge@` where `widen@` was expected (`widen` was cut after the design
    review; the case now gives `unbounded@`). With D9: the `n = m` case
    gives `carried@` at the head; the eight kill cases and the store case
    give `call+kill@`; the two terminator cases stay `call@`. The
    loop-with-`touch()` case first gave `call+kill@` at its loop test, a
    call (`read_flag()`); after the code review its test is a parameter,
    it is `kill_in_a_loop_shows_at_the_call`, and its CHECK, changed first
    and seen failing, gives `call+kill@` at `touch()`. Added:
    `swapped_in_the_loop` and `counted_without_a_check` (`unbounded@`;
    with an array of 8, `counted_past_eight_elements_in_eight_passes`
    gives `carried@`, and with 9,
    `counted_past_nine_elements_in_eight_passes` gives `unbounded@`, so
    the two pin K = 8), `joined_sum` (`plain@`), `joined_past_the_cap`
    (`cap@`; the review's control with three flags gives `plain@`), and
    `inner_loop_in_a_pass` (`merge@` at the inner head). This case and the
    cases with 8 and 9 elements passed when first run. No lit case prints
    `plain@` at a loop head inside a pass or `merge@` from a pass that
    gave up; the review could not produce the first.
  - roots and first loss (D10): every `never` line's `roots` and `gone`
    stated before the build. Seen failing first: the six new cases with no
    field printed (`root_from_an_element`, `root_from_a_call`,
    `root_from_a_global`, `root_killed_by_a_call`, `bound_gone_at_a_xor`,
    `bound_gone_before_the_use`). Predictions that were wrong:
    `root_killed_by_a_call` gave `call+kill` while it stored `b->len = 2`
    before the call (the fact held before the kill); the store was
    removed. The 10 existing `never` CHECK lines took their `roots` from
    the build's output, not from a prediction. During the build the bound
    test changed three times: a first test that took any bound other than
    the type range printed no `gone` (relational bounds such as `i - j <=
    3` passed it); a test with the direction fixed by side printed no
    `gone` on `lower_bound_gone_at_a_subtraction`, which fails `k >= 0`
    alone (seen failing on that build); with the direction taken from the
    failing fact, it prints `gone@` at `k = k - u`. The last change, one
    walk for each failing fact, gave `two_bounds_gone_at_two_nodes` (two
    tokens at two nodes) and `two_bounds_gone_at_one_node` (two tokens,
    two CLASSes, at one node); both were pinned from output and not seen
    failing on an earlier build. Added after the code review:
    `no_root_from_a_discarded_call_under_an_if`, seen failing first (it
    printed `call` for `if (c) touch();`, the test then being "a call
    whose parent is not a block"; it is now Clang's `isConsumedExpr`), and
    `relational_bound_kept_past_a_sum`, which passed when first run; with
    the relational arm of the bound test disabled for one build, it
    printed `gone@` at `i = i + k`, one line early. No lit case tests a
    location only on the bound side (`y - x <= c` with y on the index
    side).
  - skip reasons (D11): every new CHECK stated before the build, and the
    one existing error with no line, `pointer_from_a_call` (`q[0]`),
    predicted `skip bounds`. Seen failing first: `pointer_from_a_call`,
    `skipped_contract` (`skip kind` at a `_Pre` call) and
    `skipped_terminator_step` (`skip kind`). Added after the code review:
    `skipped_restrict`, seen failing first (a `restrict` overlap in a
    function with a CFG is reported by the checking pass, which printed no
    skip line; the ports and corpus hold no such error, so the per-location
    check could not see it), and `skipped_form` (an `__ended_by` call, from
    the corpus's `a1_ended3.c`), which passed when first run. No lit case
    prints `node`: a function with no CFG and a site with no node were not
    produced (dead code gives no error). No lit case reaches the `restrict`
    report of a function with no CFG or one the prover gave up on. That
    every error prints a line was checked by key: of the 19 diagnostic
    keys whose text says `Safe C cannot prove`, every use in
    clang/lib/Sema is in `report`, `reportContract`, or one of the two
    `restrict` reports, and each of those prints a skip line.
  - No lit case prints `step`, `gaveup`, `mismatch` or `none`.
- With the option on, the ports census and the Safe C lit tests give the
  same errors as without it.
- Result written here: the line counts by kind over the ports and the
  corpus.
