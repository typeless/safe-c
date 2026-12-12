# Guarded facts: facts from the code, with no `_Where` (design, 2026-12-12)

## Problem
Programs the prover rejects though correct, each because a join or a loop head
loses a fact that the code itself establishes (tests then in
safe-c-where-accept.c and -reject.c, deleted with `_Where`; their programs
are now in clang/test/Sema/safe-c-guarded-facts-accept.c and -reject.c):
- P1 (fact-terms.md P1): a flag set under a test before a loop, tested after
  it. The loop head holds one State, so "found != 0 implies n >= 4" is lost.
- P3 (fact-terms.md P3): a counter cycling 4..7 by
  `if (j == 7) j = 4; else j++;`. Widening drops `j <= 7`: only relational
  tests give thresholds, `==` tests do not.
- P5 (static-bounds.md, Stated facts, Limits, before 5b45472;
  known_gap_fact_stated_again_in_a_loop, now flag_set_before_and_in_a_loop
  with no `_Where`): a fact made before a loop and again
  inside it is two held facts, keyed by statement; the loop-head join keeps
  neither.
- P6 (R2): a held fact is dropped by a write that keeps it, shifted: `i += 1`
  drops "f != 0 implies i < n" where "f != 0 implies i < n + 1" holds.
Before this design, P1 and P3 needed `_Where`; P5 failed with it.

## Requirements
- R1 (user, 2026-12-12): "I expect _Where to be removed. If there needs a
  proof/fact, it should be provided by a dominating node (like a if control
  statement)."
- R2 (user, 2026-12-12): "I am thinking about how to close the gap (dropping
  facts after a write) except SSA, what if an assignment is modeled as a
  function call?"; then, of "Assignment as a call" and "One bound set for each
  guard": "Do they work together?" ... "go ahead".
- R3 (user, 2026-12-12): removing `_Where` is a "separate commit".
- R4 (memory project-static-bounds-poc-goal; static-bounds.md): sound; an
  accepted program is never out of bounds at run time.
- R5 (user, 2026-12-12), on check time. Asked to finish the guarded facts
  with the cap or to build the PDG census first: "you can finish the guarded
  facts with the cap first". Asked then whether "the cap" meant the option
  "unknown plus a cap of 8" (a dead flag's set becomes unknown, and a State
  keeps at most 8 sets) or a static cap (only the first 8 flags have sets):
  "Unknown plus cap". "First": slice-limited sets may replace the cap after
  the census (bounds-from-ownership.md). Reference: lz4.c checked in 5.4 s
  at 44aef09.
- R6 (user, 2026-12-12), asked whether this commit may lose the programs
  HEAD accepted that the Limits below list: "Record as limits".

## Model (the design attorney's counter-design, adopted)
State holds, beside D, one closed bound set G(f) for each flag f (a local
written only with constants or truth values, Analyzer::Flags), for the guard
f != 0. G(f) holds in every concrete state the State covers in which f != 0.
G(f) is a set, or unsatisfiable (no covered state has f != 0). Every State
holds one G per flag (dense storage). At entry each G(f) is D, and rule 1
keeps it in step with D up to f's first write: a `goto` or `switch` can pass
f's declaration, so a test of f may run before any write rule.

1. `State::addLE`, `kill` and `shift` repeat each step on every G, with the
   Deps cascade. A contradiction in G(f), or G(f) pinning f to 0, makes
   G(f) unsatisfiable; it does not make the State dead. This is assignment
   as a call: D's step is the strongest postcondition of the write, valid
   in every covered state, so valid under each guard. Where D's step is a
   kill (a term that may wrap), the guarded fact is dropped too.
2. (Folded into rule 5, design attorney round 2: `f = k` with k nonzero
   gives G(f) := D after the write.)
3. `f = 0`: G(f) := unsatisfiable (rule 5, then rule 1: G(f) pins f to 0).
4. `f = E`, E a pure truth value (as C6): G(f) := the state before the write
   with E assumed, then f set to 1.
5. Any change of f that rules 3 and 4 do not cover (a nonzero constant,
   another truth-valued write, a declaration with no initializer run
   again): G(f) := D after it.
6. A test that shows f != 0 (`f`, `f != 0`, `f == 0` false) meets G(f) into
   D: each bound of G(f) is added to D with addLE; an unsatisfiable G(f)
   makes the path dead.
7. Join: G(f) is the join of the two sides' G(f); unsatisfiable is the
   identity. Loop head: then `widen` with D's thresholds, and `close`.
8. `operator==` compares the G's.
9. `Collect` records the operands of `==` tests both ways, as thresholds.
10. (Removed with `_Where`, R3's commit. It met c into G(x) after
    `_Where(!x || c)`.)
11. After a join, and at entry, a State keeps at most 8 G's that are sets
    (R5): the G's past the 8th set, in Analyzer::Flags order, become
    Unknown (Cost). Inside a block, rules 4 and 5 can make more. With
    the edge rule (Cost), only live flags count: a 9th flag keeps its set
    where 8 earlier flags are dead (dead_flags_leave_room_for_a_ninth).

## How each problem is met
- P1: `found = 0` gives unsatisfiable, `found = 1` gives D with n >= 4; the
  head joins them to n >= 4; `if (found ...)` meets it into D.
- P5: the in-loop `found = 1` under n >= 4; each back-edge side holds n >= 4
  in G or is unsatisfiable.
- P6: where D shifts i (i bounded, no wrap), G's bound on i shifts.
- P3: `j == 7` gives the candidate j <= 7; the fixed point checks it.
- C6 (comparison_flag_in_a_loop): G(f) holds i + 1 < n.

## What this replaces
State::Holds, HeldNames, dropHoldsNaming, keepHoldsOf; Analyzer::HeldFact,
HeldFacts, HeldNames, HeldIds, heldFact, hold, releaseHolds; holdWritten's
fact becomes rule 4.

## Cost
One G per flag in every State; each step on D repeats on each G. Measured
2026-12-12 on lz4.c: 5.4 s with no G, 8.6 s with dense G. All of it is one
function, LZ4_compress_generic_validated: 3 flags, 230 blocks, the same 693
block visits with and without G, so the cost is the replay, not more
iterations. Two of its flags are live in 1 and 10 of the 230 blocks.

So a G has a third kind, Unknown: no bounds, and no replay. An edge into a
block where f is not live (Analyzer::FlagLiveIn, which the flag split
already uses) makes G(f) Unknown. Unknown joins as the top: Unknown with
anything is Unknown. A test of f meets nothing from it. Rule 3, 4 or 5
makes it a set again at f's next write, which liveness puts before any
read. It is sound whatever liveness says, since it holds fewer facts than
any set; wrong liveness only loses facts. lz4.c: 6.2 s (6.0 s with rule
11).

Liveness does not help where many flags are live at once. The review's
test sets N flags in a loop and tests each in the same loop (all live):

| N flags | no G (a3b87c4) | Unknown | Unknown and the cap |
|---|---|---|---|
| 8 | 0.05 s | 0.14 s | 0.10 s |
| 16 | 0.13 s | 0.80 s | 0.46 s |
| 24 | 0.19 s | 3.9 s | 1.55 s |
| 40 | 0.92 s | 42 s | 9.1 s |

So rule 11 caps the sets at 8 in each State, as MaxStatesPerBlock caps the
States of a block. Each step on D in a block then repeats on the 8 sets
the block starts with and on the flags the block writes; the 40-flag test
checks in about 10 times its time with no G. Unknown is sound for the same
reason as above. The flags first in Analyzer::Flags order (VarId order:
first use, usually the declaration) keep their sets, so the choice does not
depend on the order States arrive in.

## Limits
- Only the f != 0 guard: a fact that holds where a flag is 0 (a default-true
  flag cleared in a loop) is not kept. No program in the corpus or the ports
  needs it (the notes and tests: attorney round 1; the ports: Fable's
  sample of 28 sites only).
- One flag per guard; the flag split keeps combinations up to 8 States.
- G holds bounds only; Unit, Objs, NonTerm and TermPaths are not guarded.
- Only flags have a G. A local with one write that is neither a constant
  nor a truth value (`ok = other();`) is not a flag, so `ok = (i < n);
  if (ok) p[i]` keeps nothing; the held facts this replaces kept it for any
  local (review F1, flag_also_written_from_a_call). No program in the
  corpus or the ports needs it (the census did not change). Allowed by R6.
- Past 8 sets in a State, the flags last in Analyzer::Flags order keep
  nothing across a join (rule 11, flag_past_the_cap_keeps_nothing).
  HEAD kept the fact for any number of locals. Allowed by R6.

## Acceptance
- safe-c-guarded-facts-accept.c: the safe-c-where-accept.c programs with no
  `_Where`, the restated fact (P5), a shifted fact on a bounded i (P6).
- safe-c-guarded-facts-reject.c: each partner rejected, including a flag
  rewritten by a truth value with a side effect (rule 5), a shift with i
  unbounded, and the two limits above.
- safe-c-where-accept.c and -reject.c: removed with `_Where` (R3's commit).
  Their programs with no copy here moved to safe-c-guarded-facts-reject.c:
  flag_set_under_a_test_outlives_its_operand,
  fact_from_the_previous_iteration and assume_is_not_a_fact.
- Both safe-c-static-bounds suites, the census, the corpus, test-ports; lz4
  time.

## Rejected
- The zero class G(f == 0), thresholds from `!=` tests and from constants
  written to a flag, and storing a G only where stronger than D: no
  requirement at a location (design attorney, round 1, 2026-12-12: verdict
  OVER-BUILT, counter-design adopted above). The attorney also found the
  soundness gap rule 5 closes: a truth-valued write that is not C6's E kept
  the old G(f).
- Held facts keyed by flag and condition, with a join rule (Fable's ideas 1
  and 2): a write can only drop an opaque fact, so P6 stays (R2).
- A pool of candidate atoms per guard (Fable's idea 3): a shifted atom leaves
  a finite pool, so the pool drops on a write (R2).
- Guard sets replacing the flag split: lz4's `found = (a == b)` form needs
  the split (static-bounds.md, Flag split).
- Flag split at loop heads (Fable's idea 4): lz4's compressor lost 26 sites
  (static-bounds.md, Flag split).
- SSA versions: keep a fact across a write but not across the loop-head join,
  so P1 stays.
- Inferring a callee's range from its body: a caller proves with the
  callee's `_Post` (user, 2026-12-12).
