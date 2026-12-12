# Stated facts: design record (2026-12-11)

Superseded 2026-12-12: `_Where` is removed, and the code makes these facts
(guarded-facts.md, R1 and R3).

## Problem (rejected today, programs in the accept partners below)
- P1. A flag set before a loop and tested in it: the loop head holds one State, so
  the flag's fact is lost (static-bounds.md, "A block keeps one state for each
  value of its flags": "Lost: a flag set before a loop").
- P2. A comparison flag tested with no join between: `int f = (i + 1 < n); ...
  if (f) p[i + 1]` (the flag design cut a split at a comparison assignment).
- P3. A loop bound that no branch condition states is dropped at the head
  (static-bounds.md, Prover: "with none, it is dropped"): `j` cycling 4..7 with
  `if (j == 7) j = 4; else j++;` loses `j <= 7`.
- P4. The difference-bound domain holds no implication (`found == 0 || n >= 4`).

Request (user, this session): represent facts "as expressions/values like those for
the AST, but only evaluable at compile-time (like how Lean 4 handles Props and
proofs)"; "give it a shot (and at least learn more from doing it)".

## R
- R1. A programmer states, at a program point, an integer fact the prover cannot
  infer, and the prover carries it past joins and loop heads.
- R2. A stated fact is proven where stated, never trusted.
- R3. Erased: no run-time effect.
- R4. The existing condition language (static-bounds.md, Conditions) and prover; the
  check stays decidable.

Limit, stated: pointer facts (where a pointer points, its room) are not in the
condition language and are out of scope. The flag split covers lz4's pointer case.

## Finding behind S
Whether a condition holds in a State is decidable: the prover never needs a proof
term saying how (it is the tactic, as `by omega`). What it loses is information:
disjunction (P4) and bounds widening drops (P1, P3). Lean's proof terms add nothing
here; Lean's propositions attached to values (`{b : Bool // b -> n >= 4}`, `Fin n`)
are the half that restores information.

## S (first draft)
Superseded by the Decision below (C1-C6); the W candidates are kept for the
record of the choice.

### W: three candidates for a write while held
- W1 re-prove or error: an error at the write when cond fails after it.
- W2 kill: the write drops the fact; to keep it, the code states it again.
- W3 re-prove or kill: cond is re-proven after the write; if it fails the fact is
  dropped (a later unproven site gets a note naming the write).

## Rejected
- B. Proof values: a ghost local of a proposition type (`_Fact(n >= 4) h`), used by
  `_Use(h)`. P1 needs h valid only where found != 0, a dependent pair B cannot
  type without S's implication; the prover builds every proof, so h carries no
  information beyond its type.
- Declaration placement `int x = 0 _Where(...)`: a GNU attribute after an
  initializer does not parse ("expected ';'"), and before `=` the declared name is
  not in scope ("use of undeclared identifier 'x'"; with a global of the same name
  it would bind to the global). Needs parser work.
- Scope-held facts ("holds in x's lexical scope", assumed at block starts): unsound,
  as a CFG block start can precede the declaration (loop body, second iteration),
  and a goto can enter the scope; the State-held set replaces it.

## Acceptance programs
In clang/test/Sema/safe-c-where-accept.c and safe-c-where-reject.c (deleted
in 98040ac; the programs that do not test `_Where` are in
safe-c-guarded-facts-accept.c and -reject.c), each accepted one rejected
at 44aef09:
- P1 (flag_before_a_loop, flag_tested_after_a_loop); partner:
  flag_set_again_without_the_fact.
- P2 (comparison_flag_in_a_loop, no _Where); partners:
  comparison_flag_reads_too_far, comparison_flag_outlives_its_operand.
- P3 (bound_without_a_threshold); partner: bound_one_too_wide.
- A false fact: fact_not_shown.

## Decision (2026-12-11)
- Design attorney (flag-attorney, round on this file): OVER-BUILT. S as drawn fails P2
  under every write rule (the statement after `int f = (i + 1 < n);` cannot be proven:
  f has no relation to i or n). Re-adding unconditional atoms after joins is replaced
  by loop thresholds; the truth-value rule is replaced by C6. Counter-design adopted:
  - C1 `_Where(cond);`, cond over integer locals and parameters whose address is
    never taken, not volatile; comparisons joined by `&&`, optionally after `!x ||`.
  - C2 proven where written, in each State; `!x ||` by assuming x as on a true edge.
  - C3 an unconditional cond: its comparisons are loop-head thresholds, as branch
    conditions' are; nothing is held.
  - C4 an implication: held in a sorted set in State, intersected at joins and loop
    heads (as NonTerm); its atoms are assumed on the true edge of a test of x.
  - C5 a write to a variable a held fact names drops it (W2).
  - C6 `x = E`, E a truth value over integer locals and parameters with no side
    effects and not naming x, holds "x != 0, so E"; the true edge of a test of x
    assumes E.
- User (AskUserQuestion, this session): "Statement first (Recommended)" over values
  and over both; the value form waits for a program the statement cannot state.
- W1 against W3 (the attorney's surface-compare question) no longer arises: C5 with
  C6 meets every acceptance line.
- Second guard spelling: `!x ||` joins `return == 0 ||` (the _Post terminated form);
  both read as "the left side false, so the right side".
