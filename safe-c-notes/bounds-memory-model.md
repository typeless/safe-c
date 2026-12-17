# A memory model for the static bounds proof (design)

Status, 2026-12-16: design, not built; revised after the design
attorney's round 1. It answers the user's question "What I want to find
is the soundness of our proof system and how it interacts with the C/C++
semantics (represented by the AST or CIR) and the added annotations",
option A of the soundness map (~/Downloads/safe-c-soundness_20261216,
approved: "go ahead"), with the user's amendment of 2026-12-16: "we
should not treat the heap as a opaque object / black box in our model.
We should model it from the first principle as a virtual address space,
and see the allocator like a user program."

## Problem

`safe-c-lean/SafeC/Bounds.lean` proves an ideal checker sound. Its facts
are any predicate on the state: its store and call rules are exact, and
its one kill rule is for an assigned variable (`assignKills`, hole
`need_assignKills`). The prover's facts are constraints on paths (a
local, a field, `*p`, `p->f`), and its kill rules say which path facts a
store, a call or a declaration keeps (static-bounds.md:491-492: "A field
path keeps its facts across a call or a store through a pointer when
nothing the call or store writes can overlap it"). The soundness map
names 19 faults, all fixed, that tests found; each one is a kill rule
that kept a path fact it had to drop. Option A asks to "prove each kill
and keep rule". A logic with no paths has no such rule to state, so the
model's facts are atoms over paths.

## Requirements

- R1. Each fault in scope is a program, and has a hole: with its switch
  off the program is accepted and its run reaches an out-of-bounds
  access (soundness-map.html, option A: "Each fault in section 5 becomes
  a rule that the proof needs, with a hole theorem"; Bounds.lean
  `need_*`).
- R2. Main theorem: with every switch on, an accepted program never
  reaches an out-of-bounds access (Bounds.lean `bounds_sound`).
- R3. Facts are atoms over paths and each statement drops facts by one
  explicit test (option A; static-bounds.md:491-492).
- R4. safe-c-lean's convention (COVERAGE-2026-11-30b.md:7-11, check.sh):
  one switch per rule, a main theorem, an accepted program proved
  accepted with the main theorem applied, a hole run in the kernel, no
  `sorry`, imported from `SafeC.lean`. As in Bounds.lean, each switch
  cites its static-bounds.md line.
- R5. A side condition a proof needs that the prover may not meet is
  probed on `build.noindex/bin/clang`; a wrong accept is a fault to
  report (CLAUDE.md, "Fix the class").

## Scope

Option A covers all 19 faults, struct invariant rules 1–5 and the
annotation rules. It is delivered in two slices; slice 2 completes it.

Slice 1, each with a switch and a hole:

| Faults | Program shape |
|---|---|
| fact_on_star_q_outlives_q_increment | fact on `*q`; `q = q + 1`; access `a[*q]` |
| deref_after_redeclaration, deref_after_literal, deref_after_struct_assignment | `r = &t`; fact on `*r`; a store to `t`'s cell (a declaration, a literal and a struct assignment each write their object, static-bounds.md:525-532); access `a[*r]` |
| field_of_array_after_call | fact on a cell of escaped `t`; a call that stores through a pointer to `t`; access |
| field_of_array_after_store | `q = &t + o`; fact on `t`'s cell o; a store through `q`; access |
| read_after_atomic_store | fact on `*r`; an element the checker does not classify (an atomic store through a pointer); access |

Slice 1, main theorem only: deref_after_union_redeclaration. Its cause
was a walk that missed a syntax form (a union member); the model's
address-of has one form, so no switch can restore the miss.

Slice 2:

- The three escape-walk faults deref_after_decay_in_vla_sizeof,
  deref_after_decay_in_vla_operand and deref_after_address_in_vla_operand
  (static-bounds.md:559-564): they need an evaluated `sizeof` in the
  language.
- The five faults where the CFG leaves out an evaluated expression
  (deref_after_store_in_vla_operand, …_asm_in_vla_operand,
  …_store_in_vla_typeof, …_store_in_nested_vla_operand,
  …_store_in_nested_vla_sizeof): the link from C to the CFG; the model
  proves the rule the fix relies on (an unclassified element drops
  every fact).
- volatile_pointee: reads that may differ.
- step_after_atomic_store, local_redeclared: string terminator facts.
- Struct `_Invariant` rules 1–5; the kill and keep rules of
  static-bounds.md:494-498 (C library calls), :500-505 (a pointer store
  keeps integer paths), :512-514 (fresh allocation), :515-519 (`_Take`,
  `_Set`); `free`.

## Design

- Memory: one flat address space; each address holds an integer or a
  pointer. Mapped: each function's frame (locals and compound literals
  at fixed offsets; no recursion) and the globals. Slice 1's pointers
  point only to integer cells (Safe C keeps integers from becoming
  pointers; a pointer to a pointer is slice 2), so a pointer local's
  own cell is never reached by a pointer.
- A pointer is an address and the bounds `[lo, hi)` it carries in
  runtime mode; an access outside them is UB (static-bounds.md:10-13,
  :108). `&x + e` has x's frame range as bounds; `p + c` keeps them;
  `narrow(p, n)`, a `__counted_by(n)` result, has `[p, p + n)` and is
  itself an obligation that those are inside p's bounds
  (static-bounds.md:112).
- The allocator is a function over a global array, checked like any
  other: `malloc(n)` with `if (0 <= n && n <= room)` returns
  `narrow(&arena + (N - room), n)` and lowers `room`; otherwise it stops
  (a stop is not UB). `room <= N` is a precondition of the whole
  program, as Bounds.lean's start facts.
- Paths: `var x o` (cell o of local or global x) and `deref p o` (the
  address p holds, plus o). Ghost terms: the room above and below
  pointer local p (`hi - p`, `p - lo`).
- Statements: an integer store to a path (a declaration, a compound
  literal and a struct assignment are such stores); `p = &x + e`;
  `p = p + c`; `p = narrow(p, e)`; `p = f(args)`; `x = f(args)`; an
  unclassified element (a store through a pointer the checker does not
  classify); a checked access through a path or through a pointer
  local; `stop`; `seq`, `if (a < b)`, `while (a < b)`.
- Escape: the locals whose address the program takes anywhere, computed
  once from the text (static-bounds.md:542-548). Invariant: every
  pointer's bounds lie in an escaped local or the globals.
- Facts: atoms `X - Y <= c` over paths, ghost terms and 0. The checker is
  an inductive judgment over atom sets, as `Ok` is over predicates; a
  loop's head set is one the body keeps.
- Drop: each fact has a footprint and each statement a may-write set,
  both symbolic regions read in the state before the statement (a cell
  of a local; the cell at offset o past pointer local p; every escaped
  local and the globals; everything). One test drops a fact whose
  footprint meets the may-write set.
- Switches (exemptions in the one drop test, as Bounds.lean's relaxed
  rules): (pointer write, a path through that pointer); (integer store
  to a local's own cell, a path through any pointer); (call or store
  through a pointer, a cell of an escaped local); (unclassified element,
  every path).
- Proof: a meets table with one soundness lemma; the cells a path reads
  are inside its footprint; a frame lemma; one lemma per statement that
  its writes are inside its may-write set, under the escape invariant.

Not reused: `Defs.lean`'s `Mem`, `Val`, `rd` and `wr`. Its locals live
in an environment (`abbrev Env := Var → Val`), so "a local whose
address is taken" (static-bounds.md:542-543) cannot be stated; its
memory is a list of separate blocks, not one address space.

## Surface comparison (2026-12-16)

Trigger (a) and (c). Candidates: K1, a footprint for each fact and a
may-write set for each statement, with one drop test; K2, one kill
function for each statement form, as the prover's arms. Verdict: K1.
The rule whose breach made five of the faults in scope ("a statement
that writes a cell of an escaped object drops every fact a pointer may
read it through") is one definition in K1 and a clause in six arms in
K2; a new kind of fact costs K1 one lemma and K2 a case in up to seven
arms. The prover's own kill is one primitive (`killPaths`) given a
predicate over a path's root and whether it goes through a pointer,
which is K1's shape. Regions are symbolic, so the prover's keep of
`p->g` across `p->f = v` (SemaSafeCBounds.cpp, the `Other` test in the
store arm: "Another field of the same object is other bytes") is in the
model and proven.

## Surface comparison: the place key (2026-12-17)

Trigger (a) and (c), for field places (F5's memory part). Candidates:
K1', one `Cells` map keyed by `variant<Cell, FieldPlace>`; K2, a second
`FieldCells` map. Verdict: K1'. With the join naming a disagreeing
place, K2 restates `State::operator==`, `define`'s erase by held value,
the join and widen for the second map (an omitted restatement compiles
and is unsound or silently empty), where K1' covers both kinds at each
site. The per-register address is one sum (`SlotAt` or `FieldAt`), as
a slot offset and a field offset exclude each other. The drop rule
keeps D4's shape: one test of a place against the may-write value
(`CellWrite`, `AnyWrite`). The design attorney cut the
volatile/atomic exclusion: the lowering never emits a `load` of such a
type.

Left unproven by the model: that the prover drops at least what the
model drops at each statement, that its escape set covers the model's
(the prover also keeps a set per state, `State::Escaped`), and that each
CFG element maps to one statement form. R5's probes test the first two;
a certificate checker would check them on each run.
