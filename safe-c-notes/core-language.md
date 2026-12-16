# A core language for the bounds prover (design)

Status, 2026-12-16: design, revision 2, not built. It replaces the
language of bounds-memory-model.md (kept as the record of the
attorney's rounds 1-3 on it); that note's flat address space and
allocator carry over. Revision 2 answers the design attorney's round 1
and records the surface comparison's verdicts (Decisions, below).

The user's decisions that open it, 2026-12-16, verbatim:

- "What I want to find is the soundness of our proof system and how it
  interacts with the C/C++ semantics (represented by the the AST or CIR)
  and the added annotations"
- "we should not treat the heap as a opaque object / black box in our
  model. We should model it from the first principle as a virtual
  address space, and see the allocator like a user program."
- "my motivation is the desire to make the prover work on a core
  language with all the prerequisite facts and without all the
  irrelevant noises (like particular syntax elements)"
- "I'd like the core language to support C/C++/Objc if possible"

The last two reopen cir-prover.md's Decision for the prover's input
language only; R-model (C4 below) stays.

## Problem

Of the 19 soundness faults the soundness map lists, 13 were a syntax
form that one walk or one arm of the prover did not handle: a union
member (1), a `sizeof` operand the escape walk skipped (3), an
expression the CFG leaves out of a VLA size (5), a compound literal (1),
an atomic store (2), a field read through a pointer to a volatile
struct (1). The prover classifies Clang's syntax in several places (the
Collector walk, `transfer`, `nonTermAfter`, `writtenLValue`), and each
place must name every form. Its assumptions (type ranges, counts,
`_Pre`, invariants, library facts, `__unsafe`) are spread over the same
code, so the trust a verdict rests on cannot be listed. A core language
with one lowering moves the syntax to one place, and makes each
assumption and each obligation a statement.

## Requirements

- C1 (user, "a core language with all the prerequisite facts and
  without all the irrelevant noises"): the prover reads only the core.
  Each fact it may assume is an `assume` statement with its source, and
  each obligation is a `check` statement with its kind.
- C2 (user, "support C/C++/Objc if possible"): each construct of C, C++
  and Objective-C lowers to the core. This asks for a lowering per
  construct, not a core form per construct: a form is added only where
  a construct cannot lower without it. The proven fragment may be
  smaller; what is outside it is listed.
- C3 (user, the heap sentence): one flat address space; the allocator is
  code in the core language.
- C4 (R-model, static-bounds.md:14-15, decided 2026-12-03): the analysis
  runs in Sema from AnalysisBasedWarnings over the Clang CFG, so
  `-fsyntax-only` runs it.
- C5 (R-verdict, static-bounds.md:102-104; R-text,
  closing-fact-gaps.md:76-77): each `check` names the expression
  CodeGen keys the check on, and an unproven one is an error that names
  the check to write.
- C6 (static-bounds.md:91-95): a read that C leaves unsequenced with a
  store to the same place gives no fact.
- C7 (option A of the soundness map, approved "go ahead"): a Lean
  semantics of the core, a logic over it proven sound, and for each
  rule a fault broke a switch and a hole; slice by slice until A's list
  is covered.
- C8 (safe-c-lean convention, COVERAGE-2026-11-30b.md:7-11): one switch
  per rule, a main theorem, an accepted program, a hole, no `sorry`.

## Where to lower from (measured 2026-12-16, build.noindex at 667c832)

| Source | C | C++ | Objective-C | Losses |
|---|---|---|---|---|
| Clang AST | yes | yes, all implicit (conversions, destructors, temporaries) | yes | every implicit behaviour is the lowering's to find |
| Clang CFG (Sema) | yes | implicit and temporary destructors on; exception edges off at the prover's site (AnalysisBasedWarnings.cpp:4211, copied at :4345-4348) | yes | leaves out some evaluated expressions (the five VLA faults) |
| CIR | yes | yes: `cir.cleanup.scope`, `cir.try`, `cir.eh_token`, `cir.vtable.*` on a probe with a temporary, try/catch, a lambda, a virtual call, `new[]` | no: "ClangIR code gen Not Yet Implemented: declaration of kind: ObjCInterface" | built only after Sema succeeds; erases bounds; one evaluation order; locations at macro expansion points (cir-prover.md) |

C2 and C4 rule out CIR as the source. The lowering reads the Clang
CFG, and the AST under its elements where the CFG leaves expressions
out. The VLA rule of cir-prover.md:252-258 (a write or a jump in an
evaluated VLA size expression is an error) stays a Sema error ahead of
the lowering.

## Design

Three layers; slice 1 builds the first two.

### 1. The core language

- Memory: one flat address space of bytes. An integer of width w
  occupies w bytes, little-endian; a load at a type reads the bytes
  there, so a narrower store changes part of a wider field
  (static-bounds.md:503-505). A pointer stored at an address also
  records its bounds `[lo, hi)` for that address, and a store to any of
  its bytes erases them. The stack is a region of the space: a call
  pushes a frame, recursion allowed; globals are mapped at start.
- A function: parameters, frame slots, registers, blocks. Each slot and
  register names the declaration or expression it lowers (C5). The
  lowering puts every local in a slot; promotion over the core then
  makes registers (Decisions, D3).
- Instructions:
  - `r := op(a, b)`: integer and pointer arithmetic, wrapping at the
    width; `r := narrow(p, n)` gives `[p, p + n)` and is an obligation
    that those lie inside p's bounds.
  - `r := load τ a`, `store τ a v`.
  - `r := slot s`: the address of frame slot s. A declaration reached
    again stores its initializer, or a `havoc` value with none
    (static-bounds.md:525-532).
  - `r := havoc τ`: a value the analysis may not know (a volatile read;
    a read unsequenced with a store to the same place, C6).
  - `effect(a1, ..., an)`: an unclassified operation on its operands;
    it may write any memory a pointer may reach, and no register. The
    lowering's default for anything it does not classify
    (static-bounds.md:565-568).
  - `r := call f(args)` and `r := call_indirect σ(fp, args)`; σ is a
    signature with a contract or none (a none call is an `effect` on
    its arguments).
  - `assume φ ⟨source⟩`: φ holds here; source is one of type range,
    count annotation, `_Pre` at entry, `_Post` after a call, struct
    invariant, loop invariant, library fact, `__unsafe`.
  - `check φ ⟨kind, expression⟩`: an obligation.
- Terminators: `br`, `cond_br`, `ret`. A `switch` is a `cond_br` per
  case. `abort`, a trap and a no-return call branch to a block that
  branches to itself; it has no exit edge to prove.

How each language lowers (the lowering is the one place that reads
syntax):

| Construct | Core |
|---|---|
| C `goto`, `switch`, loops | blocks and terminators |
| declaration, compound literal, struct assignment, union member | `slot`, stores of each byte range; a union member is an offset in one slot |
| VLA, `sizeof` of a VLA | `slot` with a computed size; the size expression's operations lowered where C evaluates them |
| volatile, atomic | `havoc` on read; atomic read-modify-write as `effect` until classified |
| C++ constructor, destructor, temporary | calls on the object's slot (the CFG's implicit and temporary destructors) |
| C++ `throw`, `try`, `catch` | the throw stores a flag in a global and returns; each call site in a try or with destructors pending loads the flag and branches to its landing block |
| C++ virtual call, function pointer | `call_indirect` through the loaded pointer |
| C++ `new`, `delete` | calls to `operator new`/`delete`, code in the core over the arena |
| C++ references, lambdas, templates | pointers; a closure record and a call; instantiated code only |
| Objective-C message send, block call | `call_indirect` with the method's or block's signature |
| ARC retain, release, autorelease pool | calls (no bounds effect on integer bytes; ownership is another model) |
| `@try`, `@catch` | the flag form, as C++ |
| non-fragile ivar | a load of the ivar's offset global, then pointer arithmetic |

### 2. A logic over the core

A predicate on the state at each block, a rule for each instruction, a
keep rule over may-write sets (a predicate whose footprint the
instruction's may-write set does not meet holds after it), one switch
per rule a fault broke, and soundness against the semantics: an
accepted program reaches no `check` that fails. A back edge is an edge
to a block at or before its source in the lowering's block order, as
the prover's `Index[Succ] <= BI` (SemaSafeCBounds.cpp:7216); a loop
head's predicate is one the body keeps.

### 3. The prover's facts

Paths, atoms `X - Y <= c`, each atom's denotation as a predicate and its
footprint, and the keep rule derived for atoms. Built with the checker
that reads the prover's facts for each block and checks each edge
against layer 2 (option B of the soundness map); not in slice 1
(Decisions, D1).

## Build order (C1)

1. Lean: layers 1 and 2 for slice 1, promotion and the escape set over
   the core, the switches and holes, an accepted program.
2. C++ in Sema: the core's data types and the lowering from the CFG; a
   `-cc1` flag that prints the core; lit tests of the lowering, one per
   lowering row and one per lowering fault below.
3. The prover over the core: the fact domain and kill rules rewritten
   to read core instructions (most of SemaSafeCBounds.cpp:1476-7655,
   cir-prover.md:160). It runs beside the old prover; their verdicts are
   compared on clang/test/Sema/safe-c-* and the six ports until they
   agree, then the old prover is removed.
4. Layer 3 and the checker.
5. C++, then Objective-C: the flag form, `call_indirect` with
   contracts, constructors and destructors.

## Slices

Slice 1, the fragment: bytes, slots, registers, `op`, `narrow`, `load`,
`store`, `slot`, `havoc`, `effect`, `call`, `assume`, `check`, `br`,
`cond_br`, `ret`; the allocator; promotion and the escape set. Left
out: `call_indirect` (C function pointers with contracts,
static-bounds.md:227-230, come with step 5), the flag form.

Switches and holes (bounds-memory-model.md:55-61, :125-129), one per
rule:

| Rule | Faults |
|---|---|
| a pointer write drops the paths through that pointer | fact_on_star_q_outlives_q_increment |
| a store to a slot drops the paths through any pointer that may reach it | deref_after_redeclaration, deref_after_literal, deref_after_struct_assignment |
| a call or a store through a pointer drops the bytes of every escaped slot | field_of_array_after_call, field_of_array_after_store |
| an `effect` drops every path | read_after_atomic_store |

Lowering faults (the lowering's; a lit test each, step 2):
deref_after_union_redeclaration, the three `sizeof` faults, the five
VLA faults, volatile_pointee, step_after_atomic_store. In the core the
escape set is computed over instructions, so a missed syntax form
cannot hide an address; what the lowering must get right is that it
emits every evaluated operation.

## Trusted links

1. The lowering, from the CFG and the AST to the core.
2. No access through a pointer into a popped frame: frames reuse
   addresses, so a fact on a slot kept across an unknown write needs
   it. It is a premise of the main theorem; Safe C's ownership rules
   are meant to keep it.
3. Until step 4: the prover's facts satisfy layer 2.
4. Each `assume` with no `check` that proves it: library facts,
   `__unsafe`, `_Post` of an external function. The list of such
   `assume`s in a function is its trust inventory.

## Decisions

Surface comparison, 2026-12-16 (dispatch on core-language.md at
40cb91f; the verdict text is quoted where it decides):

- D1, layers: both, predicates proven sound and atoms as an instance.
  Over atoms only: "the soundness theorem covers every fact the prover
  may hold" is structural with predicates and conventional with atoms
  (the prover's State also holds Unit, NonTerm, TermPaths, Objs,
  Escaped, Guards, and up to 8 States per block,
  SemaSafeCBounds.cpp:207-316, :6728-6733). Over predicates only: only
  a layer with a denotation for atoms can host the checker. The
  verdict's limit applies: without the checker, both equals predicates
  only, so slice 1 builds layers 1 and 2.
- D2, control: blocks and terminators. The prover's facts are per CFG
  block and per edge (SemaSafeCBounds.cpp:6965, :7127, :7207-7216), and
  C4 fixes the CFG as input; structured statements need entry at a
  label for each form and a map from CFG blocks to tree positions.
  Divergence from the cohort's structured `exec` (Bounds.lean:37-54) is
  declared here.
- D3, locals: registers for locals whose address is never taken, slots
  for the rest, with the verdict's two conditions: a slot is the
  default, and a local is a register only when no use needs its
  address. Built as the verdict's alternative: the lowering puts every
  local in a slot, and promotion over the core turns a slot whose
  address is used only as a `load` or `store` address into a register.
  The decision is then a match over the core's instructions, inside the
  Lean model, not a walk over AST forms (the walk that missed four).
  The escape set over the remaining slots keeps static-bounds.md:509-511
  (a field of a local struct whose address is never taken survives
  every call and store through a pointer); dropping it would be a
  regression against the ports.

Design attorney round 1 (40cb91f), cut in revision 2: storage end and
begin events, the unwind successor and `resume`, `switch`, `stop`, a
switch per fault (now one per rule), `havoc` for uninitialized reads.
