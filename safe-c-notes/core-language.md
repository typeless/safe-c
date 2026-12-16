# A core language for the bounds prover (design)

Status, 2026-12-16: design, not built. It replaces the language of
bounds-memory-model.md (kept as the record of the attorney's rounds 1-3
on it); that note's memory model, allocator and K1 verdict carry over.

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

## Problem

Of the 19 soundness faults the soundness map lists, 13 were a syntax
form that one walk or one arm of the prover did not handle: a union
member (1), a `sizeof` operand the escape walk skipped (3), an
expression the CFG leaves out of a VLA size (5), a compound literal (1),
an atomic store (2), a field read through a pointer to a volatile
struct (1). The prover classifies Clang's syntax in
several places (the Collector walk, `transfer`, `nonTermAfter`,
`writtenLValue`), and each place must name every form. Its assumptions
(type ranges, counts, `_Pre`, invariants, library facts, `__unsafe`) are
spread over the same code, so the trust a verdict rests on cannot be
listed. A core language with one lowering moves the syntax to one
place, and makes each assumption and each obligation a statement.

## Requirements

- C1 (user, "a core language with all the prerequisite facts and
  without all the irrelevant noises"): the prover reads only the core.
  Each fact it may assume is an `assume` statement with its source, and
  each obligation is a `check` statement with its kind.
- C2 (user, "support C/C++/Objc if possible"): the language admits the
  constructs of C, C++ and Objective-C after lowering. The proven
  fragment may be smaller; what is outside it is listed.
- C3 (user, the heap sentence): one flat address space; the allocator is
  code in the core language.
- C4 (R-model, static-bounds.md:14-15, decided 2026-12-03): the analysis
  runs in Sema from AnalysisBasedWarnings over the Clang CFG, so
  `-fsyntax-only` runs it.
- C5 (R-verdict, static-bounds.md:102-104; R-text): each `check` names
  the expression CodeGen keys the check on, and an unproven one is an
  error that names the check to write.
- C6 (the user's "leave it", unsequenced code is accepted): a read that C
  leaves unsequenced with a store to the same place gives no fact
  (static-bounds.md, Prover).
- C7 (option A, approved "go ahead"): a Lean semantics of the core, a
  logic over it proven sound, and for each fault in a slice a switch
  and a hole; slice by slice until A's list is covered.
- C8 (safe-c-lean convention, COVERAGE-2026-11-30b.md:7-11): one switch
  per rule, a main theorem, an accepted program, a hole, no `sorry`.

## Where to lower from (measured 2026-12-16, build.noindex at 667c832)

| Source | C | C++ | Objective-C | Losses |
|---|---|---|---|---|
| Clang AST | yes | yes, all implicit (conversions, destructors, temporaries) | yes | every implicit behaviour is the lowering's to find |
| Clang CFG (Sema) | yes | implicit and temporary destructors, lifetimes, exception edges in try blocks are build options (AnalysisBasedWarnings.cpp:3732-3738; CFG.h:1311) | yes | leaves out some evaluated expressions (the five VLA faults) |
| CIR | yes | yes: `cir.cleanup.scope`, `cir.try`, `cir.eh_token`, `cir.vtable.*` on a probe with a temporary, try/catch, a lambda, a virtual call, `new[]` | no: "ClangIR code gen Not Yet Implemented: declaration of kind: ObjCInterface" | built only after Sema succeeds; erases bounds; one evaluation order; locations at macro expansion points (cir-prover.md) |

C2 and C4 rule out CIR as the source; the AST under the CFG's elements
is read where the CFG leaves expressions out.

## Design

Three layers.

### 1. The core language

- Memory: as bounds-memory-model.md: one flat address space of cells;
  a cell holds an integer of a width and signedness, or a pointer
  (address, `lo`, `hi`). The stack is a region of it: a call pushes a
  frame (recursion allowed); globals are mapped at start.
- A function: parameters, frame slots (each local or temporary whose
  address the program takes, with its layout), registers (locals whose
  address it never takes), and blocks.
- Instructions:
  - `r := op(a, b)`: integer and pointer arithmetic, wrapping at the
    width; `r := narrow(p, n)` gives `[p, p + n)` and is an obligation
    that those lie inside p's bounds.
  - `r := load τ a`, `store τ a v`.
  - `r := slot s`: the address of frame slot s, its storage begun;
    `end s`: its storage ended (a declaration run again begins it
    again; a destructor or scope exit ends it).
  - `r := havoc τ`: a value the analysis may not know (a volatile read,
    a read unsequenced with a store to the same place, an
    uninitialized read).
  - `effect`: an unclassified operation; it may write any memory a
    pointer may reach. The lowering's default for anything it does not
    classify.
  - `r := call f(args)` and `r := call_indirect σ(fp, args)`, each with
    a normal and an unwind successor; σ is a signature with a contract
    or none (a none call is an `effect`).
  - `assume φ ⟨source⟩`: φ holds here; source is one of type range,
    count annotation, `_Pre` at entry, `_Post` after a call, struct
    invariant, loop invariant, library fact, `__unsafe`.
  - `check φ ⟨kind, expression⟩`: an obligation.
- Terminators: `br`, `cond_br`, `switch`, `ret`, `resume` (unwind to the
  caller), `stop` (trap, abort, a no-return call).

How each language lowers (the lowering is the one place that reads
syntax):

| Construct | Core |
|---|---|
| C `goto`, `switch`, loops | blocks and terminators |
| declaration, compound literal, struct assignment, union member | `slot`, stores of each cell; a union member is an offset in one slot |
| VLA, `sizeof` of a VLA | `slot` with a computed size; the size expression's operations lowered where C evaluates them |
| volatile, atomic | `havoc` on read; atomic read-modify-write as `effect` until classified |
| C++ constructor, destructor, temporary | calls, with `slot`/`end` for storage (the CFG's implicit and temporary destructors) |
| C++ exceptions | unwind successors, landing blocks, `resume` |
| C++ virtual call, function pointer | `call_indirect` through the loaded pointer |
| C++ `new`, `delete` | calls to `operator new`/`delete`, code in the core over the arena |
| C++ references, lambdas, templates | pointers; a closure record and a call; instantiated code only |
| Objective-C message send, block call | `call_indirect` with the method's or block's signature |
| ARC retain, release, autorelease pool | calls (their bounds effect: none on integer cells; ownership is another model) |
| `@try`, `@catch` | unwind successors |
| non-fragile ivar | a load of the ivar's offset global, then pointer arithmetic |

### 2. A logic over the core

A predicate at each block, a rule for each instruction, one keep rule
over may-write sets (K1, bounds-memory-model.md), a switch per fault, and
soundness against the semantics: an accepted program reaches no `check`
that fails.

### 3. The prover's facts

The prover's atoms `X - Y <= c` are one instance of layer 2. That the
prover's facts at each block satisfy layer 2's rules is not proven in
Lean; a checker that reads the prover's facts for each block and checks
each edge would check it on every run (option B of the soundness map).

## Slices

- Slice 1: the C fragment of the core (no unwind, no `call_indirect`),
  the allocator, and the seven holes of bounds-memory-model.md's slice 1.
- Later: C++ (unwind, `call_indirect`, constructors and destructors),
  Objective-C, strings, struct invariant rules 1-5, the C library lists,
  and the rest of option A.

## Open for the surface comparison

- The layers: atoms only, predicates only, or both as above.
- The core's control: blocks and terminators, or structured statements
  with a `goto` form.
- Locals: every local in a frame slot, or registers for those whose
  address is never taken.
