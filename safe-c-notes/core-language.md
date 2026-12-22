# A core language for the bounds prover (design)

Status, 2026-12-16: design, revision 8; slice 1 built in Lean (Slices);
build step 2, the C lowering, pushed at 0dcb36e (Step 2 as built). It replaces the
language of bounds-memory-model.md (kept as the record of the
attorney's rounds 1-3 on it); that note's flat address space and
allocator carry over. Revision 2 answered the design attorney's round 1
and recorded the surface comparison's verdicts; revisions 3 and 4 answer
rounds 2 to 6 (Decisions, below). Rounds 5 and 6 found revisions 5
and 6 minimal.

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

Since 2026-12-22 this prover is the only one (Cut-over, under Decisions).
Below, "the old prover", SemaSafeCBounds.cpp and .h, and the options
`-safe-c-core-compare`, `-safe-c-core-report` and `-safe-c-bounds-census`
name what was removed then; 356b114 is the last commit that has them.
safe-c-core-compare.c is now safe-c-core-verdicts.c.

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
  rule that keeps a program from being accepted a switch and a hole
  (Bounds.lean:114); slice by slice until A's list
  is covered. A fault whose cause is a syntax form is the lowering's
  (Faults, below).
- C8 (safe-c-lean convention, COVERAGE-2026-11-30b.md:7-11): one switch
  per rule, a main theorem, an accepted program, a hole, no `sorry`.
- C9 (R-class, cir-prover.md:94-116): a correction that must be
  repeated at every kill site is one fix at the enforcement point.
- C10 (user, 2026-12-18: "the four elements avoid a suboptimal
  design/implementation", then "yes" to the prover avoiding avoidable
  work, and "no. We can revisit an old verdict" to requiring the same
  verdicts): the prover does no work that a cheaper step would replace,
  such as copying facts it then discards. A cheaper step may change a
  verdict; each changed verdict is revisited, and a lost proof in a
  correct program gets a fix before cut-over (user, 2026-12-17, "yes").
  This bounds no check time; it applies where a measured cost has such a
  step.

## Where to lower from (measured 2026-12-16, build.noindex at 667c832)

| Source | C | C++ | Objective-C | Losses |
|---|---|---|---|---|
| Clang AST | yes | yes, all implicit (conversions, destructors, temporaries) | yes | every implicit behaviour is the lowering's to find |
| Clang CFG (Sema) | yes | implicit and temporary destructors on; exception edges off at the prover's site (AnalysisBasedWarnings.cpp:4211, copied at :4345-4348); cleanup on unwind not measured, to probe before step 4 | yes | leaves out some evaluated expressions (the five VLA faults) |
| CIR | yes | yes: `cir.cleanup.scope`, `cir.try`, `cir.eh_token`, `cir.vtable.*` on a probe with a temporary, try/catch, a lambda, a virtual call, `new[]` | no: "ClangIR code gen Not Yet Implemented: declaration of kind: ObjCInterface" | built only after Sema succeeds; erases bounds; one evaluation order; locations at macro expansion points (cir-prover.md) |

C2 and C4 rule out CIR as the source. The lowering reads the Clang
CFG, and the AST under its elements where the CFG leaves expressions
out. Three Sema rules stay errors ahead of the lowering: the VLA rule of
cir-prover.md:252-258 (a write or a jump in an expression that a
variably modified type makes CodeGen evaluate, "outside the sizes of
the arrays a declaration's or a `sizeof`'s type is directly made of,
which the CFG holds"), the ban on pointer and integer punning
(static-bounds.md:500-502), and the rule that two function types that
differ only in their contracts are incompatible (static-bounds.md:230-232).

## Design

Two layers: the core language, and a logic over it.

### 1. The core language

- Memory: one flat address space of bytes. An integer of width w
  occupies w bytes, little-endian; a load at a type reads the bytes
  there, so a narrower store changes part of a wider field
  (static-bounds.md:503-505). A pointer stored at an address also
  records its bounds `[lo, hi)` for that address, and a store to any of
  its bytes erases them. The stack is a region of the space: a call
  pushes a frame, recursion allowed; globals are mapped at start.
- A function: parameters, frame slots, registers, blocks. Every local
  and every temporary whose storage C names is a frame slot; a register
  holds an instruction's result only. Each slot and register names the
  declaration or expression it lowers (C5).
- Instructions:
  - Operands are registers or integer constants.
  - `r := global g`: the address of global g (the allocator's `room`
    and arena are globals).
  - `r := op(a, b)`: integer and pointer arithmetic, wrapping at the
    width; `r := narrow(p, n)` gives `[p, p + n)` and is an obligation
    that those lie inside p's bounds.
  - `r := load τ a`, `store τ a v`.
  - `r := slot s`: the address of frame slot s. A declaration reached
    again stores its initializer (static-bounds.md:530-532), or with no
    initializer a `havoc` value (C11 6.2.4p6: the value becomes
    indeterminate each time the declaration is reached).
  - `r := havoc τ`: a value the analysis may not know (a volatile read;
    a read unsequenced with a store to the same place, C6; a
    declaration with no initializer).
  - `r := call f(args)`: a call to a function with a body in the core
    runs that body. A call to a function with no body may write any
    memory a pointer may reach and returns any value; the run then
    satisfies the function's `_Post` (trusted link 6), where Bounds.lean's
    `Fn.lib` runs an `impl` (static-bounds.md:498-499). The lowering
    emits the contract as statements around the call: `check` of the
    callee's `_Pre` before it, `assume ⟨_Post after a call⟩` after it.
  - An indirect call lowers to a `call` of a function with no body that
    the lowering declares with the pointer type's contract
    (static-bounds.md:227-230), with the pointer among its arguments.
  - The lowering's default for anything it does not classify
    (static-bounds.md:565-568) is a `call` of one function `unknown`
    with no body and no contract, with each lvalue operand of the
    construct passed by its address.
  - `assume φ ⟨source⟩`: φ holds here; source is one of type range,
    count annotation, `_Pre` at entry, `_Post` after a call, struct
    invariant, loop invariant, library fact, `__unsafe`.
  - `check φ ⟨kind, expression⟩`: an obligation.
  - A function's contract is on its declaration; a body is proven
    against it: `assume ⟨_Pre at entry⟩` at the entry block, and a
    `check` of `_Post` before each `ret`. An `assume ⟨_Post after a
    call⟩` holds because the callee's body checks the same `_Post`
    (for an indirect call, through the contract-identity rule above),
    or, with no body, by trusted link 6. An `assume ⟨_Pre at entry⟩`
    holds because every call in the core checks the callee's `_Pre`;
    a caller outside the core is trusted link 6.
  - Layer 2's rules at `call` and `ret` read the declaration's contract,
    and the contract switches turn those rules off. The emitted
    `check` statements carry the obligation's kind and expression for
    the prover and its error text; that they match the declaration is
    the lowering's, tested by its lit tests (trusted link 1).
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
| volatile, atomic | `havoc` on read; an atomic read-modify-write as an unclassified operation until classified |
| C++ constructor, destructor, temporary | calls on the object's slot (the CFG's implicit and temporary destructors) |
| C++ `throw`, `try`, `catch` | the throw stores a flag in a global and returns; each call site in a try or with destructors pending loads the flag and branches to its landing block |
| C++ virtual call, function pointer | a `call` of a function with no body and the pointer type's contract, the loaded pointer among its arguments |
| C++ `new`, `delete` | calls to `operator new`/`delete`, code in the core over the arena |
| C++ references, lambdas, templates | pointers; a closure record and a call; instantiated code only |
| Objective-C message send, block call | the same, with the method's or block's signature |
| ARC retain, release, autorelease pool | calls (no bounds effect on integer bytes; ownership is another model) |
| `@try`, `@catch` | the flag form, as C++ |
| non-fragile ivar | a load of the ivar's offset global, then pointer arithmetic |

### 2. A logic over the core

In slice 1 the keep rule is the call rule's: the memory after a call
agrees with the memory before it on the caller's slots that do not
escape (`Agree`), and a store's rule is its exact effect. A predicate
on the state at each block, a rule for each instruction,
each edge checked against its target's predicate, one keep rule over
may-write sets (a predicate whose footprint the instruction's may-write
set does not meet holds after it), one switch per rule that keeps a
program from being accepted,
and soundness against the semantics: an accepted program reaches no
`check` that fails. The escape set is computed over the core's
instructions: an address derived from a slot is the result of `slot s`
or of an `op` or `narrow` on a derived address; the slot escapes when
a derived address is stored as a value, passed to a call or returned.
The escape set bounds the may-write set of a call and of a store
through a pointer. Every call is reasoned by its callee's contract, as
Bounds.lean's call rule: its may-write set is the memory a pointer may
reach, and a body is proven against its contract.

## Build order (C1)

1. Lean: the core, its semantics, the escape set, layer 2 for slice 1,
   the switches and holes, an accepted program.
2. C++ in Sema: the core's data types and the lowering of C from the
   CFG, indirect calls with contracts included (function pointers in
   safe-c-static-bounds-objects.c:105, :162; contracts on
   function-pointer types in safe-c-contract-type-identity.c:9-11); a
   `-cc1` flag that prints the core; a lit test for each C lowering row
   and each lowering fault.
3. The prover over the core: the fact domain and kill rules rewritten
   to read core instructions, one drop test of a fact's footprint
   against an instruction's may-write set (D4), its escape set computed
   over the C++ core (most of SemaSafeCBounds.cpp:1476-7655, cir-prover.md:160). It runs
   beside the old prover; their verdicts are compared on
   clang/test/Sema/safe-c-* and the six ports until they agree, then the
   old prover is removed.
4. C++, then Objective-C: their lowering rows, the flag form,
   constructors and destructors, with lit tests.

Approved 2026-12-16 ("full rewrite agreed"): steps 2 and 3. Step 4
rests on C2's "if possible".

Step 2's plan (attorney round 7: MINIMAL; its findings folded in):
- Files, the cohort's pair (SemaSafeCBounds.h/.cpp, SemaSafeCXX.h/.cpp):
  clang/lib/Sema/SemaSafeCCore.h holds the core's types (a function, its
  slots, its blocks, an instruction, a terminator) and the lowering's
  entry, since step 3's prover, a third translation unit
  (SemaSafeCCoreBounds.cpp), reads them; SemaSafeCCore.cpp holds the
  lowering and the printer. A file apart from SemaSafeCBounds.cpp keeps
  the old prover's state out of the lowering's reach, so step 3 compares
  two encodings that share none of it.
- Call site: AnalysisBasedWarnings.cpp, beside `checkSafeCStaticBounds`;
  both branches there build a context, so the lowering takes the one
  that branch passes. In step 2 it runs only when the flag is on: the
  printed core is its only reader.
- Flag: `-mllvm -safe-c-print-core`, a hidden `cl::opt` printing to
  stderr, as the Sema cohort's test options (`safe-c-bounds-census`,
  SemaSafeCBounds.cpp:62-70), not an Options.td flag. The `-fsafe-c`
  driver accepts it only as `=true` (Clang.cpp:8390-8407).
- Total first: every CFG element lowers; an unclassified one is the
  `unknown` call. The CFG leaves out expressions under a variably
  modified type (the five VLA faults), so the lowering walks the AST of
  a declaration's or a `sizeof`'s type for the size expressions CodeGen
  evaluates.
- Lit tests, clang/test/Sema/safe-c-core-*.c: each C row of the lowering
  table, each lowering fault, the `unknown` default with its lvalue
  operands, `check` and `assume` emission with their kinds and sources,
  direct calls with contracts, and indirect calls with the pointer
  type's contract (Build order step 2).
- A `check` carries its kind and its `Expr`. The old prover keys a
  bounds verdict on the `Expr` alone (SemaSafeCBounds.cpp:7866-7871),
  the AND of every obligation on it, and keeps contract verdicts by
  obligation index outside `SafeCBoundsVerdicts` (:1603, :6492,
  :7857-7864). Step 3 compares a bounds kind by its `Expr` and a
  contract by (kind, `Expr`), with a call's or a `ret`'s `Expr`.

- A `check`'s condition is `cmp(op, a, b)` or `bounds(p, n)` ("[p, p+n)
  lies inside p's bounds", `narrow`'s obligation as a predicate); a
  contract condition lowers to ops into a register r, then
  `check ne(r, 0)`. Lean slice 1's `Cond` is `lt` only, and its bounds
  obligation is `narrow`'s UB; the `bounds` form joins `Cond` in a later
  slice. Rejected: a `check` with no condition followed by the `narrow`
  it stands for, which pairs two instructions by their order.

Step 2 as built (decisions taken while building; each can be reversed):
- `&&`/`||` that the CFG leaves out (inside -fbounds-safety's own check
  conditions) lower to an eager and/or of the operands' truth values
  when neither operand has side effects, otherwise to `unknown`. The
  right operand's checks and assumes are then emitted unguarded. For
  checks that is stricter than C; an unguarded assume would be wrong if
  it could be false, and review round 45 built none inside those
  conditions (reasoned, not produced). Measured: 310 such right
  operands in the safe-c-* tests, 0 checks in them.
- An initializer or a struct copy is one store per scalar leaf, zero for
  leaves an init list leaves out (`char buf[4096] = ""` is 4096 stores;
  the core has no range store). A union copy, an uninitialized union or
  VLA, and a bit-field in an aggregate are `unknown`; a bit-field read
  is a `havoc`. An init list of a struct with an `_Invariant` of its
  own, whose values read no memory and whose leaf walk succeeds, is
  lowered into a staging slot (the list's own frame slot), checked there
  (`inv-init`), and copied leaf by leaf to the object (2026-12-19): the
  check reads cells the prover keeps, where the object's own cells hold
  nothing once its address escapes (`T o = {...}; use(&o);`; census
  tmp.dbrnqklCkB -> tmp.7UuBGsn5yT, ownership on, with the zero rule
  below: 44 lost inv-init keys gone, no lost or gained key new, 20 of
  them in accepted programs: heatshrink_encoder.c:214,
  heatshrink_decoder.c:147, json.c:43, :44, json.h:131, tsort.c:84,
  :152, text.c:34, :52, file_args.c:10, pool.c:39, vec_map.c:22, :35,
  :40, vec_owned.c:31, :53, edit.c:349). Surface compare picked this
  over returning each stored operand to the check (seven lowering sites
  would each have to keep "the recorded operand is the field's value",
  and a miss proves a false check; here a write that may reach the slot
  escapes it and the check goes unproven). The staged order (every
  value, then every store) and C's in-place order (each store as its
  value is ready) give the same object only when no value in the list
  reads or writes memory that may be the object, which on re-entry of
  the declaration by `goto` any pointer may reach. So a list is staged
  only when each value is a literal, an enum constant, a `sizeof` of a
  type that is not variably modified, the value of a non-volatile
  variable of scalar type (never the struct), a local array's decay to
  its address, a cast to a type that is not variably modified,
  arithmetic, a comparison or a `?:` over those, or a bounds-safety
  wrapper of them; anything else (a call, an assignment, `*p`, `p->f`,
  `a[i]`, a VLA `sizeof` or cast, a compound literal) is stored in
  place. Review found two false proofs that a weaker guard (clang's
  `HasSideEffects`) let through, each shown at run time: a call writing
  the object, `again:; out o = {.cap = 3, .n = g ? lower(g) : 0}; if
  (!g) { g = &o; goto again; }` with `lower` setting `g->cap = g->n` and
  returning 3 (the built program ends with `cap` 0, `n` 3), and a read
  through an alias, `out o = {.cap = 1, .n = g->cap - 10};` after `if
  (g->cap != 10) return;` with `g == &o` on re-entry (the built program
  ends with `n` = 2^64 - 9). The old prover proves the second too; its
  key stays lost, as one where the old proof is wrong. The `inv-init`
  check asks, as the old prover's `proveInvInit` does, that no member a
  list leaves out be one zero breaks (Sema's `safeCInvariantZeroFails`;
  else the check is a `havoc`), and then the record's own `_Invariant`;
  a list whose type has none, a struct around invariant members or an
  array of them, is checked as the constant 1, since a nested list has
  its own key and a member given a value of its type holds its invariant
  (`struct pair p = {.first = *q}`). A recursion into the fields, built
  first, checked each nested value again from the outer cells and lost
  the value-member and array keys; the zero rule also removed a false
  gain on a struct with its own `_Invariant` and a member left zero that
  zero breaks (`struct both b = {.n = 0}`, which the old prover
  rejects). Left lost: an escaped struct with its own `_Invariant` and a
  union or a bit-field, or whose list reads memory (`{.cap = room(), .n
  = 0}`, `.n = (*k)++`, `.cap = port` with `port` volatile, `.n =
  g->cap`), in correct programs too; Safe C keeps a local's address out
  of memory only with ownership on (`warn_safe_c_stack_escape`), so the
  core cannot assume that an unknown call or a pointer misses the
  object. The CBPV core's effect rows would give the list's read and
  write rows in place of the syntactic test. Cost: one load and one
  store more per leaf; the census's 10883 jobs took 674.1 s before and
  672.6 s after, heatshrink_encoder.c 4.21 -> 4.65 s the largest rise,
  unrepeated (its baseline was 4.39 s in an earlier run).
- An `op` comparing two exact values is that comparison's value, 1 or 0
  (Lean's `Op.lt`, `le`, `eq`, `ne` on two integers, BoundsCore.lean;
  the core's `gt` and `ge` ops have no Lean constructor and are `lt` and
  `le` with the operands swapped), pointer constants included. A null constant passed for a
  `__counted_by_or_null` parameter lowers to `le ptr 0, 0` (the bounds
  check's conjuncts over two constants), which had no value, so
  `sum(0, 4)` and `getcwd(NULL, 0)` were lost (census tmp.7UuBGsn5yT ->
  tmp.WM0gvjaIzc: 42 lost bounds-check keys gone in each ownership mode,
  none new; safe-c-nullable-counted.c:18, :19, corpus h063, h064 in
  accepted programs).
- A constant step after a variable one stays in the pointer's offset
  terms (design 13's E7 kept variable steps only), so `&a[i].value`, an
  element's field, keeps `i * size + 8` and its narrow to the field's
  size is proven from `i < n` (census tmp.WM0gvjaIzc -> tmp.nktNfxmMpl:
  21 lost keys gone in each ownership mode, 11 to-single and 10
  bounds-check, none new; map.h:92 and pool.c's `&s->value` and
  `memset(&slots[i].value, ...)` in accepted programs).
- No `load`, `store` or `havoc` has a struct, union or array type: the
  one site that builds them (`emit`) turns such an instruction into an
  `unknown` call with its operands, which fired 0 times on the safe-c-*
  tests (review round 45 found an aggregate `store` from a call result
  that a one-cell-per-address reader would take as writing one field).
  A struct rvalue is the address of its bytes; a struct call result or
  parameter is a `havoc` per leaf; a by-value struct argument or return
  is copied per leaf into a fresh slot, whose address is passed, so
  the source does not escape (only for a struct whose leaves are all
  scalars: one with a bit-field or a union leaf is copied by an
  `unknown` call that takes the source's address, so it escapes there:
  sound, but a proof on it is lost); a union parameter is `unknown`.
  A struct `ret` returns the address of its copy slot; step 3 reads it
  as the value.
- A `check` whose condition the core cannot express (from an indexable
  to a terminated pointer, `_Terminated` contracts, an invariant on an
  array init) is `check ne(r, 0)` with r a `havoc`: step 3 cannot prove
  it until the core expresses it.
- Facts the old prover uses are `assume`s (C1): a type range after each
  integer load, havoc, parameter and call result; a library fact after a
  call (`safeCLibraryPost`, now exported from SemaSafeCBounds.h with the
  other helpers the lowering shares, so one definition serves both); a
  struct invariant before an integer field read through a local path
  and before a write to a field the invariant names, also for a local
  whose address is taken, since every write of such a field is checked.
- `_Take` of a pointer without bounds lowers as CodeGen emits it
  (load, store null, store 0 to each count) with the invariant check on
  the counts the old prover makes; lowered as an opaque call it had
  dropped that check.
- Found while building: a whole copy of a struct holding an
  `_Invariant` out of volatile memory wrote its fields with no check,
  and both provers then assumed the invariant on the copy. Sema now
  rejects it (`invariant-volatile`, SemaSafeC.cpp, beside
  `invariant-union`); a field read through a volatile pointer stays.
  A cast that drops volatile first (`*(struct ring *)v`, a memcpy from
  it) is not caught; with ownership on the pointer cast is rejected
  ("a pointer cast has no ownership rule"), so the rule's completeness
  rests on the ownership rules, as the frame premise does.
- Found after the push by probing the printed core, fixed: a sub-object
  pointer (`s.a`, a row of `int m[2][4]`, `&s.n`) kept its whole slot's
  bounds, since nothing emitted `narrow`; it now narrows where
  -fbounds-safety's CodeGen gives the sub-object's bounds. A read
  unsequenced with a store to the same place (`a[i] + (i = 9)`) was a
  `load` keeping its facts, against C6; it is now a `havoc`.
- Open (review round 47): the `havoc` covers the old prover's set (a
  local, a path, `*p`), not a global read against a global store
  (`gi + (gi = 9)`), an array element (`a[0] + (a[0] = 1)`) or an alias
  (`int *p = &i; i + (*p = 9)`); those reads stay a `load` before the
  store. The old prover keeps no fact there; a step 3 that keeps cell
  facts would. Decision: a scalar read unsequenced with a store that
  may write the same place (the same local, or a store through memory
  and a read of a global, an element, a dereference or an address-taken
  local) is a `havoc`; to build before step 3 reads the core. Built:
  a local whose address is never taken (its fields and elements
  included) is its own place; every other lvalue is memory, keyed by
  its last field when that field is not in a union, so `s->b` read
  against `s->n++` keeps its load (zlib's `put_byte`) while `p->x`
  against `q->x` does not. That rests on a premise: two objects never
  partly overlap (no pointer punning: Sema's ban, and with ownership on
  the pointer cast rule). Two field keys also overlap when one field's
  type holds the other's struct (a store to `s->y` writes `q->z` when
  `q == &s->y`). A union on the member chain keys the place by the
  outermost such union: the field that holds it (`w->u.b.y` and
  `w->u.a.x` are both `memory.u`), or plain memory when it is reached
  through `->`, `*` or a pointer subscript (review round 48).
- Two unsequenced stores that may write one place (`i++ + (i = 1)`,
  `i = i++`) each store a `havoc`, not their value: the same final state
  as one `havoc` after the full expression, without reusing an address
  lowered in one arm of a `?:`. The walk also enters commas and calls,
  so `i = (i++, 5)` stores a `havoc` too (sound, coarser than C).
  Cost on the ports: an element store in `s->buf[s->n++] = v` has the
  plain memory key, so it may overlap `s->n`, and the counter loses its
  value (+317 havocs, 32 functions: zlib's put_byte and trees.c, inflate,
  heatshrink, puff). Kept, because it is sound; step 3's comparison
  counts the proofs it costs. If it costs any, the candidate rule is a
  field whose address the translation unit never takes cannot be
  written through an element pointer. It cost six keys in accepted
  programs (heatshrink_encoder.c:167, :394, :593, :607,
  heatshrink_decoder.c:114, :373, 2026-12-19). Built instead, since a
  translation unit cannot see another's `&`: outside `__unsafe`, an
  lvalue with no field key is keyed by its type (`memory:<type>`), and
  such a key overlaps a field key of a field an `_Invariant` names only
  when the type may hold the field's struct (`safeCMayHold`), on
  design 14's premise (the field's address, a byte view of its
  struct, and its struct as a member of a union of two or more
  members are refused, SemaSafeC.cpp `invariant-union`). It overlaps every other key, and inside
  `__unsafe` the key is plain memory.
- Ports, measured 2026-12-16 at 85efee7 (83 translation units: every
  source test-ports.sh, census.sh and each port's run.sh compile, in
  static mode): 0 crashes; the same core with ownership off and on; 0
  aggregate moves; 4,600 functions; 1,361 unknowns, 1,215 of them the
  conversions to and from terminated pointers. -fsyntax-only with
  the print flag on, summed per port, goes from 0.04-5.9 s to 0.09-6.5 s;
  the lowering's cost is not separated from printing 4 MB of text.
- Built after the ports run: a counted pointer, a counted field and a
  counted flexible array member get `assume bounds(p, count*size)` and
  `narrow(p, count*size)` at the promotion, as CodeGen builds them
  (CGExprAgg.cpp:516-568); before, the checked pointer kept its whole
  object's bounds. Not covered: `__counted_by_or_null`, and a promotion
  whose lower bound is not the pointer (assume, no narrow). A flexible
  array member reached through a `__bidi_indexable` struct pointer gets
  no narrow, as CodeGen takes its span from that pointer's bounds there.
  Read 2026-12-16: CodeGen's lower bound is the pointer when the
  promotion has none (CGExprAgg.cpp:539-549) and its upper is the
  promotion's upper expression (:553); `a->p[i] + b->p[0]` narrows each
  by its own struct's count. An
  unsequenced read of a struct is a `havoc` per leaf. The old prover
  accepts two unsequenced stores to one place too (C makes it UB;
  -Wunsequenced warns); it stays as is until the new prover replaces it.
- A record initializer under a `BoundsCheckExpr` (a struct with a
  counted field) or a `MaterializeSequenceExpr` (a counted-or-null
  field) was copied leaf by leaf from address 0 and got no `inv-init`
  check; the comparison found it (77 one-sided keys on the ports).
  `lowerInto` now peels both. Residual, unfenced: `lower` of a record
  initializer list still returns the constant 0, which no path reads
  as an address now; a new caller that does would copy from 0 again.
- `narrow` matched CodeGen's upper bound on 25 probed forms (review
  round 47); it is smaller than CodeGen's for `&a` of a VLA (the element)
  and a flexible array member (0 bytes): stricter, so proofs are lost
  there, not gained.
- Premises the step 3 prover inherits from Sema, not from the lowering:
  the struct-invariant assume on a local whose address is taken holds
  because Sema rejects the calls that could break it (memset to a
  nonzero byte or to zero where zero breaks the invariant, read and
  memcpy into it); the type-range assume holds because Sema bans the
  punning writes that could put a value out of range.
- Floating values and their conversions are a `havoc` of the result
  type; an int-pointer cast is `unknown`.
- ToSingle, Deref and Member check the pointee's constant size, 1 byte
  otherwise, and indexable arithmetic checks the integer's sign, as the
  old prover does (SemaSafeCBounds.cpp:6380-6395).

Found while planning step 3 (attorney round 7 confirmed it, narrower):
with `-safe-c-ownership=true` the old prover does not escape a pointer
argument of a call whose writes it does not know (`LibcWrites::Unknown`,
SemaSafeCBounds.cpp:2581-2586); the Lean call rule escapes every derived
argument of every call (`Esc.Closed`). The old escape set feeds only
terminator facts and the restrict-overlap error (:5499-5509, :5580);
integer path facts use `privatePath` (:1831-1834), which reads no
ownership option. safe-c-static-bounds-objects.c pins the difference:
its three mode-specific lines (:28, :38, :152) are `noown` terminator
errors. The two escape sets differ with ownership off too: the old one
grows along a path, escapes arguments only at unknown-write calls, and
escapes a stored pointer only into non-local or reachable memory
(:6168-6169); in each the old prover keeps what the model drops.
Step 3's removal condition, from the PoC goal (remove runtime checks)
and static-bounds.md:823-826: the two provers run in both ownership
modes on clang/test/Sema/safe-c-* and the six ports; each difference is
listed with its cause; a site the new prover proves and the old does
not is checked against the Lean rule it uses; a site the old proves and
the new does not is counted per port and mode. The old prover is
removed when the ownership-on count is zero, so the shipped mode loses
no proof; a borrow-argument rule in a Lean slice comes first.

Step 3's plan (before any prover code; attorney round 8: OVER-BUILT,
its counter-design taken; round 2: MINIMAL once one clause was cut):
- Shadow mode. CodeGen keeps a check unless its `Expr` has a proven
  verdict; a missing verdict outside a system header is a build error
  (CGExpr.cpp:1794-1821). A wrong proven verdict would remove a check,
  so the new prover's verdicts go into no `ASTContext` table and it
  reports no diagnostic; CodeGen and the errors stay on the old prover
  until it is removed.
- Data flow: `checkSafeCStaticBounds` returns the old verdicts on every
  run: per `Expr` for the bounds kinds (the AND it already keeps,
  SemaSafeCBounds.cpp:6499-6501), per obligation (kind, `Expr`,
  proven) for contracts (:6492-6494). `lowerSafeCCore` returns
  the core function and runs when the print or the comparison flag is
  on; printing moves to the call site. `proveSafeCCore`, in
  SemaSafeCCore.cpp (no requirement asks for a file of its own), takes
  the core function and returns one verdict per `check`; its first body
  proves nothing. AnalysisBasedWarnings.cpp, after the branch that
  picks the analysis context, joins the two under
  `-mllvm -safe-c-core-compare`, a hidden `cl::opt` like
  `-safe-c-print-core`; both options are defined there, where they are
  read.
- Open, for the removal: a global's `_Invariant` initializer is proven
  by the old Analyzer outside any function body
  (`checkSafeCInvariantGlobal`, SemaSafeCBounds.cpp:9152-9167), so the
  comparison never sees it; something must prove it after the old
  prover is removed.
- Key: a bounds kind by its `Expr`, the unit CodeGen removes a check
  at; a contract by (kind, `Expr`), since `return f(x);` puts a `Pre`
  and a `Post` on one `Expr` (:1483, :6839). Each side's verdict is the
  AND of its checks on the key, so one `Expr` lowered twice (a leaf
  copy, an eager `&&`) is proven only when every copy is.
- Output: one line per key whose sides differ: lost (old proven, new
  not), gained (new proven, old not), one-sided (a key on one side
  only; after removal an old-only key is CodeGen's "unproven bounds
  check reached code generation" error, and a new-only key the new
  prover does not prove, printed `one-sided-new-unproven`, is a new
  error). The lowering's parity run
  (2026-12-16, lit, by the agent that built the lowering, no artifact
  kept) found 24 such keys, core checks with no old verdict,
  all in expressions of a VLA type. A gained key is read against the
  Lean rule it uses (the table below): it is how a too-wide `narrow` or
  a missing `havoc` shows.
- Each difference is listed in this note with its cause, by hand: the
  lowering's deliberate tightenings (the C6 `havoc`s, the counter
  `havoc`s, the `&vla` and flexible member narrow), an `unknown`, a
  check the core cannot express (`checkUnexpressed`). No computed loss
  floor: every `havoc` is followed by its type-range `assume`, so a
  check that reads one can still be proven.
- The removal condition above reads the Build order's "until they agree"
  as: every difference listed with its cause, zero lost keys with
  ownership on, each gained key checked against its Lean rule. A lost
  key left with ownership on blocks the removal; removing the old
  prover anyway is the user's decision. Approved by the user 2026-12-16
  ("your reading is approved"). Exception, decided by the user
  2026-12-17 ("exclude them then"): a lost key in a program another
  Safe C check rejects does not count. The first such keys were 74,
  all from the nullability check, such as `&p->x` with `p`
  `_Nullable`. Such a program never reaches code generation; if a later
  change lets it build, the core's unproven check stops it there
  ("unproven bounds check reached code generation"), so the exception
  can reject a program but never lets an access through unchecked.
  Second exception, decided by the user 2026-12-17 ("option 1 (a lost
  key where the old prover's proof is wrong does not count) agreed"):
  a lost key where the old prover's proof is wrong does not count; each
  such key is listed with its cause. The
  first is `count_or_null_unranged` (safe-c-core-nullable.c, review
  round 71): `if (n < 100) return table[n];` with a null p and a
  negative n reads outside `table`.
  Third change, decided by the user 2026-12-22: test runs replace the
  comparison of each gained key with its Lean rule, and
  `ports/bounds-fuzz.py` exists before the old prover goes. The
  comparison covers known keys alone; the fuzz test also covers later
  changes.
- Order: the harness with the prover that proves nothing (every
  old-proven key prints lost: the count to close); then the fact
  domain, after the design attorney and a surface comparison with the
  old prover's sources, kills, loops and guarded facts
  (static-bounds.md:37-100, :324-370) as its requirements.

Step 3's fact domain, requirements (draft, 2026-12-16; each is a
source of proofs the old prover has, so a key it proves is lost
without it; static-bounds.md is the old prover's record):
- F1 integer facts: difference bounds `x - y <= c`, `x <= c`, `x >= c`
  between integer values and constants, joined at merges and widened
  at loop heads to the thresholds the function's comparisons state
  (static-bounds.md:39-41, :64-78); a bound proved from a stored fact,
  the two values' own bounds, or through one other value (:79-81).
- F2 sources: constants, type ranges, `x % n`, `x & m`, casts to
  unsigned char (:43-48), branch conditions on the edge taken with the
  `&&`/`||` rules (:49-55), and in the core every `assume` with its
  source (C1).
- F3 wrapping: a sum or difference is exact only where the facts show
  it does not wrap; `j++`/`j--` keep the old value (:84-90).
- F4 pointers: a pointer value's offset from its lower bound and its
  size, as terms over F1's values (:82-83, `PtrVal`
  SemaSafeCBounds.cpp:1172-1188); in the core, from `slot`, `global`,
  `narrow`, `add` and the count `assume`.
- F5 memory: a fact on a cell survives a store or call that cannot
  write it (static-bounds.md:489-560); in the core, a non-escaped slot's
  cells by the escape set, other cells by the place keys and may-write
  set of each `store` and `call` (Build order step 3, D4).
- F6 guarded facts: one bound set per flag local (:324-370).
- F7 terminators: a terminated pointer's terminator position
  (TermStep, TermAssign, TermFromIndexable checks).
- F8 contracts: `_Pre` at entry, `_Post` after a call, struct and loop
  invariants as `assume`s, and their `check`s (:139-320, :386-419).
- F9 cost: every port's -fsyntax-only stays within the old prover's
  time order (guarded facts' caps, :355-363).
Lost keys by kind with ownership on (2026-12-16 at deea9ea, the
prover proving nothing; ports 18,328, lit 871): to-single 8,142, member
3,379, bounds-check 2,088, subscript 2,009, to-indexable 976,
term-from-indexable 649, inv-write 325, deref 254, ctype 166, pre 91,
term-step 87, inv-init 81, indexable-arith 54, post 26, loop-inv 1. The
first four are 85% of the ports' keys; three of them (13,530, 74%)
are `check bounds(p, n)`, and bounds-check is `check ne(r, 0)`. The
order is a hypothesis read from kind names: the smallest increment
first (`slot`, `global`, `narrow`, constant `add`, type range), and
the harness reports what each increment closes. Lean slice 2 gives
those checks their rule (`bounds`, the other comparisons, `mul`).

Increment 1 of the core prover (attorney round 9: OVER-BUILT; its
counter-design taken):
- One value per register, from its defining instruction (each register
  is defined once): an integer interval, a pointer (its offset from its
  lower bound as an interval, the size of its bounds), or unknown. No
  memory, no state per block, no escape set.
- Sources: a constant; `slot` of a fixed size and `global` (offset 0,
  the object's size); `add` of a pointer and an interval; `add`, `sub`,
  `mul` of intervals when the result fits the type, else the type's range;
  `narrow(p, n)` with n constant gives (0, n) only when p's value shows
  0 <= n and offset + n within the size (Lean's `narrow` premise), else
  unknown; an `assume` comparing a register with a constant narrows that
  register from that instruction on, within the block that defines it.
  A `load`, `havoc` or `call` result is unknown, or what its type-range
  assumes give.
- Verdicts: `check bounds(p, n)` when 0 <= n, the offset is at least 0
  and offset + n is at most the size (Lean's three conjuncts); a `check`
  of a comparison the intervals decide. Every other check is unproven.
- It closes no key whose pointer or index passes through a `load`; the
  harness counts how many it does close.

Increment 1, built (5d45108). Census, both ownership modes the same
except lit: lost keys lit 715 / 725, ports 11,978, holes 402, corpus
42,112; 0 crashes. Before the prover's own rules were the question,
the census found a lowering defect: a pointer promotion whose pointer
is an lvalue (`__ended_by`, `__started_by`) was lowered to the
variable's address; fixed in the same commit (26 gained keys per
mode). 90 gained keys per mode remain, at 57 sites, all in the corpus
and the ports. Each checks a pointer whose root is a slot, a global or
a constant-size narrow, at an offset the prover bounds, so each rests
on the object-size, narrow and add rules of BoundsCore.lean. By why
the old prover refuses them:
- 26: an object whose type has a flexible array member (`&g`,
  `(struct F*)&a`, `g.f.d[1]`); the old prover does not know its
  bounds, the core gives it its type's size, which the storage is at
  least. The count check is a separate key (flex-count, unproven on
  both sides).
- 13: `&w` of a local struct passed as a single pointer.
- 6: a constant index into a local array of structs (`w[1]`, `h[0]`).
- 5: a count expression `*n` at a call whose argument is a local's
  address (`f(a, &n)`, sysctl's `*oldlenp`).
- 5: a value through a statement expression or a string literal
  (`({"%s";})`, `({ga+i;})[0]` with i a `_Bool`).
- 2: `&global_hooks`, a static struct (cJSON).
Read one by one: the flexible-member, array-of-structs, count and
statement-expression samples (o030_a, c015, a6_fx31, t031, b14_m11,
g0194, sysctl.h). The others are classed by the checked pointer's root
only; that a core check equals CodeGen's check on that Expr is not
checked site by site.

Increment 2 must settle (round 9's findings, against the printed core):
- A condition reaches `cond_br` as a truth register (`%8 = lt int %7,
  0`, `cond_br ne int %8, 0, ...`), and a guard and the guarded access
  load a local into different registers (`%7`, `%10`, `%15` from one
  slot). So edge facts reach an access only if a comparison's truth
  register leads back to its operands (or `cond_br` takes the
  comparison) and a load leads back to the cell's value. Lean has no
  rule for a comparison as a value (the table below).
- Bounds-check (2,088 keys), ctype and every contract check are `check
  ne(r, 0)` on such a truth register, not `check bounds`: the three
  `check bounds` kinds above sum to 13,530 of 18,328 (74%), not 85%.
- For the memory part: an address is derived through every `op`
  (Lean's `Derived`, BoundsCore.lean:232; the lowering subtracts from
  pointers), not only `add` and `narrow`; a narrowed pointer still
  points into its slot; a `store` through a register derived from a
  slot is never "elsewhere" (`Fence`); a cell's width and a store that
  partly overlaps it need a rule (the table's one-value cell); a
  pointer bounded by `assume bounds` has no slot or global.
- The parameter's type-range assume follows the store of the parameter
  into its slot, so the cell is written before the value is narrowed.

Prior art for increment 2 (web survey, 2026-12-16; the user allows it
for the core's design):
- Branch facts. CompCert's RTL branches on a condition with its
  operands (`Icond`), not on a stored truth value, and its value
  analysis abstracts a truth value separately (`abool`, compcert.org
  ValueDomain). ABCD (Bodik, Gupta, Sarkar, PLDI 2000) and GreenArrays
  (Nazaré et al., OOPSLA 2014) split a variable's live range at each
  branch (e-SSA) so the edge's comparison becomes a fact on a new name.
  For the core: `cond_br` on a comparison when the C condition is one
  (Lean's `condBr` already takes a `Cond`), the truth register kept for
  other uses.
- Loads of locals. CompCert's SimplLocals turns a local whose address
  is never taken into a temporary; LLVM's mem2reg does the same into
  SSA values with phi nodes; Clam analyzes LLVM bitcode with Crab's
  domains, and Frama-C's Eva and CompCert's ValueAnalysis keep an
  abstract memory of blocks (bases) and offsets instead. For the core:
  either the prover keeps a value per non-escaped cell (Eva, CompCert),
  or the lowering promotes non-escaped slots to registers with block
  parameters or phis, which Lean's core does not have yet.
- Relations. Pentagons (Logozzo, Fähndrich, SAC 2008) keep an interval
  per variable plus `x < y` between variables and proved 83% of
  mscorlib's array accesses in Clousot; GreenArrays keeps symbolic
  ranges per integer and a range of valid offsets per pointer (safe
  when 0 is in it). Both are candidates for F1 beside the old
  prover's difference bounds.
Sources: homes.cs.washington.edu/~bodik/ucb/research/pldi00.html;
homepages.dcc.ufmg.br/~leob/site/green-arrays/OOPSLA14.pdf;
compcert.org/doc/html/compcert.backend.ValueDomain.html;
arxiv.org/abs/1304.3596 (Blazy et al., CompCert's verified value
analysis); microsoft.com/en-us/research/?p=157493 (Pentagons);
github.com/seahorn/crab, github.com/seahorn/clam;
frama-c.com/download/frama-c-eva-manual.pdf. Read from search
summaries, except CompCert's `Icond` and SimplLocals and LLVM's
mem2reg, which are from memory; each is read in full before a design
cites it.

Increment 2, candidates (for the surface comparison):
- Both: `cond_br` takes the comparison when the C condition is one
  (Lean's `condBr` takes a `Cond`); the edge assumes the comparison on
  its operands. The truth register stays for a condition that is not a
  comparison and for a comparison used as a value.
- A, values in cells: the prover keeps, per non-escaped scalar cell,
  the register whose value the cell holds (the last `store`'s value, or
  a fresh name at a join where the arms differ); a `load` of the cell
  is that register. Facts stay on registers. No change to the core or
  to Lean's core; the escape set and `Fence` decide which cells are
  kept across a `store` or `call` (Lean's `D`, `E`).
- B, promotion: before the prover, a pass over the core replaces each
  non-escaped scalar slot by registers, with block parameters at joins
  (or phis), as SimplLocals and mem2reg do; the prover then sees no
  `load` or `store` of those slots. The core and Lean's core gain block
  parameters, and the pass needs its own proof (it is a refinement of
  the program, not an analysis).
- Both need F1 relations (difference bounds, or Pentagons' `x < y`) for
  `i < n` checks; that choice is separate.

Increment 2, verdict (surface comparison, 2026-12-16): A. B carries 15
obligations A does not (4 junk states in the core's type, 4 pass cases,
4 couplings, a refinement theorem and a believed C++-to-Lean pass
match); A adds no Lean rule: a cell fact is an assertion under the
existing `load`, `store`, `Fence` and `Agree` rules, as `keepX_ok`
shows across a call (BoundsCoreKeep.lean). This re-tests and keeps D3
below. Carried by A:
- accepted Lean programs for a kept cell across a store and at a join;
- one drop test of a cell's footprint against an instruction's
  may-write set (D4), with Lean's `Esc.Closed`, not the old prover's
  escape;
- a cell holds an operand or a join name, not a copy of facts, so a
  parameter's type-range assume after its store still reaches loads;
- a one-site check that each register's definition dominates its uses,
  which the facts on names assume (`lower` returns a cached operand
  wherever asked);
- precision: a stored derived address escapes its slot in Lean
  (BoundsCore.lean:234), so `int *p = a;` escapes `a`; if the harness
  shows such keys blocking the removal, the remedy is a Lean slice for
  an address held in a non-escaped cell.

Increment 2 (attorney round 10: OVER-BUILT by pointer terms; its
counter-design taken), on top of increment 1:
- Lowering: a C condition that is a comparison lowers to `cond_br` on
  that comparison of its two operands; any other condition keeps
  `cond_br ne(r, 0)`.
- State per block: for each non-escaped slot with a fixed size, the
  operand each scalar cell holds, keyed by (offset, type); a fact set
  over registers (below). Entry: the empty map.
- `store` to a cell of a non-escaped slot at a constant offset: the
  cell holds the stored operand and every cell it partly overlaps is
  dropped; at an unknown offset into the slot, the slot's cells are
  dropped. A `store` or `call` through a register not derived from the
  slot (Lean's `D`, over every `op` and `narrow`) keeps them. Cells of
  an escaped slot hold nothing.
- `load` of a held cell at its type is the held operand: the prover
  reads the load's register as that operand wherever it is used, so a
  fact on one is a fact on the other with no proof step between them.
  A `store` through a pointer whose offset is from a `narrow`ed bound,
  not from the slot's start, counts as an unknown offset.
- Join: a cell whose arms hold the same operand keeps it; otherwise the
  cell holds the block's name for that cell (one name per block and
  cell, the same on every pass), with the hull of the arms' facts.
  Facts that a back edge holds on the name's previous value are
  dropped before the hull. The hull keeps a bound `x - y <= c` that
  some arm states; an arm that states none between x and y gives the
  bound through zero (`x <= a` and `-y <= b`, so `x - y <= a + b`; Lean
  `diff_le_through_zero`) where the join is not a loop head and the
  arm holds a constant in an integer cell that x or y names. So
  `cap = p->cap ? p->cap * 2 : 8` keeps `p->cap <= cap` (pool.h's
  grow). A hull bound that the hull's own bounds through zero give is
  not kept. Reading through zero at every join cost fz-13-32.c 1.55 s
  -> 4.48 s, with a third more joins: the bounds kept at loop heads
  slowed the fixpoint.
- Facts: difference bounds `x - y <= c`, `x <= c`, `x >= c` over
  registers and names, as the old prover (static-bounds.md:39-41,
  :79-81); chosen over Pentagons' `x < y` because the old prover proves
  `i + k < n` shapes that need a constant c other than -1, and the
  removal condition loses no proof with ownership on. An edge of a
  `cond_br` on a comparison adds it; an `assume` of a comparison adds
  it, before the register's interval narrows (the narrowed interval
  alone already implies the fact, and `le` then adds none, so a struct
  invariant's `size <= 256` on the `int` copy of a `uint16_t` field
  never reached the field's own term: heatshrink_encoder.c:449, :451,
  :619, :642 and heatshrink_decoder.c:314, lost in accepted programs),
  except a type-range assume, which narrows first and so adds no fact
  (with every type range in the facts, stb_image.c took over 9 minutes
  against 7 s);
  `add` and `sub` with a constant add the equality when the facts
  show no wrap (:84-90).
- Loops: widening at a loop head to the bounds the function's
  comparisons state, then dropped (:64-78); a fact keeps the old
  bound where the new one is as tight or tighter, so the widened state
  is implied by both and each fact can only rise or go. Before the
  sweeps, each loop reaches its own fixpoint before the blocks after
  it run: a visit starts the head from its entry arms alone, runs the
  loop's blocks in reverse postorder with each inner loop visited the
  same way, joins all arms, widens once this visit changed the head
  twice, and ends when the head's state and the name values stay the
  same. A back arm left from an earlier visit is never joined with a
  new entry: in a sweep an inner head joined the back arm computed
  under the outer index's previous value, and the hull dropped the
  index's bound (wc.c `argv[i]`). Visits stop after as many block runs
  as 64 sweeps (a loop's facts settle by the rule for repeated changes,
  2026-12-22, before that); the sweeps then run as before, and the states are
  final only after a sweep that changes nothing. Each outer pass
  visits its inner loops again, so the visits' cost grows with nesting
  depth (fz-14-3.c `main` reaches the cap and is left to the sweeps).
  A function where a walk back from a loop's back arm reaches a block
  before the head (irreducible control flow) gets the sweeps alone.
- Pointers: increment 1's value and verdict stay: an offset interval
  taken at the register's definition from the facts in force there,
  and a constant size (the old prover also needs the offset provable
  at the assignment, static-bounds.md:82-83).
- The dominance check: each register's definition dominates its uses,
  checked once per function before the prover; a function that fails
  gets no proven verdict. It guards increment 1's one value per
  register too.
- Lean: a cell kept across a store and at a join (the verdict's
  carried item), as rules derived in BoundsCoreCells.lean.
- Not in it: guarded facts (F6), terminators (F7), contracts as facts
  (F8), cells of escaped memory and field places (F5's memory part);
  a counted pointer as a pointer value (`assume bounds` with a size in
  a register, and a count's `>= 0` at entry, static-bounds.md:96-98);
  a relation through `mul` or a `sub` of two registers; a `&&`/`||`
  value a block stores in a slot; `check ne(r, 0)` on a truth register
  (bounds-check, ctype, contracts). Each is a later increment, sized
  by the harness.
- The choice of difference bounds over Pentagons rests on W4 below,
  not on Pentagons' paper, which is read from a search summary: an
  interval plus a strict order between two values cannot hold
  `j - b <= 0` or `%13 = %12 + 1`.
- Settled at build time (2026-12-16): each block's fact set is closed
  on every added fact, as the old prover's addBound
  (SemaSafeCBounds.cpp:142-169), and a contradiction marks the edge
  dead; an add or sub with a constant whose no-wrap the facts do not
  show at its definition is retried on each out-edge of its block
  (static-bounds.md:87-90); defining a register drops every fact on it
  and every cell holding it; the lowering folds a C integer constant
  expression to its constant (a `div` in the prover would have no Lean
  Op); a back-edge arm drops facts on the head's name only when its
  cell holds another operand; a block visited 64 times leaves its
  function with no proven verdict; a pointer comparison gives a
  `cond_br` but no fact.
- Built (2026-12-16). Census, both modes: lost keys lit 622 / 632,
  ports 11,685, holes 382, corpus 34,174; 0 crashes; 119 gained keys
  per mode, none new beyond increment 1's classes except members and
  elements reached through a held local pointer (`p = &v; p->n`) and
  three in-bounds accesses to an object whose lifetime ended (a-48,
  r-32 in attack4; temporal, rejected by the lifetime rules, and
  CodeGen's bounds check passes them too). Two lowering defects found
  by it and fixed: a block's by-reference captures were not passed by
  address; a pointer promotion whose bounds the core does not state
  (`__ended_by`, the null-check promotion, a flexible array member's)
  returned the pointer with its object's bounds, which is wider than
  CodeGen's, and now gives the result of an unknown call on the
  pointer: the call's argument makes the pointer's slots escape, so
  they hold no cell anywhere in the function, and the result has no
  value and no derivation (a store through `g.f.d[0]` reached `g.k`
  while a bare havoc kept its cell). The last removes the
  flexible-array-member class of increment 1's gains (its bounds are
  the count's, not the object's; the reading above was wrong) and
  loses 5 to-single keys both provers proved (b29, b31, c008, c016,
  c059: a flexible-array-member struct made single): a lost key with
  ownership on, so removal waits on them. The old prover proves them
  from the struct's header size; a narrow by the count would not
  (b29's count, 60, is past its 4-byte object), so the core needs the
  header-size bound of a single pointer to such a struct, whatever its
  count. 14 functions fail the dominance check (GNU `x ?: y`
  in 13, `*id(0) = 1` in one) and get no proven verdict; 0 reach the
  visit cap. The redefinition drop is defensive: with it off, lit and
  every probe give the same verdicts, since the entry arm never
  carries a register the loop defines.
- `__ptr_lower_bound` and `__ptr_upper_bound` give the result of an
  unknown call on their pointer, for the same reason: as a havoc,
  `*__ptr_lower_bound(&x) = 9` kept x's cell and the core proved
  `a4[x]`.
- An unsequenced store keeps its havoc value, and its computed value
  goes to an unknown call, so a slot whose address it holds escapes:
  with a bare havoc the core proved `a[x]` after `int *p = a;
  (p = &x) == (p = &x); *p = 7;`. Treating every pointer havoc as
  derived from every slot instead costs 3,320 corpus and 136 port
  keys, because a record parameter's havoc fields then drop every
  cell. The `++`/`--` and compound-assignment sites take the same
  shape for conformance only: their value comes from a load, which has
  no derivation.
- The cost of these calls is hidden: the census does not move only
  because increment 2 holds no cell through a `narrow`. A bound or a
  promotion's pointer that is an opaque call result cannot prove a
  `bounds-check` key; increment 3 needs it as a value derived from the
  pointer.
- Its soundness rests on review rounds 54 to 56 and a 2,000-program
  differential fuzz (no gained key at an executed out-of-bounds site),
  not on Lean. The fuzz generates none of the shapes of the three
  holes above (annotated pointers, unsequenced writes, the bound
  builtins), and the claim that no other lowering site has the fault
  is round 55's reading of the `havoc(` sites, plus probes of forge,
  a record copy, a conditional, a comma and a record-returning call.
  Review rounds 57 and 58 ran 2,401 programs from a grammar with those
  shapes, with 0 gained keys, but that grammar could not find them:
  each program stored `&x` and `&y` into a record, so both always
  escaped, and one shape that let `x` escape hid every other shape's
  holes in the same program (review round 59). The grammar is now
  `ports/alias-fuzz-gen.py`, with each shape in its own function and
  its own locals, and `ports/alias-fuzz.sh` reports a finding when a
  gained key's site ran out of bounds in the ASan reference build.
  Each of four hole classes put back gives findings in 300 programs: the bound
  builtin's havoc 21; the unstated promotion's havoc 16; a store whose
  value does not escape 153; the unsequenced store, which needs both
  its store site and its read site reverted (either one alone lets the
  address escape), 22. On this build 2,000 programs give 0 gained keys.
  Shapes that store a local's address escape it in their own function
  whatever the hole, so the record-copy, record-returning-call,
  conditional and forge shapes reveal a hole only with a mutant that
  also drops that escape; none of them has a mutant run.
- "A pointer with no derivation points only into escaped slots" is now
  held by the constructors, not by each site (surface-compare verdict,
  candidate E): `havoc` asserts its type is not a pointer; `load` takes
  the object's qualified type and gives `uncomputed` for a volatile or
  atomic one; `uncomputed` is the one constructor of a pointer havoc,
  for a value no instruction of the function computes (from memory the
  core does not track, from outside the function, or indeterminate); a
  pointer the function computes has no havoc constructor and goes to an
  unknown call with its operands (`unsequencedValue`, the bound
  builtins, the unstated promotions). With the bound builtin's call
  put back to a havoc, the assert fires on `bound_store_reaches_local`.
  The census is unchanged; a volatile-only site that read an atomic
  object with a `load` now gives `uncomputed`. What stays by
  convention: a site that calls `uncomputed` for a computed value
  writes a false name, a `load` caller must pass the object's
  qualified type (four that stripped it now pass it; Sema rejects a
  volatile or atomic field in an `_Invariant`), and an unknown call
  must list every operand
  (`unknown(E, {})` for an `OpaqueValueExpr` with no source is
  unchecked). A pointer havoc has no Lean rule: BoundsCore gives every
  havoc an integer. The cell rules are now derived from BoundsCore's
  `OkI` and `Edge` under `Fence` (safe-c-lean/SafeC/BoundsCoreCells.lean):
  a store through an address the escape set does not derive from a
  kept slot leaves its cell's interval (`OkI.storeKeepsCell`, from
  `store_misses_kept`); a store through the cell's own address sets it
  (`OkI.storeSetsCell`); a store through another cell of the slot
  keeps a cell it does not write (`OkI.storeKeepsOtherCell`); a load
  reads it (`OkI.loadReadsCell`); an arm's interval implies the hull at
  a join (`Edge.hull`); and an edge may drop a fact (`Edge.drop`). The
  link from the C++ prover to these rules is by hand, as for
  Esc.Closed: that a widened interval is a weaker fact, that the
  prover's final states are a fixpoint so each edge holds, and that the
  prover applies only these rules are arguments, not theorems; Lean's
  cells are single addresses, so the C++ erasure of cells that overlap
  by type width is not modelled (it is conservative). Not covered: a cell
  holding a register as its value (the prover's "load of a held cell
  is the held operand" with a register operand, and its redefinition
  drop), the relational facts x - y <= c, and the 64-sweep cap's
  fallback.
- Witnesses (attorney round 10; safe-c-static-bounds-accept.c, each
  lost with ownership on): W1 :32-37 early_return, W2 :22-29 for_loop,
  W3 :95-102 local_pointer, W4 :598-605 fill_to_guarded_count, and a
  probe `a[s.idx]` with s a local struct.


Increment 3, proposal, round 2 (attorney round 1 answered; not built).
Measured first (2026-12-16, 30 keys sampled per kind from the ports'
lost keys with ownership on, each traced through `-safe-c-print-core`;
totals member 1,317 keys unique by kind, location and text, to-single
956, bounds-check 743, subscript 626; ten other kinds, 1,731 keys, and
lit are not sampled). What each sampled key needs (attorney round 1's
re-derivation; the first table recorded only the first blocker):

| kind | needs |
|---|---|
| subscript | count in a register 11; constant count 6; count and index loaded through a pointer parameter's fields 6; call result 6; `__single` 1 |
| bounds-check | constant-true 3; of 27 call-site conditions, a slot or global narrowed by a constant 13, `__single` plus a constant 2, a loaded counted pointer 4, a promotion or `TerminatedByToIndexableExpr` 8 |
| to-single | load of a `T *__single` 7; a direct call that returns `T *` 20; a promotion 3 |
| member | a direct call 16; a promotion 5; a loaded `__single` field 6; `__single` 2; other 1 |

Every call-site condition is `lower <= p && p <= upper && n <=
(upper - p) / k`, 9 of the 27 with `p == 0 ||` before the count leaf
and 5 with `0 <= n` as one more conjunct.

Elements (c1 and c5 settled in `increment-3-encodings.md`):
- P1, sizes as operands: a pointer value's offset and size are each a
  constant or a register, in bytes, and the prover relates facts
  through `mul` by a constant k > 0 when neither product wraps
  (x - y <= c gives k*x - k*y <= k*c).
- P2, `assume bounds(p, n)` as a source: after it, p has at least n
  bytes from its offset (Lean's fact is `lo <= x` and `x + n <= hi`;
  the size is a lower bound, not the object's end). Beside it the
  lowering emits `assume le(n, 2^61 / k) count` for the count n of
  k-byte elements: no object holds more than 2^61 bytes, the old
  prover's premise for a `__counted_by` parameter (SemaSafeCBounds.cpp
  :6567-6569), here at every site the count source emits (c6 in
  `increment-3-encodings.md`). The `mul` may wrap, so the prover cannot
  infer it, and 2^61 fits a fact's constant (FactBits), so the fact is kept. Without it
  `shift` cannot show that a `size_t` index below n does not wrap in
  the add's type. With it and P1, subscript samples #1 and #4 are
  expected to be reached; #5, #15 and #27 also need P2's pointer side
  for a pointer read through a held cell, which `assumeBounds` skips
  today; #2, #24 and #16 need other facts. All by trace, not run.
- P3, a `__single` value's object: the lowering emits `assume
  bounds(v, sizeof(T)) single` after a load or a call whose type is `T
  *__single` (or a call returning `T *` with -fbounds-safety's
  `__single` default) whose declaration makes it non-null: `_Nonnull`
  written, or unannotated outside a system header under
  `-fnullability-default=nonnull`. The default is not on the type
  (Sema only stops the missing-nullability warning, SemaType.cpp
  :4667-4673); NullabilitySafety decides it from the declaration
  (`unannotatedMeansNonnull`, NullabilitySafety.cpp:2425-2435, for a
  field or a return; for a parameter, the per-parameter judgment at
  NullabilitySafety.cpp:2369-2370: the default applies, the parameter
  has no null default argument, and the callee's definition does not
  test it against null), so the lowering asks the same predicate,
  shared, not a copy. A local has
  no declared nullability and gets no assume. A parameter also gets
  the assume at entry: a later load of its slot reads the held cell,
  so it resolves to the parameter's register, defined at entry (P2's
  rule applies only in the defining block; count_constant in
  safe-c-core-sources.c is proven only through the entry assume).
  Nullable values (26 of the 36 direct-call samples, and the 6 loaded
  `_Nullable` fields) stay lost: they need a fact that holds on the
  non-null arm of a null test, which no element gives.
- P4, the call-site bounds-check condition, lowered leaf by leaf by
  the grammar Sema builds it with: `&&` gives both sides' checks; `!p
  || C` gives a null-test split with C's checks on the non-null arm; a
  bound leaf `lower(p) <= p` or `p <= upper(p)` gives `check bounds(p,
  0)`; `n <= (upper(p) - p) / k` gives `check le(n, SIZE_MAX / k)` for k > 1
  (the `mul` is in `size_t`),
  then `check bounds(p, mul(n, k))`; an `__ended_by` leaf `p + n <=
  upper(p)` gives `check bounds(p, mul(n, size))` and `p <= p + n`
  gives `check le(0, n)`, for an n no wider than `size_t`; an integer
  leaf (`0 <= n`, `Count == 0`) is a comparison check; any other leaf
  lowers as today. The two p are one expression, or two lvalue reads
  of one variable, whose address no evaluation between them changes
  (2026-12-19, n036's `f(a, a + 2)`); two rvalue reads of a pointer
  variable stay apart, since a call in another argument may store to
  it. Every
  check carries the condition's key, and a key's verdict is the
  conjunction of its checks, at the error site as in the compare
  harness (AnalysisBasedWarnings.cpp:4391). No in-scope sample has a
  register n with k > 1; that path needs its own test. The constant-true samples become `check eq
  size_t 0, 0`, which the prover decides today.
- Not in it: subscript samples #2 and #24 (a `_Pre` with `!=` gives
  the guard's `size - 1` no lower bound) and #16 (a guard on `(int)i`
  the join does not relate to i); nullable values; loaded pointer fields' counts and
  indices (6 subscript keys); promotions (8 bounds-check, 3 to-single,
  5 member keys); a relation with an unknown count beyond x - y <= c;
  a `bound` instruction and comparisons as values (c5).
- Lean: P2 and P3 use the existing `assume` rule; P3's trust is one
  line in the trusted links (a non-null `T *__single` points at a T,
  and a pointer field the declaration makes non-null holds a pointer
  when read, which assumes no zeroed or uninitialised struct reaches a
  read of it),
  and P2's count range is the count source's second premise (no
  object holds more than 2^61 bytes). P1 needs the monotonicity law over
  `wrap` as a lemma. P4's leaf translation against CodeGen is trusted
  link 1, tested by lit, as the other `check bounds` kinds are. A cell
  that holds a pointer is covered for stores and loads: those
  BoundsCoreCells rules hold for any property of the cell's value
  (`CellHolds`). The C++ join gives a cell whose arms differ a name;
  since C10 a name has a pointer value, the hull of its arms' values,
  which needs no Lean rule: an assertion is any predicate on the state,
  and `OkT .br` asks the target's assertion of each arm.

Increment 3, built so far. P2's base rule (2026-12-17): an `assume
bounds(p, n)` with a constant n gives p n bytes from offset zero, in
the block that defines p and when p does not read a held cell, as
increment 1's narrowing does for an integer. Census: lost keys 632 to
610 in lit, 11,685 to 11,480 in ports, 382 to 380 in holes, 34,174 to
34,089 in the corpus (ownership on); no key newly lost, compared per
key and job; 0 crashes. Three keys are newly gained, all in programs
still rejected: `q[4]` in attack4 a2_ret_n3.c, proven from the
callee's return count (the callee's `return p` is the error that
discharges that premise; the count's value also rests on reading the
argument `k` before its sibling `k=1`, an order C leaves unspecified), and the to-single and member keys of
`(struct F*)p` in spatial d009.c, where p has exactly the 4 bytes
`struct F` takes (the flexible array's count stays an error).
A call argument's read that is unsequenced with a sibling argument's
write was a computed value (review round 62): -fbounds-safety binds a
counted call's arguments to opaque values, whose children are empty,
so the shared unsequenced analysis saw neither access, and `f(a, k,
k=1)` gave a callee count n = 4 on one argument order. The analysis
now enters an opaque value's source once, walks a call's bound
argument as that argument, and walks each bound source where it is
bound (a BoundsCheckExpr or a binding MaterializeSequenceExpr), so a
counted call nested in an operand, as in `use(f(a, k)[3], k = 1)`,
shows its read of k to the sibling write (review round 63: the old
prover accepted that program); an opaque value referenced elsewhere is
a use of its bound value, not an access (walking every reference
rejected the correct `p++; n--;` of corpus spatial b40.c). Census
against P2's: the `q[4]` gain above is gone, and the old prover no
longer proves the call-site checks of attack4 a2_ret_n3.c and
a2_arg_order.c, programs it already rejected; no key newly lost.

P2's count range (2026-12-17, c6): `assumeCount` and the promotion
emit `assume ge n, 0 count` (since design 8 `assume le 0, n count`) and, when the count's type allows more,
`assume le n, 2^61 / k count` on the count in its own type, before the
conversion to `size_t`; k comes from the same operand as the `mul`,
and a non-constant k gives no upper fact. `LargestObjectBytes` is the
one constant, with a `static_assert` that it fits FactBits. The
lower fact is a consequence of the existing premise: a negative count
makes `assume bounds(p, n * k)` a wrapped size, already trusted false.
Census against the unsequenced fix's: three new gained subscripts
(attack4 a1_cnt_view_neg.c `x.p[70]`, b6_g45.c `p[0]`, spatial w19
t068.c `w.d[3]`) and one lost key gone (spatial w2 b43.c `p[0]`), all
in programs that store a negative count and are rejected at that
store (the pointer-assignment check, Sema's paired-assignment rule,
or Sema's negative-count error), so each gain rests on the
count-annotation premise; no key newly lost. The ranges alone reach
no register-count key: that needs P1.

P1 (2026-12-17): a `PointerValue` keeps its numeric offset interval
and constant size, and may also name its offset by a term equal to it
(a pointer add to an offset-0 pointer) and its size by a term it is at
least (`assume bounds` or `narrow` by a register). The numeric and the
named parts are both true, so every reader that ignores the names
reads what it read before; this is the one pointer form of 1a written
as a conjunction rather than a sum. A register defined as `mul x, k`
with a constant k > 0 records (x, k), and `provesScaledLE` applies the
`mul` rule at the query: `k*x - k*y <= c` from `x - y <= floor(c/k)`,
and `a - k*y <= c` from `0 - y <= floor((c - a)/k)`, only where the
factors' values in the state keep both products inside their types
(`wrap_mul_le`, BoundsCoreMul.lean). Applying it at the query, not at
the `mul`, uses a guard learned after the `mul` and stores no k*c. A
named term is resolved when the value is made, as `Converted` and
`Reads` are; that is sound because a register's definition dominates
its uses, so a term a pointer names is not redefined while the pointer
lives. Census against the count range's: 195 lost keys gone (163
subscript, 16 deref, 13 to-indexable, 3 member), none new lost or
gained; corpus verdicts unchanged.
1a's differential residual is `clang/utils/safe-c/fuzz/counted.ts`:
random counted-buffer subscripts (six element types, seven count
types, six index types, thirteen guards, eight index forms, loops and
branches) compiled with `-safe-c-core-compare`, where a `gained` line
against the old prover is a finding. Seeds 1-40, 50 functions each:
0 gained, 0 crashes; the core proves 190 of the 334 functions the old
prover proves (164 of them with k > 1).

A forge's bounds (review round 66): `__unsafe_forge_bidi_indexable(T *,
a, 4)` lowered as `assume bounds(a, 4) unsafe` on a's own register, and
`assumeBounds` leaves a register that already has a value alone, so
the forged pointer kept a's whole object and `q[3]` was proven where
the run traps. A forge now lowers as a call on a that writes nothing, followed
by `assume bounds(r, 4) unsafe` on the call's result, so its pointer
has exactly the stated bounds, narrower or wider than the object; a
`__single` forge assumes one pointee, and a forge with neither
(`__terminated_by`) is the unknown call alone. A `narrow a, 4` in place
of the call (65c0397, reordered in ddd8280) is UB in the Lean model when 4 bytes exceed a's
bounds, and the `unsafe` trust then sat in no assume (design attorney
round 7). Census: no key changed; corpus unchanged.

A `__single` converted to a bounded pointer (review round 68): the
conversion kept the register's bounds, so `(char *)p` for a `struct
pair *` parameter, or `&a[0]` held as `int *__single`, widened to the
whole object and `b[1]` was proven where the run traps. CodeGen gives
the converted pointer one source pointee (`EmitBoundsSafetyPointer
Conversion`, zero bytes for an incomplete one); the lowering now emits
that narrow. A narrow that leaves its source's bounds as they were
gives its result the source's term, so a pointer converted on each arm
of a join still holds one term there (corpus fz-13-13.c lost 21 keys
without it). On a null source CodeGen gives the converted pointer
`[0, sizeof T)`; Lean's `narrow` of `.int 0` gives `.int 0` (c9,
increment-4-encodings.md), stricter than CodeGen, so the conversion's
narrow is defined on null runs, and an unproven one is the narrow row's
gap.

P3, parameter entry (built): NullabilitySafety's per-parameter
judgment is now the free function `paramNonnullByDefault`, beside
`isNonnullType` and `unannotatedMeansNonnull` (c8's C4), and the
lowering asks it at entry: under `-fnullability-safety` a `__single`
parameter with no bounds attribute, a pointee of fixed size, and a
declaration that makes it non-null gets `assume bounds(p, sizeof(T))
single`. A count fact on a register that already has bounds now
replaces them, since a flexible array member's count reaches past the
struct it is reached from: without that, `f->s` through such a
parameter lost its to-indexable key (corpus c037.c). Census against
the run before P3: 2,911 lost keys gone (1,479 to-single, 1,297
member, 125 subscript, 8 deref, 2 to-indexable), no new lost key, one
gained key (zlib trees.c:661 `s->depth[node]`: node <= 2 and depth has
573 elements).

P3, call results and loaded fields (built): a call whose declared
return type is `_Nonnull`, or unannotated with a direct callee
`unannotatedMeansNonnull` holds non-null, and a load of a field the
same predicate holds non-null, get the same assume. Census against
the entry run: 1,950 more lost keys gone (1,464 member, 288
to-single, 189 deref, 9 subscript), no new lost key, 20 new gained
keys, all zlib member accesses at fixed offsets through the results
of `deflate_state_of` (which traps on null) and `inflate_state_of`
(an `__unsafe_forge_single` the port vouches for). A `_Nullable`
value stayed lost after its null test, and a C library function the
analysis holds to return null on failure (`libcReturnsNullable`:
malloc, getenv, strchr, ...) gave no assume whatever its declaration
says; C9 below replaces both.

C9, built (candidate A of increment-4-encodings.md): a `_Nullable`
`__single` with no bounds attribute and a pointee of fixed size, at
entry, from a call result (a libc result the analysis holds nullable
included) or from a field load, gets `assume bounds_or_null(p,
sizeof(T)) single`, Lean's `Cond.boundsOrNull`; a null-checking
promotion (`__counted_by_or_null`, an allocator result) lowers as
`assume bounds_or_null(p, n*k) count` and a `narrow`, in place of
the unknown call. The prover holds such a register as null-or-bounds
under a guard term: a pointer `op` keeps the source's guards, and a
narrow gives the same kind with its own term added. The state holds
the terms shown non-null, added on the `ne` edge of a `cond_br` of a
pointer against 0, and by an `assume bounds(p, n)` (String length,
below), intersected at joins, killed when the term is
redefined; a null-or-bounds value has its bounds only where the set
holds one of its guards (`Cond.boundsOrNull_ne`). `!e` in branch
position lowers as `cond_br eq e, 0`, so `if (!p)` gives the same
edge as `if (p == 0)`. Census against the run before (tmp.T4ghSkXwqU):
23,905 lost keys gone (11,141 member, 9,903 to-single, 2,379 deref,
452 subscript, 30 to-indexable; 19,955 corpus, 3,638 ports, 290
holes, 22 lit), no new lost key, 238 new gained keys (137 member, 66
to-single, 30 subscript, 5 deref); 17,433 lost and 384 gained keys
remain. Each gained key was printed at its source column and sorted
by where the bounds come from and which edge shows the pointer
non-null. 207 (137 member, 65 to-single, 5 deref) access a fixed-size
part of an allocation of known size after `if (!p)` or `if (p && q)`:
the header of a struct with a flexible array member, converted to
`__single` or written; the access past the count, the bug in those
corpus and hole programs, stays rejected by both provers. 28
subscripts index an allocation of known count after its null test:
cJSON's tests' `content[read_chars]` (18; `length >= 0` is tested
before `malloc(length + 1)`), parson's `copy[length]` after
`new_bytes(length + 1)` (6), `h[1]` of `calloc(2, ...)` (3), and
`(i?a:a)[i]` with a `_Bool` index (1). One (spatial r103.c) is the
`__single` conversion of a `_Nullable` field load under the
conversion's own null test; that program is rejected for reading a
pointer from a union. Two (holes round6/h049.c `p[12]`, `p[0]`) rested
on an `alloc_size` result of constant size 2^63 + 4, assumed as
stated; a count that folds to a constant whose bytes exceed
`LargestObjectBytes` (2^61, itself allowed) now gives no assume, at a
counted declaration and at a promotion alike (`exceedsLargestObject`),
a two-argument `alloc_size` product included (review round 75), and
both keys are gone. A use before the test, and an arm
that reaches a join untested, stay lost.

C10, built (increment-4-encodings.md, c10 after attorney rounds 8-11
and the ch3 verdict): a join name gets a pointer value in one table
beside `Values`, written at the name's join (and at `widenAt`'s
rename) as the hull of the values its arms' held terms have in their
own states: offset interval hull, least constant size, and null or
those bounds, guarded by the name itself, when an arm holds constant 0
or a may-be-null value guarded by its own held term; any other arm (no
value, a nonzero constant, `p + k` of a may-be-null p) gives no value.
An entry is unset, held or dropped; a held entry whose hull changes is
dropped for the run, and a change sets a flag `fixpoint` reads. A null
test admits a name, so `if (q)` on a joined cell marks it, and a
block's own names leave the non-null intersection at its join. Census
against the run before (tmp.uwkaNTJFJb): 5,028 lost keys gone (2,541
member, 1,845 deref, 609 to-single, 23 to-indexable, 10 subscript), no
new lost key, 13,764 new gained keys (11,903 member, 1,832 to-single,
18 to-indexable, 6 subscript, 5 deref); 9,026 lost and 14,124 gained
keys remain (counted per translation unit; 13,662 distinct sites).
13,631 sites are in the generated attack4 fz-* programs, whose loops
test a nullable local (`if(a)use(a->v)`, `if(h3&&h3->head)`,
`for(...;b;...)`, `if(a)free(_Take(a->next))`) or convert it under the
conversion's own null test (`v.p=a`); 12,396 sites have the test on the
access's line, and the rest were sampled and sorted into those shapes.
The 31 others, each read: cJSON's `set_tail(parent, last)` after `if
(last != NULL)` and `cJSON_Delete(item)` after `goto fail` and `if
(item != NULL)` (5 to-single sites, 10 counting the tests' spelling
`tests/../cJSON.c`); cJSON's tests' common.h:102
to-indexable of `content` after its null test (C9's `content[read_chars]`
function); holes blind2 alloca_vs2.c `q ? q[0] : 9`, q null or a
16-byte `alloca` block; spatial g0044, g0064, g1006, g1167 `(i?a:a)[i]`
with a `_Bool` index into at least 3 elements; and 15 attack4 and
spatial programs that test a joined local before `*q`, `q->v`,
`e[0]` (e null or a 1-element array), `_Take(k->next)` or a
`__single` conversion, or convert a conditional of null and an address
or of two string literals (size the shorter). Several of those programs
are temporal holes (a use after `free`), outside bounds. The old prover
loses a pointer at a join; these are its gap, not the core's trust.

C10's review (round 79) and what stays open. A differential fuzz of
joins, conditionals, `p ± k`, null tests and loops over stack arrays
(three generators, seeds 0-1500 each, 1,390 gained keys) ran each
program with a gained key under ASan for 16 inputs: no ASan report on
a gained line. The gained counts above rest on three methods, none a
proof: 12,396 sites by a text match of a null test of the same base on
the access's line, about 1,235 fz-* sites by samples, and the 31
others by reading; the `_Owned` list corpus (11,903 member keys) ran
under no sanitizer, since it does not build outside Safe C. Two
gained keys are on dangling memory: l-15 `*r` after `free` and
alloca_vs2 `q[0]` after its VLA scope; both belong to the temporal
checks (ownership, lifetimes), not to bounds. A key lost because the
old prover is unsound: `r = q; q = find(); if (q) r->v`, where the
test is of the new `q` and not of `r` (review's j3.c C), the old
prover proves and the core does not;
the nullability check rejects the program, so the key is in the class
of the 74 untested `_Nullable` keys whose count toward zero lost keys
waits for the user. A `to-indexable` gained key at
`__unsafe_null_terminated_from_indexable(content, content + n)`
checks `bounds(content, 0)` only, not the end pointer (review's j7.c);
this predates C10.

After C10, two fixes. A `!=` edge whose operands the state proves
equal is not taken; before, `compare` returned true for every `!=`, so
a loop's first sweep reached `if (a)` with `a` constant 0, a null
entered the loop's join names and stayed there (`if (a) i = &a->v;
use(*i);` in attack4). A `narrow` of a value exactly 0 is exactly 0,
as Lean's is, and a hull reads such an arm as null. Neither needs a
Lean rule: `OkT .condBr` asks a target's assertion only under the
edge's condition, empty when the facts give the operands equal. The
census then showed a lowering defect the prune exposed: a logical
operator nested in another's operands had no slot write, so `r = a &&
(b || c)` read as 0 (unsound; `t[r]` gained, stb_image's `is_rgb`);
each nested operator now stores into its join's slot. Census against
C10 (tmp.BCxwGK1f4k to tmp.lRUJnv1DLV): 1,133 lost keys gone (817
deref, 278 member, 33 to-single), no new lost key, 13,765 new gained
keys (11,664 member and 1,972 to-single in attack4 fz-* programs, by
the same-line test match for 13,141 of them; the others outside fz-*
are branches a constant-null pointer makes dead); 7,893 lost keys
remain. Still lost and not addressed: a comparison or logical value
has no [0, 1] range (`t[a && b]` into two elements).

A same-line null test does not tell a check proven in a live state
from one proven because its block has no state, so the new gained keys
were split by a temporary mark on checks in a block with no state.
Of the 13,765, 13,613 are in such blocks: in 13,378 the region never
runs (llvm-cov over each program), in 229 the statement runs but the
check is under the conversion's own null test and the operand is null
each time (a runtime wrapper, which fires on a non-null control), and
6 were read by hand. The other 152 are proven in a live state; ASan
over their 27 programs reports nothing on their lines. The fuzz
oracle now also counts a dead-proven key whose region runs, compiles
the int-to-pointer seeds it skipped before, and has a fourth generator
of integer `&&`, `||`, `?:` and comparison values used as indexes and
conditions: 0 hits over 6,076 gained keys (4,580 dead-proven) at this
commit, 66 with the logical lowering fix reverted.

Causes of the 7,893 lost keys at this commit, from a temporary probe
that names why each failed check failed: 4,401 compare a value that
is not an integer interval, 3,668 of them bounds-check (clang's
`BoundsCheckExpr` at a `__sized_by`/`__counted_by` call or assignment
reads `__builtin_get_pointer_{upper,lower}_bound`, which the core
lowers as an unknown call; the condition is `p <= upper(p) && lower(p)
<= p && n <= (upper(p) - p) / K`); 799 compare a havoc with a constant
(784 term-from-indexable, the `__null_terminated_to_indexable` call
S2 names); 877 fail the window test on a known pointer (775
subscript); 819 have no pointer value (557 subscript); 233 may be
null; 545 lower to more than one check with different causes; 11 are
in functions the dominance test drops.

A null-checking promotion's count (review round 71): the lowering
still emitted the count's range assume (`n >= 0`, `n * k` within the
largest object) before `bounds_or_null`, on null runs too, where
`__counted_by_or_null(n)` leaves n unconstrained: `h(0, -1)` with
`int *__bidi_indexable q = p; if (n < 100) return arr[n];` traps at
run time and both provers accepted it. A null-checking promotion now
emits no plain count range (since design 8, a range guarded by p:
Guarded count ranges, below), and Lean's `boundsOrNull` and null `narrow` no
longer ask `0 <= k` of a null pointer (CodeGen gives `{0, 0, 0}` for
any count). The old prover still accepts `arr[n]` there, so that key
is lost with the old prover unsound as its cause. Census against C9's
run (tmp.tIQVmOwVyH): 22 gained subscripts gone (cJSON's tests'
`content[read_chars]`, parson's `copy[length]` and
`temp_string_copy[...]`) and 2 lost (parson.c:578 `cells[i]` after
the null test of a `new_sizes(n)` result): each needs the count range,
which holds where the pointer is not null, and the core has no fact
that holds only there. Open: a count range under the same guard as the
null-or-bounds value.

`_Take` (C9 siblings): a `__single` field taken by `_Take(l->head)`
now gets the same fact as one read, through one helper
(`assumeFieldPointer`); census, 3,350 lost keys gone (2,604 member, 746
to-single), none new. `_Take` of a pointer with bounds lowered as an
unknown call on the slot's address, so the slot escaped and every use
of the local in the function lost its held cell; it now lowers as
CodeGen emits it, a load of the pointer with its bounds and a null
store (CGBuiltin.cpp, `BI__builtin_safec_take`); census, 5 lost keys
gone and 2 gained (holes a32.c `u[0]` for `u = _Take(t)` of a tested
`calloc(1, sizeof *t)`: one 8-byte element, within its bounds). A
`__single` loaded from an array element or through `*pp` gets
`assume bounds(v, sizeof T) single` when the element type is
`_Nonnull` and `bounds_or_null` otherwise: the conversion rules keep
every `__single` null or a whole pointee (link 6), and only the
non-null half needs the declaration; census, 27 lost keys gone, none
new.

A terminated conversion (`TerminatedByFromIndexableExpr`, terminator
0, 1-byte pointee, no pointer-to-terminator) lowers to `check
terminated(p)` before the conversion's call, and every other one stays
`checkUnexpressed`. Lean's `terminated p` holds when some cell from p
up to p's upper bound is `.int 0`. A string literal of 1-byte
characters whose array has room past its length gets `assume
terminated(g) string-literal` right after its `global`, and the prover
keeps, per state, the registers so assumed with the size of the
pointer's bounds at the assume (`ZeroWithin`); every store and every
call drops all of them, so no fact about memory is kept across a
write and Lean needs no premise that a literal is never written. A
check is proven when its pointer's term is such a register and its
value is at offset 0 with a size at least the recorded one
(`Cond.terminated_mono`; BoundsCoreTerminated.lean accepts the full
narrow and rejects the narrow one byte short). The invariant the types
do not fence: the recorded size is the bounds' exact size, which holds
because the one emission site follows the literal's `global`, whose
value is exact. Design attorney (2026-12-17) cut the slot-cell half of
the first design: the conversion's own call escapes the buffer's slot
and a narrow carries no slot offset, so it cleared no buffer key;
surface-compare picked the assume with a source over a prover rule on
`global` because a shrinking narrow gets a fresh term, so a window
that leaves the 0 out cannot reach the check. Census against
ef8f8b0's run (tmp.7pyKXtWEEE): 696 lost term-from-indexable keys
gone, none new; 1 new gained key (corpus b2_sv48.c,
`(p[3]='x',"a")`: a comma yields the literal, which the old prover's
strip loop does not look through). The 147 left are buffers (a ghost
terminator position, a tested zero element, snprintf's result in the
old prover), among them 2 `b + k` and cJSON's `deep_json` under the
TEST_ASSERT macro's text.

An or-null counted parameter (`__counted_by_or_null`, and a
`_Nullable` `__counted_by` or `__sized_by` under
`-fnullability-safety`) now gets `assume bounds_or_null(p, n * K)
count` at entry, as a plain count gets `bounds`, with no count range,
since a null p leaves n unconstrained. The use's own assume cannot
stand in: it is on a load that reads the parameter's term, which
assumedBounds refuses. Proven now: a count in bytes or a constant
count. Still lost: an element wider than a byte with a variable count
(`n * K` may wrap) and a signed count on the non-null arm (`0 <= n`);
both need a count range under the same guard as the null-or-bounds
value. Census against db7fcd9's run: 45 lost keys gone, none new, no
new gained key. `if (n < 100) arr[n]` after `q = p` with a signed n
stays lost (the old prover accepts it on null runs, review round 71).

The use's own assume now reaches a term it cannot replace (c12 in
`increment-4-encodings.md`). An `assume bounds(p, n)` or
`bounds_or_null(p, n)` whose p is not its own register (a load of a
held cell, or an unchanged `narrow` of one) records in the state that
p's term has n bytes from offset zero, null or not as the NotZero set
says. The record lasts until the term or n's term is redefined (Lean
`Cond.bounds_frame`: a store, a call or a set of another register keeps
the condition), and a join or a loop head keeps it only where every
arm has it. The term reads so only where it has no pointer or
or-null value of its own and the facts do not show it exactly null:
`const char *w = buf; struct str c = {w, 4}; c.p[0]` leaves w its 8
bytes, and a loop whose `v.p` and `b` only ever hold null keeps `if
(b) b->v` dead. Proven now: a counted field of a
struct passed or returned by value (str_trim's `s.p[b]`, text.h:72
and :74, 40 keys each), of a struct joined from arms holding different
values, and of one reassigned on a loop's back edge (the subscript key at
tsort.c:91:54; the ctype key at :91:31 has another cause). Still lost:
an or-null counted field under `if (p && b < len)`; an or-null field
of a joined value; a struct with a union or bit-field leaf beside the
count, whose havoc is an unknown call; and text.h:56:18 (`{s.p + from,
n}` in str_part). Census against the strlen commit: 277 lost keys gone
(137 subscript, 131 bounds-check, 3 to-indexable, 3 member, 3
to-single), none new, 0 crashes; 35 keys newly gained, all in three
fuzz programs another check rejects (attack4/own/p/fz-13-25.c,
fz-15-23.c, fz-16-23.c): `w = mkcv(...); e = w.p;` in a loop, then
`if (e) e->v`. The load of the call result's `_Nullable` field is a
held term, and its C9 `bounds_or_null(p, sizeof(T)) single` assume
now gives it, and the loop-head value of `e`, a node's bytes (lit
`last_value`). `Cond.bounds_frame` covers the registers an entry
names; that an entry keyed by a join name survives a join and a loop
head only where every arm has it rests, as for NotZero, on C10 and
the review rounds. The fuzz grammars do not build this shape, so
their unchanged counts are no evidence for it.

A null test of an or-null value now marks each of its guards non-null,
not only the tested term: `if (s == 0) return; valid(s, n);` tests one
load's `narrow`, and the call's argument is another load's, whose
guards include the parameter's. A guard is null exactly when the value
at offset 0 is (Lean `step_narrow_toInt`: a `narrow` keeps its
pointer's address), so the rule applies only to a value at offset 0;
`q = b + 1; if (!q)` tells nothing of `b` (`sum_tested` stays lost).
An `add` back to offset 0 keeps its value's guards (Lean
`op_add_net_zero`; `add_back_tested`: `r = q + -1` after `q = b + 1`,
proven; the prover gives a pointer `sub` no value, so `q - 1` gives
nothing to test), and a join's only guard is its own name.
Census against 1f7d97b's run: 11 lost keys gone (bounds-check: parson's
`memcpy(copy, string, length)`, lz4's `_extDict` calls, jsmn, zlib),
none new, no new gained key. A loop over the count on the tested arm
(`zero_tested`) still needed the count range under the guard; the
guarded range below proves it.

The count range under the guard is parked (2026-12-17) after two
throwaway ceilings measured against c06be24's run (tmp.jSgY9817Pi),
neither committed. Assuming the range unconditionally for an or-null
count, which is unsound on null runs, takes 124 lost keys at 32 sites
(cJSON's `numbers[i]` and `strings[i]` in the `Create*Array`s and
`print_into`, 22 lz4 calls, parson.c:578, jsmn, lz4's test.c) and
gains 46 keys: the most any guarded range can take. Two other causes
stand between a guarded range and the parameter rows (design
attorney, round 1): a `narrow` at the null test whose size term is the
entry's `n * K` written again fails `within` before the edge, so the
edge has no value to release; and a signed count's conversion to
`size_t` at entry is a different register from the one at the use.
Taking two such terms as one value (same product factor and K, or
conversions of the same source) takes 28 keys at 10 sites and gains 21
keys at parson's allocator macros, which are not checked. Next:
`within-fails` subscripts (776 keys at db7fcd9). The range at a use is
built (Guarded count ranges, below), and a narrow to a term's held size
(Held-size narrows, below) takes the narrow written again at the null
test, the parameter rows with a signed count included
(`param_signed` in safe-c-core-held-narrow.c).

Field places (F5's memory part, strict tier, 2026-12-17): a scalar
load through a pointer that no slot's address derives keys its value
by the pointer's variable, a constant offset (a chain of `add`/`sub`
of constants, `AddressOf`) and the type, and a second load of the key
reads that value. One test drops a place against each instruction's
may-write value (D4): a store to a kept slot's cell writes no field
place (Lean `slot_store_misses_field`, `OkI.storeKeepsField`,
`OkI.storeKeepsFieldCell`); a store to a field place sets it and keeps
the places of the same base at disjoint byte ranges (Field stores,
below); every other store, a store to a non-register address and every
call drop them all; a new value of the base drops the places on it; the join
names a place like a cell and drops one whose base is the block's own
name. An `add` of 0 keeps the pointer's offset term (Lean
`op_add_ptr_zero`), which `(p + off)[0]` needs. Each write the
lowering does not make a plain store is a call or stores (atomic and
bit-field stores, asm and `va_arg` are calls; aggregate assignment is
a store or a call; a float store through a union is a store), so it
drops the places; a bit-field store between a test and a
use (`bitfield_between`) stays lost where the old prover keeps the
other field. Census against c06be24's run: 434 lost keys gone at 120
sites (280 subscript, the cJSON `buffer_at_offset(buffer)[0]` group
among them; 84 bounds-check; 63 term-step; 6 member; 1 deref); 13 new
gained keys, each a test and a use reading the same place with no
store or call between (jsmn.h:126-131, zlib inflate.c:690-765,
parson.c:1195, safe-c-term-step-field.c:99 where the old prover's path
takes one arrow). A throwaway prototype that never drops a place
(unsound) took 456: about 22
keys wait on finer may-write sets. Three fences have no test that fails
without them: a field place's base derived from no slot (a kept
pointer to a slot makes the slot escape, so no program found reaches
it), `define`'s drop of the places on a redefined base, and the join's
drop of a place whose base is the block's own name. A fourth, from Field
stores: a field store whose type or kept place has no fixed size drops
every place (no store of such a type is lowered).

String length (F5's memory part, 2026-12-17): `length r p` (Lean
`Inst.length`, `strLen`) is the length of the null-terminated byte
string p points to. A call of the C library's `strlen` (name, extern
C, declared by a system header, one `_Nonnull` parameter, the
nullability analysis on) and `__null_terminated_to_indexable(p)` of a
byte string ended by 0, the old prover's `strLenOf` pair, lower to it
through one helper that puts `bounds(p, 0)` before it, the premise of
Lean's `OkI.length` (`Cond.bounds_reg_ptr`): an `assume` with source
`string-length` for a strlen argument, which the nullability error at
a `_Nonnull` parameter keeps non-null, and for the conversion's
operand, which the nullability error at the conversion of a pointer
that may be null keeps non-null (trusted link 6; until 2026-12-17 a
`check bounds(p, 0) term-to-indexable`, below). A gate
in the lowering cannot decide the operand's nullness: one on the
operand's type let a `const _Nullable` parameter and a local through,
and one on the declaration let a default-nonnull parameter assigned a
`_Nullable` value through (attorney probes s21, s24). The conversion
then gives `q = add p, 0` and `assume bounds(q, L) string-length`,
and every length gets `assume lt L, 2^61 string-length` (trusted
link 6), without which `i < L` does not keep `i * 1` from wrapping in
`ptrdiff_t`. The prover keys a length by the pointer's variable when
no slot's address derives the pointer, as a field place, and drops it
the same way (Lean `strLen_frame`, `OkI.storeKeepsLength`,
`OkI.lengthReads`). An `assume bounds(p, n)` adds p, and a null-or-
bounds value's guards, to the non-null set, a second producer beside
C9's `ne` edge, so a strlen of a value shows it non-null for a later
conversion. Census against 495154b's run: 209 lost keys gone (152
subscript, 57 bounds-check), 0 new lost; 128 new gained, each read:
a size `strlen(x) + k` that the cap keeps from wrapping (cJSON.c:260-
262 and :1660-1661, parse_examples.c:68-69, parson.c:1529-1532), and
subscripts and copies of the converted view under the length
(cJSON.c:586-589). New-only keys: every conversion's check, 20
unproven in the ports, each a new error at cut-over: cJSON.c:1660 in
19 TUs (`item->valuestring` after the call `ensure`, which may write
the field; the gained copy and subscript at :1660-1661 are its
destination, `output`, and do not read the conversion) and jsmn
testutil.h:59 (a local from `__unsafe_forge_null_terminated`, an
unknown call with no count, so there are no bounds to place p in);
non-null operands the prover cannot place also stay unproven outside
the ports (an element of a const array of literals, a pointer after
two `s++`, attorney probes s28, s29, s32); in lit, safe-c-nullability-terminated-conversion.c:17, a
`_Nullable` operand with no test, which nullability already rejects.
The kind has no error text yet: the old prover never makes it, and
the new prover emits no errors before cut-over. An `assume bounds(p,
0)` on a register its block defines and nothing read gives it 0 bytes
in place of its bounds (Increment 3's source rule); no lost key shows
it.

The conversion's operand is a nullability error, not a prover check
(2026-12-17, the user's choice between the two). NullabilitySafety
held the conversion null in, null out, while CodeGen
(CGExprAgg.cpp:732-747) calls strlen on the operand with no null
test, so a `_Nullable` operand assigned to a `_Nullable` view passed
both analyses. The conversion now reports its operand as a
dereference (`VisitTerminatedByToIndexableExpr`, through
`checkPointerOperandDeref`, the path of `*p` and of an atomic's
pointer), for every terminator, since CodeGen scans the memory for
each; the core assumes `bounds(p, 0)` with source `string-length`, as
for a strlen argument, and the kind `term-to-indexable` is gone. The
prover check rejected correct code the nullability analysis accepts
(an element of a const array of literals, a pointer after two `s++`);
the nullability error rejects only an operand that may be null. Like
strlen's, the lowering needs the analysis on (the driver refuses
`-fno-nullability-safety` with `-fsafe-c`); with it off, the
conversion is a call. The conversion's result still reads as
nullable where its operand does, so a return of it or an argument to
a `_Nonnull` parameter reports that too, in a program the conversion
already rejects; an initialisation and an assignment get the one
report. The new error reaches `-fbounds-safety -fnullability-safety`
without `-fsafe-c`, as an atomic's pointer does. Census against the
c12 commit: lost and gained keys unchanged (3328, 28098), one-sided
unproven 37 to 17 (cJSON.c:1660 in 19 TUs, now trusted rather than
proven, and the lit case safe-c-nullability-terminated-conversion.c:17,
now a nullability error; jsmn testutil.h:59 was proven at the parent;
the 17 left are deref and subscript keys); no program in the ports,
holes or corpus gets a new nullable-dereference error, and none is
newly rejected.

Contract conjuncts (2026-12-17): a `_Pre`, `_Post`, struct
`_Invariant` and loop `_Invariant` lower to one `check` or `assume` per
`&&` conjunct, as `checkBoundsCondition` lowers a bounds condition: an
integer comparison as itself (`check le int %4, 64 inv-write`), any
other conjunct as `ne int truth(v), 0`; a conjunct the core does not
express is, for a check, a havoc value that is not 0, and is left
out of an assume. Each check implies its conjunct, so the checks together imply
the contract, and each assume is a conjunct of a contract that holds.
Until then the lowering folded the conjuncts into one 0-or-1 value
(`and` of truth registers), and the prover, which has no rule for a
comparison as a value (Lean's `Op` is add/sub/mul), neither proved a
contract check nor used a contract assume. A ctype argument's range
check is two checks (`ge -1`, `le 255`) for the same cause. No change
to the prover or to Lean: each `Cond` is an existing `lt/le/eq/ne`.
Census against 9b9ed98's run: 621 lost keys gone (189 subscript, 171
ctype, 120 member, 85 pre, 31 post, 12 bounds-check, 7 loop-inv, 4
inv-init, 1 to-single, 1 deref), 0 new lost, one-sided unproven 17
unchanged; in programs accepted with ownership on, lost keys go from
501 to 482. One new gained key: puff.c:746:11, the count check of
`construct(&distcode, lengths + nlen, ndist)`, which uses the two
`post-after-call` assumes of `bits`'s `_Post(0 <= return && return <=
8191)` to show `nlen >= 257` and `ndist >= 1`; with the guard `nlen <=
286 && ndist <= 30` that is `nlen + ndist <= 316`, the array's length.
The 223 `inv-write` keys in accepted programs stay lost: a check after
a store through a pointer loads the field again, and that store drops
every field place (Field places, above), so the load has only its type
range. A store that writes its own place is the next design; a first
prototype of it lost cJSON.c:1274 in 19 TUs, because a join name of an
integer place has no range for `shift` to show `%16 = %15 + 0`. A
lost key the old prover proves wrongly: `_Invariant(a < b)` over `int
a; unsigned b;` with `{-1, 5}`, where C converts -1 to UINT_MAX and the
invariant is false (second exception). A `_Post`'s `return` is a
`long long` placeholder in the AST (ParseExpr.cpp), and the core reads
it as the result's value, unconverted, at the check before a return and
at the assume after a call alike, as safec.h states ("`return` names
the result") and as the old prover's callers read it. So `unsigned
long f(void) _Post(return > 5) { return 0x8000000000000000UL; }` is a
gained post key (review round 91, q1.c), where the conversion to `long
long` would make the condition false.

Field stores (F5's memory part, 2026-12-17): a store whose address is
a field place (base, offset, type) sets the place to the stored operand
(Lean `OkI.storeSetsField` for a register, `storeSetsCell` for a
constant), keeps every slot's cell and every place of the same base
whose byte range is disjoint from the written one (Lean
`OkI.storeKeepsOtherField`, `storeKeepsOtherCell`), and drops the rest:
a place of another base, an overlapping place (a union member, a
narrower write through a cast) and every place when either size is not
fixed. A place that holds a constant is kept across a store to a kept
slot's cell (`OkI.storeKeepsFieldCell`). Residual: Lean's memory holds
one value at each address and the lemmas take x ≠ y; the prover keeps a
place by byte-range disjointness on one base, which the lemmas do not
state. A join of a place that holds different values on two arms makes a
name whose bound comes from the arms' facts; a `size_t` arm's
type-range fact (2^64 - 1) was past the largest fact constant (2^61,
the old prover's), so the name had no upper bound and `shift` could not add `N + 0`
(cJSON.c:1274 lost in 19 TUs on a prototype of the store alone).
A fact's constant is now an `APInt` of the prover's width and is kept
when it has at most 67 significant bits (FactBits), enough for a 64-bit
type's range and the difference of two such values; Lean's
facts are unbounded integers, so the bound changes only which facts the
prover keeps. Census against d0e8ab0's run: 253 lost keys gone (per
TU: inv-write 248, subscript 4, bounds-check 1), 0 new lost, unproven
17; lost keys in accepted programs 482 → 344 (inv-write 223 → 85). The
107 new gained keys are a 64-bit size bound (cJSON tests common.h:88,
parson.c:339, parson tests.c:919), a byte stored and read before a
terminator step (`*p = 0x41; p++`, each in a program the term-assign
check rejects) and a count stored and read (`*n = 100; p[70]`, each in
a program another check rejects, except ab-14.c, where the read count
is 4 and the access is in bounds). The gained key is ab-14.c's only
error, so the program moves to accepted at cut-over: it runs clean under
ASan, and its one-past variant (`s.p[4]`) traps under ASan and stays
rejected by both provers. Still lost in vec.h and text.h: the
subscripts after `!v->p || i >= v->cap` (the or-null test does not
carry, P2), the stores after `free(_Take(v->p))` (a library call drops
every place, P3) and `v->len--` after `v->len == 0` is false (a `ne 0`
edge gives no lower bound). The slot store path keeps cells by the
stored type's size with no such fence: `cellAt` checks the slot's fixed
size, not the stored type's, and no store of a type with no fixed size
reaches either path.

Guarded count ranges (design 8, 2026-12-17): an or-null count source at
a use (a field, a call result or a parameter, promoted with a null
check) gets its
count range as `assume le_or_null(p) 0, n count` and `assume
le_or_null(p) n, 2^61 / K count`, where a non-null source gets the
same two comparisons as plain `le` assumes, with the same skips (Lean
`Cond.leOrNull`: p is null or the comparison holds; no type, as in
Lean). The prover records the comparison under p's term
(State::Guarded, with no duplicate) and assumes it at once when
NotZero holds that term; where NotZero gains a term (the `ne` edge of
a null test, `Cond.leOrNull_ne`, or `assume bounds`,
`Cond.leOrNull_bounds`), one function inserts the term and its guards
and assumes every comparison recorded under them. A record stays after
its release, so a join of a tested arm and a null arm keeps it (design
attorney, round 2: a pointer tested twice). A record goes when its
guard or a term is redefined, and a join or a loop head keeps one only
where every arm has it, as SizedBy. `check le_or_null` is never
emitted. The count range is one function, `countRange`, which returns
only `le` comparisons (lower <= upper); the or-null emitter reads their
operands as `LeOrNull`'s and does not read the kind, so a `ge` there
would assume the reverse (pinned by safe-c-core-count-range.c's
`count_range_or_null`). The plain range therefore prints `le 0, n`,
unlike the `ge v, min` of the type-range assumes. Decision (surface
compare, trigger c, 2026-12-17): `le` only over `ge` and `le` with a
kind test at the or-null emitter (one re-check and one branch more,
same prover behaviour); a `{Type, Lo, Hi}` record would make the kind
unrepresentable at the cost of a type no requirement asks for. Not built: the range at entry for an or-null
parameter (design attorney, round 1: no key needs it; the entry's
`bounds_or_null` stays without a range, so `count_or_null_unranged`
stays lost); the parameter rows above keep their two other causes.
No probe reaches the release at `assume bounds`.
Census against 80ce110's run (tmp.F3SdpWswSk → tmp.KPBOqxgjIN): 88
lost keys gone (per TU: subscript 52, bounds-check 19, to-single 17;
vec.h:62, :82, :88, :95 gone in 17 TUs each and still lost in some
others, parson.c:578, map.h), 0 new
lost, unproven 17; lost keys in accepted programs 344 → 275, the same
as an unsound unconditional ceiling (tmp.MKbdVz9l4s). The 18 new
gained keys are parson.c:1844-1846 and :1959-1961 in three rejected
TUs: `string` is `__counted_by_or_null(length)` and tested non-null,
so its range gives `length <= 2^61`, `length + 1` does not wrap, and
`copy[length]` lies inside `new_bytes(length + 1)`'s count. A record
stays after its release; the census does not change with it. Still
lost in vec.h: :102 and :103 (a `ne 0` edge gives no lower bound), :67
and :68 (the call to `free` erased `v->len`; :67 is taken by the call
row below, and :68 stays lost: `calloc` erases the place between the
two reads of `v->len`, and `len <= len * 2 + 8` is not proven), and :75 and the rest of :62 (a second read of the field
whose `narrow` fails `within`, so the null test shows only its own
register: the "same product" cause above; :75 is taken by the
held-size narrow below, and :62's memcpy stays lost).

Held-size narrows (design 9, 2026-12-17): a `narrow p, n` passes
where p's own value does not show `[p, p + n)` within its bounds but
SizedBy holds n itself for p's term and n's lower bound is not
negative: the count annotation's `assume bounds_or_null(p, n)` on a
held read recorded it, and `define`, the join and `widenAt` erase the
record once p's term or n is redefined (SizedBy's bookkeeping, not in
Lean). Lean `step_narrow_boundsOrNull` covers the step: from
`bounds_or_null(p, n)` at the narrow, it does not fault and its result
is null or in bounds for n; the result's guards have no Lean
counterpart. The result is the one a
narrow that passes `within` gets: n bytes from offset 0, null or in
bounds under p's guards and its own term where p's value is or-null.
The pointer's own value still reads first, as
increment-4-encodings.md:444-446 decided (`own_bytes_first`). No test
reaches either conjunct of the held-size test: with the size match
replaced by true, or the lower-bound test dropped, the 127 safe-c lit
tests and 2,000 probes (the attorney's, round 96's fuzz) print no new
gained line. The lowering emits each count narrow right after its own
`assume bounds_or_null(p, n)` with the same size register. Its other
narrows are of an array's address, which is never a held term, and of
a single pointer converted to one with bounds, to its pointee's
`sizeof`, which passes only where the held size is that constant. A
negative lower bound gives a result whose size proves nothing. The size match keeps
the rule's premise the Lean theorem's if the lowering changes.
Three shapes reach it: a second read of an or-null counted field
before its null test (the test is of the second narrow, which failed
`within` because the count's range is guarded until the test); a read
after a join whose arms hold different buffers (the name's value is
the hull of the arms' pointers, with no size term); and a parameter
read at a use that computes its count again (a signed `int` count
converted at each use, `length + 1`), where the use's assume names the
use's register and the parameter's entry value names the entry's.
Keys read: vec.h:75 (join), cJSON.c:239, :1549, :2928 and lz4.c:1669
(parameter), safe-c-core-held-narrow.c's functions; the other
cJSON.c and lz4.c keys are not read one by one. Rejected: two
`mul`s of the same factor and K taken as equal, and SizedBy read before
a known pointer value (design attorney, round 1: the first is a second
rule for a subset of the keys, the second loses `w[i]` in
`own_bytes_first`); result arms of its own for the held size (round 2:
the narrow's existing result is the same value). Census against
df44027's run (tmp.4vBs25EyCX → tmp.pFQxmk3per): 156 lost keys gone (per TU: subscript 97, bounds-check
36, to-indexable 22, member 1; cJSON.c:239, :1549, :2928, :2969,
:3010, :3058 in 19 TUs each, vec.h:75 in 17, 13 lz4.c sites, parson.c,
jsmn.h, puff.c), 0 new lost, 0 new gained, unproven 17; lost keys in
accepted programs 275 → 262. safe-c-core-bounds-check.c's pinned lost
keys at `fill_nullable` and `pass_ints_or_null` are proven now.

Call rows (design 10, 2026-12-17): a `call` carries a row, what it
writes besides the callee's own state: `Any`, every call until now, or
`Errno`, printed `writes errno library-fact` (with ` separate-region`
under link 3b, ownership on, where it erases no place), which the
lowering gives
a direct call of the library's `free` (design 11: of every function
`safeCLibcWrites` calls `Nothing`). An `Errno` call clears ZeroWithin
and keeps every frame slot and every field place but one whose base
has no known bounds wider than an `int` (trusted link 6, the call row;
link 3a). Lean `step_call_frame`: a call of a function with no body
that writes only W keeps every register but its result and every cell
outside W. This is option 1 of the CBPV exploration (user, 2026-12-17:
"option 1 is agreed per your recommendation"); `_Take` lowers to a
load and two stores, so it needs no row. Rejected (surface comparison
of 2026-12-17 under Decisions): erasing every place that fits in an
`int` (misses pool.h's `uint32_t` fields, 20 keys), and the old
prover's `*p`/`p->f` rule (unsound, with ownership off, for a struct
cast from `__error()`); before the comparison, erasing by offset
(`Offset + size <= sizeof(int)`: a base term before errno with a
larger offset reaches it). Cut after the comparison (design attorney,
2026-12-17): keeping a place wider than an `int` whatever its base (it
kept `*w` for `long *w = (long *)__error()`), and reading an or-null
base's bounds; with both cut the census is unchanged (tmp.rJO1kKCVC6 →
tmp.RkNN5EQChh, equal key sets). Census against 9261733's run
(tmp.pFQxmk3per → tmp.rJO1kKCVC6): 52 lost keys gone (inv-write 50,
subscript 2: vec.h:67 17 times in 10 programs, text.h:157 10 times,
pool.c:6 and vec.h:128 in 2 each, nine pool programs in attack4 in 2
each, three lit programs), 0 new lost, 0 new gained, unproven 17; lost
keys in accepted programs 262 → 238. It equals a throwaway that keeps
every field place across `free` (tmp.xeb2Ao5pAH). "0 new gained" is
the census's: the design attorney's probes show keys the row gains,
each in a program another check rejects or with its place outside the
row under links 3a and 6 (y5, y7, m5, m15). Open: a field of a 4-byte
struct reached through a parameter (`struct one { unsigned used; }`,
`p->used`) is erased across `free`, a lost key in a correct program
the old prover proves; the base's bounds are one `int`, as errno's
are. Not in the census; it gets a fix before cut-over. Closed
2026-12-19 with ownership on by link 3b (lit
safe-c-core-errno-region.c `freed_kept`); with ownership off the place
is still erased.

Scaled factors and library rows (design 11, 2026-12-18): `r = mul x,
k` with a constant `k >= 1` on either side, `x` at least 0 and `hi(x)
* k` within r's type adds `x - r <= 0` (Lean `op_mul_scaled_ge`,
either operand order), so vec.h's `v->len <= v->len * 2 + 8` holds
under its `v->len <= SIZE_MAX / 32 / sizeof(T)` guard. And every
function the old prover's list calls `Nothing` gets free's row
(trusted link 6), so a field read before such a call is the same term
after it; the lowering asks `safeCLibcWrites`, the old prover's
`libcWrites` exported from SemaSafeCBounds.h as `safeCLibraryPost` is,
so one definition serves both. A row for `free`, `calloc` and `malloc`
alone reaches the same census keys (tmp.YjpKfLOS8r; all 35 names,
tmp.o5s9bmA6XU, are equal), but loses a field across `abs`, `memcmp`
and the other functions of the list in correct programs the old prover
proves (one probe per function with ownership on; lit `across_abs`).
Lit `left_factor` pins the constant on the left and `negative_factor`
the sign guard: a build without both loses the first and proves the
second's out-of-bounds `a[n + 5]`. `aligned_alloc` has no ownership
contract, so no checked program reaches its row. `realloc` is not in
the list and gets no row. Census against f817c3b's run (tmp.RkNN5EQChh
→ tmp.QfqKo5OrI5, the shared definition; equal key sets to
tmp.YjpKfLOS8r, tmp.o5s9bmA6XU and tmp.iFrTJ9mEQh): 20 lost lines gone
in each mode, 13 distinct program and site keys (vec.h:62's memcpy 17
times in 10 programs, once per instantiation,
safe-c-static-bounds-accept.c:217, safe-c-void-over-pointers.c:28,
b9_mr31.c:9), 0 new lost, lost keys in accepted programs 238 → 225; 4
gained keys new (`h[h[0].n-1]` in b12_ix3.c and b12_ix4.c, rejected
programs: `h[0].n = 1` is kept across `calloc(3, 4)`, which cannot
write h's block) and 6 gone (`h[0].f[2]` in six b13_ix6 programs, all
rejected, now agreeing with the old prover). Gained in probes, correct
programs the old prover rejects: `bigger[len]` and `v->len = len`
after `cap = len * 2 + 8` (design attorney's k5-k7), each a
consequence of `op_mul_scaled_ge` and the row. Open: vec.h:68 stays
lost, as `memcpy(bigger, v->p, ...)` erases `v->len`, and a row for it
needs to know that a place whose base predates `bigger`'s allocation
is not in `bigger`'s block; and `r = x * 2; a[r - x]` under `x <= 3`
is lost in a correct program (the rule gives `x <= r`, not `r - x <=
3`).

Sums and differing edges (design 12, 2026-12-18): `r = add x, y` with
both operands registers, whose least and greatest sums (from lo and hi
in the state) stay within r's type, adds `r - x` within y's bounds and
`r - y` within x's (Lean `op_add_exact`: such an `add` does not wrap),
so text.h's `t->len <= need` holds for `need = t->len + n`. And on the
`ne` edge of an integral comparison, an order between the operands
that the state already proves becomes strict (Lean `ne_le_lt`), so `n
!= 0` with n unsigned is `n >= 1` and vec.h's `v->p[v->len - 1]` after
`v->len == 0` is proven; a pointer comparison gets no such fact. Lit
safe-c-core-sum.c and safe-c-core-ne-edge.c: a build without the `ne`
rule loses `last` and `below`; one without the sum's wrap guard proves
`may_wrap`'s out-of-bounds `a[x]`; one without the two upper bounds
loses `sum_below` and `sum_below_right`, and one without any loses
`sum_right` (each an accepted program the old prover proves; design
attorney's p_a, p_c, p_d). Census against design 11's run
(tmp.QfqKo5OrI5 → tmp.xAJfcdqWFx, the sum rule; → tmp.UJk9u6k2yc,
both): 12 lost lines gone (text.h:152 10 times,
safe-c-static-bounds-accept.c:288, lz4.c:1525), then 86 (vec.h:102 17
times and :103 16, ini.c:131 17, parson.c, puff.c, stb_image.h and lit
programs), 0 new lost, census gained keys unchanged; lost lines in
accepted programs 225 → 218 → 186. Open: text.h:56, :165, :166 and
:187-189 need, by reading, a fact over three terms (`from + n <=
s.len` from `n <= s.len - from`), which a difference bound cannot
hold; text.h:158 is vec.h:68's memcpy; heatshrink_decoder.c:314:33
`hsd->buffers[hsd->input_index++]`; and a loop `for (i = 0; i != n;
i++) a[i]` (by reading, its `ne` edge proves `i < n` only where `i <=
n` is kept around the loop). Gained in probes, true facts in programs
the old prover rejects: `c.p[0]` after `n == 0` returns (w8), and sums
of two operands at most SIZE_MAX / 2 (p_edge, p_edge2).

Linear facts (design 13, 2026-12-18): facts over three or more terms, as
`from + n <= len` from `n <= len - from` and `from <= len`, which a
difference bound cannot hold (text.h:56, :165, :166, :187-189: 49 lost
lines in accepted programs at cbfda01). Elements, each disposed by the
design attorney on a key or, for E2 and the search control, on a surface
comparison under Decisions: E1, an integer `add` or `sub` register of
two variable terms is stated equal, in the state, to one numbered term
per (kind, type, operand term, operand term), an operand register
entering as its own numbered term while the state holds both of its
equality facts, so equal definitions share the facts on that term; E2,
the facts on a numbered term are dropped when an operand's variable is
redefined or a join name is re-bound, transitively, as `define` already
erases every other kind of fact on a redefined variable; E3, a numbered
term is exact (no wrap) by two linear proofs that its mathematical
result lies in its type's range; E4, at `r = x + y` with a fact `y - D
<= d`, D a numbered `z - x`, the fact `r - z <= d` is stored when the
linear prover shows it (both operand orders), and design 12's sum rule
also fires where E3's two proofs show the `add` exact; E5, a linear
prover over forms with coefficients (a `mul` by a constant through
Products): constant bounds, pairing of two terms through a difference
fact, expansion of an exact numbered term into its operands, of an exact
product into its factor, and substitution of a numbered term through an
upper bound `v - W <= d` for a term of positive coefficient or a lower
bound `W - v <= d` for one of negative coefficient, called where
provesLE fails and in `within` (over the size term, or, from
2026-12-19, over the constant size of a pointer with offset terms and
no size term: heatshrink_encoder.c:637's `memmove` from `&buffer[n -
rem]` of `n + rem` bytes); E7, a pointer's offset is a list of
addend terms, started where design 12's one term starts (a variable step
from an offset exactly 0), appended by a variable step and kept by a
step exactly 0 only; it lives in the pointer register's value and no
join keeps it; E8, the range premise of a Shift (`x + c`, a conversion
being `c = 0`) is shown by E3's two linear proofs where its intervals do
not show it. Limit: one budget, 11, which an expansion, an exactness
question and a substitution each spend; the search deepens its step
limit from 1 to 11 (the search controls' surface comparison under
Decisions); a form at the limit still closes by constant bounds and
pairing. Known defect: a form with no proof costs the whole depth-11
tree, so v_double_b.c's shape with its guard removed, a program Safe C
must reject, runs past 60 s from 6 doublings on. A cap of 16384 forms
with a memo of the failed forms was measured (0.08 s at 40 doublings,
every key kept) and not built until 2026-12-19, with design 22 below
(design attorney, round 13: no requirement at a location then bounded
the check's time). Lean: `op_sub_exact`,
`op_add_exact` (E3, E8: the range as hypotheses), `op_apply_same`,
`sum_le_of_le_sub`, `op_add_ptr_twice`; `op_apply_same` assumes equal
operand values, which E2 supplies, and Lean does not model E2. Encoding:
the surface comparisons under Decisions. Prior art: Miné's symbolic
constant propagation and linearization (Astrée, arXiv cs/0703076);
octagons hold two variables only. Results, ownership on: lost lines 2040
-> 1949, gained 28222 -> 28249, each new gained line sound by bisection
to its checked operand; census time 119-121 s. Still lost: text.h:188
and :189, where the `memmove` and the `memcpy` before each, writing
through a `char` buffer, drop the fields' facts (an alias question, not
a linear one: each proves with the call removed); products whose
exactness needs a relational bound (v_scaled); a lower bound through a
subtraction (v_lower_sub), which needs a contraction step. Lit
safe-c-core-linear.c holds the keys and the negatives.

Argument rows (design 14, 2026-12-18): a direct call of the library's
`memcpy`, `memmove` or `memset` outside an `__unsafe` region gets the
row `writes args(T, ...)`: it writes only what its non-const pointer
arguments point to, as the types written there (each argument's pointee
as written, before the conversion to `void *` (`safeCAsWritten`, the old
prover's `asWritten`, now shared), and an array's element type). The
register that holds the address of a field an `_Invariant` names carries
that field's struct (`RegInfo::Invariant`, set by `fieldAddress`), and
so does the field place a load or store through it reaches. Under the
row the prover keeps such a place unless a written type may hold its
struct (`safeCMayHold`, the old prover's `mayHold`, now shared), and
erases every other field place as under `Any` (design attorney, round 1:
a field with no invariant is written through `&r->n`, q_addr.c). The old
prover's rule is `killIntStore`'s invariant path. Its list also names
three groups that get no row here. stdio's stream functions may call the
program back (funopen streams; link 6). `snprintf` may too: glibc's
`register_printf_specifier` runs a program's handler inside every
printf-family call (glibc manual 12.13, "Customizing Printf": a
registered conversion applies to any of the printf functions;
https://www.gnu.org/software/libc/manual/html_node/Customizing-Printf.html),
and such a handler can store to an invariant field within its invariant.
With ownership on, checked code cannot register one (the handler's
function pointer type has no rule, attorney's r3_printf.c), so the
handler would come from `__unsafe` code or another translation unit.
These nine keys were lost with this cause: r2_memset.c:19
and q_args10.c:36 after `snprintf`, q_args10.c:9, :12, :15, :18, :21,
:24 and q_fclose.c:6 after stdio (attorney's probes). The user settled
it on 2026-12-19: such a handler is trusted to keep the program's
invariants, as `__unsafe` code is, and the eight functions get
`_Writes` in the libc types file (lit safe-c-core-stdio-rows.c).
`strto*` needs none: Safe C accepts only a null end pointer,
and both provers reject the use after `strtol(s, NULL, 10)` (probe,
2026-12-18), so no key differs. Premise: link 6, design 14. Lean:
`step_call_frame` with W the objects the arguments point into; that a
kept invariant field is outside W is the premise, which Lean, with no
types on cells, cannot state. Two more rows, 2026-12-19. A pointer
field's place also stays under the row unless a written type is not
plain data (`Sema::isSafeCPlainData`, the predicate behind the "can
forge a pointer" check): Sema refuses a byte copy or a non-zero fill
into an object that holds pointers, a byte view of one, and keeping
one as `void *` (probes pb.c, pc.c), so `memmove` of `char` keeps a
tested `t->p` (text.h:188, lost in json.c and vec_map.c). The row
also rests on a premise Sema cannot check: `__unsafe` code never gives
checked code a pointer of a plain-data type into memory that holds
pointers (user, 2026-12-19, as Rust's safe code trusts `unsafe` code to
keep the type rules; first for a byte pointer, then for every
plain-data pointer, which C's strict-aliasing rule already asks of a
non-byte one). Without it a `char *` made by `(char *)&b->q` in `__unsafe`
lets a checked `memcpy` rewrite `b->q`, and the core proves `b->q[0]`
where the old prover does not (attorney's ux.c); design 14's invariant
fields rest on the same premise, which both provers share (uy.c). A
break shows only at run time, in a build that keeps the checks, or in
review of the `__unsafe` casts to a byte pointer. And a copy
of a struct the leaf walk refuses (it holds a union) is an unknown
call with the same row, `writes args(T)` for its type T, outside
`__unsafe`: it is copied only whole, so it reaches an invariant field
only when T may hold the field's struct (vec.h:103 in json.c, whose
element holds a tagged union); the print labels it `library-fact` as
it labels memcpy's. Siblings still writing any memory: a record
cleared or havocked by an unknown call (a bit-field), and a bit-field
store. Census against f6d2f52 (tmp.sSw2G9BtpF ->
tmp.xzwud7Vibc, memcpy and memmove): 39 lost inv-write keys gone
(vec.h:68 x17, text.h:158 x10, :189 x10,
safe-c-static-bounds-accept.c:294 and :313), none new, gained keys
unchanged; lost lines in accepted programs 150 -> 123. Still lost:
text.h:188 x7, whose `t->p` is not an invariant field and is tested
non-null before the memmove (the nullability gap). One gained key is
false: q_union.c:11 (attorney), a union holding an invariant struct,
written through its byte member; `invariant-union` rejects that program,
so it never runs, and the gained key breaks no premise of an accepted
program. A whole-struct copy or clear (`copyLeaves`, `storeZero`,
through `leafAddress`) marks no leaf, so a field load after it reaches
another place than the copy's store and does not read the stored value:
`struct ring s = {0}; *r = s; a[r->pos]`, proven with no marks (the
place keys of f6d2f52), is unproven. The split loses only (a store
erases every overlapping place, whatever its mark), and each sampled key
it loses (seven, attorney's round 3) is in a program the old prover
rejects; the census key sets with and without a leaf mark are equal
(design attorney, round 3: the leaf mark OVER-CITED, cut). Lit
safe-c-core-call-args.c holds the keys (`cleared` for memset) and the
negatives (a field written by address, a whole struct, a nested struct,
an array of structs, a byte view in `__unsafe` code).

Rows from `_Writes` (design 18, 2026-12-19): the argument row comes
from the callee's contract instead of a list of names. A direct call,
outside an `__unsafe` region, of a function a C library declares
(`isWrittenByLibrary`: a system header or a types file) whose
postcondition holds `_Writes` or `_WritesZero` gets `writes args(T,
...)` over the arguments those name, T as design 14 reads them; the
first declaration, whose type carries the contract, must be a library's
too. Sema refuses a `_Writes` anywhere but as a conjunct of `_Post` and
naming anything but a parameter. The list of `memcpy`, `memmove` and
`memset` moved to the libc types file (`string.h`: `_Writes(d)` on the
first two, `_Writes(b)` on `memset`). A library's `_Writes` is trusted
as its `_Pre` and `_Post` are (link 6), and a Safe C library included
with `-isystem` is trusted the same way; the print labels the row
`library-fact`. Every other `_Writes` gives the same row too (user,
2026-12-19: the annotations and effects support all Safe C code), on a
direct call and on a call through a pointer whose type holds it,
labeled `post-after-call`: a function's `_Writes` is checked where the
function is defined (`checkWrites`), and Sema refuses a conversion of a
function, or of a `void *`, to a pointer type with another `_Writes`.
The check does not look into `__unsafe` code, in a region or in a
function marked `__unsafe`: there the `_Writes` is the author's
promise, trusted as Rust trusts an `unsafe` block to keep its
function's contract (user, 2026-12-19, option 1 of two; the other,
refusing `__unsafe` in a `_Writes` function, would bar `__unsafe` code
from any function that states its effects). A broken promise shows
only at run time, in a build that keeps the checks (pair review's
w1.c traps). The old prover trusts the same `_Writes` for terminator
facts. A declaration and a definition in two translation units are
not compared, as for every contract.
The check let `__builtin_memcpy`, `__builtin_memmove` and
`__builtin_memset` through until 2455b84, so a program's `_Writes`
could be false (design attorney's x_inv.c, x_ptr.c), and the old
prover's proof of a `_Writes()` function's caller was wrong there too
(x_nul.c: `strlen` of an 8-byte array returns 9 at run time). The old
prover keeps no field fact across a `_Writes` call, so the row gains
keys and loses none. Lit safe-c-core-call-args.c (`fill_text` and
`clear_tail` in the types header, `program_fill`, the defined
`clear_front`, and a function pointer).

Facts under a value (design 15, 2026-12-18): the old prover's guarded
facts (static-bounds.md, Guarded facts), keyed by a value instead of a
flag. E1: in the block being run, a register that holds a comparison's
value (1 where it holds, 0 where not) is mapped to the comparison
(`ComparedBy`, cleared in each run as `Pending`; a register is defined
by one instruction, so an entry needs no erase within a run), a
conversion (`Converted`) of such a register takes its entry, and an edge
that tests a value against 0 follows the map through chains (`!!`,
`_Bool`, `!f`, `__builtin_expect`), for its facts and for the loop
head's thresholds (`testedAgainstZero`, shared by `assume` and the
threshold loop). The tightening of `x != y` to `x <= y - 1` where the
facts give `x <= y` moved from the branch edge into `compare`, so the
chain gets it too. E2: `State::WhereNotZero` keeps, for a register or a
name, the facts that hold wherever its value is not 0, or none where no
state has it not 0. A store of a value with a comparison in the block
makes its set: the state with the value assumed not 0. A join gives each
name of its block the hull of its arms, an arm that sets the name to 0
giving none and an arm whose operand has a set giving the arm with that
set; a key from elsewhere that every arm has keeps the hull of its arms
with the set assumed. An edge where the value is not 0 adds its set
(`assume`, one function for edges, stores and joins). define drops a
redefined key and repeats both fact erasures on every set; widenAt
widens each set against the old one with the thresholds. E3: an equality
or inequality test gives its two orders as thresholds (`j == 7` keeps `j
<= 7`). No cap and no liveness drop (design attorney, rounds 1-4). Lean:
`Op.lt/le/eq/ne` with 0/1 results, `op_lt_ne_zero` and its siblings,
`guarded_store`, `guarded_arm`, `guarded_arm_zero`, `guarded_kept`,
`op_add_zero_ne_zero` (a conversion); these state each rule's logical
step over abstract facts, not the C++ fact arithmetic (hull, widening).
Census against 61ed711 (tmp.BiUBt169dO -> tmp.VzETPfMjBC): 126 lost keys
gone, none new (safe-c-guarded-facts-accept.c x26, its reject file's
eight flags x8, cJSON.c:1748, :1847, :1898, :1928 x19 each,
safe-c-static-bounds-accept.c:715, :721, :727, :1113 and :1266,
safe-c-static-bounds-reject.c:1510, lz4.c x8, stb_image.h:5474 x2);
gained keys 28249 -> 28251: safe-c-guarded-facts-reject.c:162 (a ninth
flag, past the old cap) and :189 (a flag also written from a call), both
correct programs. Lost lines in accepted programs 123 -> 97. Cost: the
non-corpus TUs checked in 75.9 s against 48.7 s at 61ed711 (inflate.c
14.1 s against 5.7 s, lz4.c 14.3 s against 7.5 s); timed per step, the
join took 5.4 of inflate.c's 7.4 added seconds, copying each arm's whole
state, every set included, once per key. Under C10: a join's set keeps
only the facts its bounds do not give (`impliedBy`, Lean
`guarded_given`), and its key stays, so a key with no entry still means
no set; `assume` takes the sets apart from the state, so the store and
the join copy only the bounds. User CPU, inflate.c and lz4.c, measured
by the design attorney: 12.54 and 13.19 s pushed, 7.91 and 9.72 s with
both, 9.96 and 11.17 s with the copies cut alone; with the join's
filter, cutting the copies saves 0.24 s on inflate.c and 0.25 s on
stb_image.c. Non-corpus wall time 62.1 s against 78.0 s pushed in one
run (with the store filter below). Census tmp.yoPp1rhoUN has the same
keys, and 7813 fuzz and lit files give the same output. A store keeps
its full set: filtering it there saved nothing measured, since the next
join filters it. Two cheaper joins lost keys and were dropped: a carried
key's set joined per fact (lost s1955.c's `p[a]`: it skips the join's
names and keeps an arm whose facts contradict the set) and a key carried
over any arm (lost safe-c-loop-invariant-reject.c:180 and lwrb.c:837).
widenAt widens a set only against the old set, so a fact the old bounds
gave is dropped from the new set (1 fact on inflate.c, 2 on lz4.c, no
key). Lit
safe-c-core-compare-value.c, -flag-sets.c and -eq-threshold.c hold the
keys and the negatives (an operand written between the test and the
branch, a fact from the previous iteration, a flag set on the other
branch). The erase of a redefined key keeps no key (its mutant passes
every test): a key the loop defines is absent on the loop head's entry
arm, so the head drops it; kept with define's other per-register
erasures (NotZero, ZeroWithin, SizedBy).

Not planned: the prover writing its facts per block and a checker that
checks them against layer 2 (option B of the soundness map). The user
approved option A; D1 keeps the logic able to host the checker.

## Slices

Slice 1, the fragment: slots, globals, registers, `op`, `narrow`,
`load`, `store`, `slot`, `global`, `havoc`, `call`, `assume`, `check`,
`br`, `cond_br`, `ret`; a call's contract over its arguments and
result, checked before it and assumed after it; the allocator; the
escape set, as a certificate (the registers that may hold an address
derived from each slot, and the escaped slots) whose closure under
each instruction is checked. Cut from slice 1, none needed by its
holes, its accepted program or the allocator: memory is one cell per
address holding one width of integer or a pointer, so a narrower store
comes with bytes in a later slice; each function's frame is at a fixed
address and the call graph has no cycle (a premise), so trusted link 3
does not arise until recursion comes. In slice 1 every `assume` is
trusted: a false one ends the run in its own outcome, which the main
theorem allows; the theorem's trust is that list of `assume`
statements and the premises of link 5a; `_Pre` and `_Post` are not
`assume`s in the Lean model, since the call rule reads them.

Built 2026-12-16: safe-c-lean/SafeC/BoundsCore.lean (the core, its
semantics, the escape certificate, the judgment with 8 switches, the
premises), BoundsCoreSound.lean (`bounds_sound`, `rejected`),
BoundsCoreHoles.lean (one `need_*` per switch), BoundsCoreAlloc.lean
(the allocator and a client, accepted, with `bounds_sound` applied).
Two findings from the proof:
- `slot r s` with `s` past the frame's slots gave a pointer into a real
  slot that the certificate did not derive from it; Lean derived
  `False` from the theorem on such a program. The `slot` rule now needs
  `s < nslots`; the lowering only emits slots it declares.
- Slice 1 has no types: no fact can say that a global holds an integer,
  so the allocator cannot subtract the `room` it loads (a loaded pointer
  makes the `op` UB). The proven allocator counts down to `room` by
  comparisons. A typed-memory premise or a global invariant, in the
  slice of trusted link 4, would allow the direct form.
- The escape switch's two holes work differently: the call half
  (`need_escapeAsked`) keeps a fact through `Agree`; the store half
  (`need_escapeAsked_store`) works because the relaxed `Fence` is false
  once a pointer to the slot is stored, so every later premise holds
  vacuously. It shows the switch is needed, but the relaxed rules then
  accept more than the prover's fault did. `keepX`
  (BoundsCoreKeep.lean) shows the full rules keep a fact on a slot that
  does not escape across a call.

Later slices, the rest of option A (bounds-memory-model.md, Scope):
the other annotation rules (a loop invariant, a count annotation);
struct invariant rules 1-5; the C library lists
(static-bounds.md:494-498); a store that writes only pointers keeps
integer facts (static-bounds.md:500-502), under trusted link 4; a fresh
allocation and `_Take`/`_Set` (:512-519); `free`; with build step 4,
the flag form.

## Faults

Switches and holes, one per rule (bounds-memory-model.md:55-61,
:125-129), split by the causes the soundness map's section 5 gives.
Terminator facts are predicates like any other, so the two string
faults fall under the same rules. The prover's two causes for the
first row (a pointer write kept the paths through that pointer; a
store to a slot kept the facts read through a pointer that reaches it)
are one rule over predicates: each was a footprint that left out cells
the fact reads. Five rules have a switch and no
fault, as Bounds.lean's `accessProved`, `loopStable`, `noWrap`,
`callProvesPre` and `bodyProvesPost` (Bounds.lean:117-128):

| Rule | Faults |
|---|---|
| a store drops every fact whose footprint meets the cells it writes | fact_on_star_q_outlives_q_increment, deref_after_redeclaration, local_redeclared, deref_after_literal, deref_after_struct_assignment |
| a call or a store through a pointer may write the escaped slots (the escape set is asked) | field_of_array_after_call, field_of_array_after_store |
| a call writes the memory a pointer may reach, whether or not it has a body (an atomic store is a call with no body) | read_after_atomic_store, step_after_atomic_store |
| a `check` is proven from the facts | none |
| an edge proves its target's predicate, the edge back into a loop included | none |
| an `op` is exact in the facts only where they show it does not wrap | none |
| a call checks the callee's `_Pre` | none |
| a body checks its `_Post` before each `ret` | none |

Lowering faults, 10: deref_after_union_redeclaration, the eight VLA
faults (three `sizeof` operands the escape walk skipped, five
expressions the CFG leaves out), volatile_pointee. Each was a syntax
form a walk or an arm missed; the core has no syntax form to miss,
since the escape set is computed over instructions. What the lowering
must get right is that it emits every evaluated operation, and every
lvalue operand of an unclassified construct, at the type
it accesses. Each gets a lit test of the lowering (step 2), not a hole.
This diverges from the soundness map's "Each fault in section 5 becomes
a rule that the proof needs, with a hole theorem": those 10 have no rule
in the core's proof to switch off.

## The C++ core against Lean's rules (2026-12-16)

Each C++ core form (SemaSafeCCore.h) beside the Lean form and `OkI`
rule (safe-c-lean/SafeC/BoundsCore.lean) that covers it; updated
for Lean slice 2 (bounds, the other comparisons, mul). A gap is a form
the step 3 prover may use only once a Lean slice
covers it, or with the gap stated beside the verdict it gives.

| C++ core | Lean | Rule | Gap |
|---|---|---|---|
| `slot` of a fixed-size slot | `slot r s` | `slot` (needs `s < nslots`) | none |
| `slot` of a computed-size slot (VLA) | none | `array_bytes`: the count tested at the declaration gives the slot's bytes with no wrap | slots have one size, fixed per function |
| `check room(p, n)` | `.check (.room p n)` | `Cond.bounds_room`, `Cond.null_room` | none |
| `global` | `global r g` | `global` | none |
| `op` add, sub, mul | `op r .add/.sub/.mul` | `op`, `opExact` (add) | one width: Lean's `wrap` has no type, signedness or size |
| `op` rem by a divisor of at least 1 | `op r .rem` (C's `%`, `Int.tmod`; a divisor of 0 is UB) | `op`, `op_rem_lt`: `r - y <= -1`, and `0 <= r <= x` where `0 <= x` | one width, as add |
| `op` and with an operand of at least 0 | `op r .band` (C's `&` of two 32-bit two's-complement integers) | `op`, `op_band_le`, `op_band_comm`: `0 <= r <= m` for each operand m with `0 <= m` | one width, as add |
| `op` div, shl, shr, or, xor | none | none | `Op.apply` gives `none` (UB) for them |
| `op` with a comparison (a 0 or 1 result) | `op r .lt/.le/.eq/.ne` | `op`, `op_lt_ne_zero` and its siblings (design 15) | one width, as add |
| `narrow` | `narrow r p n` | `narrow` | Lean's narrow passes null through and is UB outside the bounds or on another integer; the C++ prover gives an unproven narrow an unknown result instead, so the lowering's narrows of a `__single` conversion and of array decay or address-of (a base without its object) are outside the theorem where unproven |
| `load`, `store` of a scalar | `load r a`, `store a v` | `load`, `store`, `storeKeeps` | a cell holds one value: no byte size, no type |
| `havoc` of an integer | `havoc r` | `havoc` | none |
| `havoc` of a pointer | none | none | Lean's havoc gives an integer |
| `call` direct | `call r f args` | `call` | none |
| `call` indirect | none | none | Lean's callee is a constant `f` |
| `call` unknown | `call` to an `ext` callee with `pre` true | `call` with `Described` | the lvalue operands it escapes are the call's arguments |
| `assume` / `check` lt, le, eq, ne; gt and ge with operands swapped | `.lt`, `.le`, `.eq`, `.ne` | `assume`, `check` | none |
| `assume` / `check` `bounds(p, n)` | `.bounds p n` | `assume`, `check` | none (BoundsCoreCheck.lean: an accepted `check bounds` after a `narrow`, and its one-past form rejected) |
| `assume bounds_or_null(p, n)` | `.boundsOrNull p n` | `assume`; `Cond.boundsOrNull_ne` gives `.bounds p n` where `p` is not `.int 0` | `check bounds_or_null` is never proven; the non-null fact is the `ne` edge of a `cond_br` of the guard term against 0 |
| `assume le_or_null(p) a, b` | `.leOrNull p a b` | `assume`; `Cond.leOrNull_ne` gives `.le a b` where `p` is not `.int 0` | the prover records it under p's term and assumes it where NotZero holds that term or one of its guards; `check le_or_null` is never emitted |
| `narrow` of a null-or-bounds source | `narrow r p n` of `.int 0` gives `.int 0` | `narrow` | the result is null-or-bounds under the source's guards and its own term; its bounds are read only where one of them is shown non-null |
| `narrow` to a term's held size | `narrow r p n` with `.boundsOrNull p n` | `step_narrow_boundsOrNull` | the held size is SizedBy's record of an earlier `assume bounds_or_null(p, n)`, kept until p's term or n is redefined |
| `call` with a row | `call r f args` with `.ext impl`, `impl` writing only W | `step_call_frame` | W for `writes errno`: p's block, the allocator's state, errno; that a kept place is outside W is trusted link 3a, link 3b (errno's region, ownership on) and link 6's call row; W for `writes args(T)`: the objects the arguments `_Writes` and `_WritesZero` name point into, as T; that a kept invariant field is outside W is link 6, design 14, and that the callee writes only W is link 6 for a library's `_Writes`, `checkWrites` for a program's (design 18) |
| `assume terminated_or_neg(p, r)` after `snprintf` | `.terminatedOrNeg p r` | `assume`; `Cond.terminatedOrNeg_nonneg` gives `.terminated p` where `0 <= r`; `Cond.terminatedOrNeg_frame` keeps it where p, r and p's window are unchanged | the prover records it under p's slot and keeps it across a store or call it shows writes no byte of the slot; that no other pointer reaches the slot is link 6, design 20 (BoundsCoreTerminated.lean: `snprintfQ_ok` with the test of r, `snprintfQ_unguarded_rejected` without) |
| `store` of a constant 0 into a local array, its bounds proven | `store a (.lit 0)`, then `.terminatedOrNeg p (.lit 0)` for p at the array's start | `Cond.terminatedOrNeg_store_zero`; `terminatedOrNeg_nonneg` with `0 <= 0` gives `.terminated p` | the prover records `Stored` under the slot; a store into the slot, `writes(any)`, and a typed `_Writes` row erase it, design 21; since design 31 the record is the 0's offset, and only a store that may reach that offset erases it |
| `mul` by a constant `k >= 1` | `x - r <= 0` for `x >= 0` without wrap | `op_mul_scaled_ge` | the lo/hi bounds read from the state |
| `add` of two registers | `r - x` within y's bounds, `r - y` within x's, without wrap | `op_add_exact` | the lo/hi bounds read from the state |
| `ne` edge of an integral `cond_br` | `x - y <= -1` where `x - y <= 0` holds | `ne_le_lt` | the edge's `x ≠ y` is `Cond.ne` under `run`'s `cond_br` (BoundsCore.lean:131, :242); no lemma joins the edge to `ne_le_lt` |
| `ne` edge of a `cond_br` of a register against 0, pointer or integer | `Cond.ne r (.lit 0)`: `toInt ≠ 0` for both | `run`'s `cond_br`; `check` of `.ne r 0` | NotZero holds r, and r's conversion source where the facts show the two equal; a `check ne r, 0` is proven from NotZero. Before, an integer whose range holds 0 (a signed `char`) kept no fact |
| `br`, `cond_br`, `ret` | `br`, `condBr`, `ret` | `OkT` | none |
| `_Pre` at entry, `_Post` at `ret` and after a call | `Fn.pre`, `Fn.post` | `FnOk`, `OkT .ret`, `call` | none |

An `assume` is sound only through its source's premise, outside the
Lean rule (`assume` there is "trust": the state is dropped if the
condition is false):
- type-range: Sema's ban on punning writes (above);
- count annotation: every store to a count or a counted pointer keeps
  the pair consistent (-fbounds-safety's assignment checks), and no
  object holds more than 2^61 bytes (increment 3's count range);
- precondition at entry: `FnOk`'s entry premise;
- postcondition after a call: the `call` rule's `post`;
- struct invariant: Sema's invariant rules (above);
- loop invariant: the loop's `_Invariant` check on entry and on the back
  edge (not in slice 1);
- library fact: `Described`, through the types files; and, after a
  call of a library allocator with `alloc_size(n, m)` and m a
  positive constant, `le_or_null(r) n, 2^61 / m`: C returns null when
  the product does not fit, so a result that is not null holds n * m
  bytes, and no object holds more than 2^61 (the old prover's
  `allocProduct`; sort.c:96-100, map.h:79, :81 lost without it, since
  the product in `size_t` may wrap);
- unsafe: none (trust by the programmer's `__unsafe`).

A `term-step` check (`*p != 0` before `p++` on a `__terminated_by`
pointer) reads no assume; it is sound only while a terminator stays at
or past p, the premise that every store through such a pointer leaves
one there (the `term-assign` check). A byte stored and read back
(`*p = 0x41; p++`) proves the step from the stored value; the store
itself is the `term-assign` check's.

## Trusted links

1. The lowering, from the CFG and the AST to the core.
2. The C++ core and its escape set (step 3) match the Lean definitions.
3. No access through a pointer into a popped frame: frames reuse
   addresses, so a fact on a slot kept across an unknown write needs
   it. It is a premise of the main theorem; Safe C's ownership rules
   are meant to keep it. Measured 2026-12-16 with build.noindex at
   9b42054: the `-fsafe-c` driver passes `-mllvm -safe-c-ownership=true`,
   and the ownership rules then reject every form probed that stores a
   pointer parameter where it outlives the frame (a global, a
   `_Thread_local`, a struct field, an out parameter). With
   `-safe-c-ownership=false`, the mode of `-cc1` lit tests and of
   ports/census.sh, Safe C accepts `static void keep(int *p) { g = p; }`
   called as `keep(&i)`; a later frame at the same addresses keeps
   `0 <= i < 4` on its own `i` across `*g = 1000000`, the check on
   `a[i]` is removed, and `a[i]` reads out of bounds (SIGSEGV at -O0;
   safe-c-notes/probe-keep-param-dangling.c, run with `-cc1 -fsafe-c
   -fbounds-safety -fnullability-safety -fnullability-default=nonnull
   -include safec.h -I clang/lib/Headers`). So this premise holds only with ownership on: a
   static-bounds verdict from a build with ownership off is not sound.
3a. No access through a pointer into a block passed to `free`: the
   allocator reuses and writes a freed block (C3), so a fact on a place
   kept across a `call ... writes errno` needs it, as link 3's facts
   kept across an unknown write need theirs. It is a premise of the
   main theorem; Safe C's ownership rules are meant to keep it.
   Sampled 2026-12-17 (safe-c-notes/probe-free-row-dangling.c, run
   with `clang -fsafe-c -fsyntax-only -mllvm -safe-c-ownership=true`
   and `=false`): with ownership on, a read through an alias of a
   freed pointer ("'q' is read after it was freed"), a callee given an
   owner and an alias of its block ("'n' is passed to 'free_owner'
   after it was passed"), and a callee given a struct and a pointer
   into the block it frees ("two arguments of 'drop' reach the same
   owner") are rejected; with ownership off all three are accepted.
   The design attorney's probes add a use of a struct after its block
   is freed and a use after `_Take`, both rejected with ownership on.
   Samples, not a class proof; like link 3, the premise holds only
   with ownership on.
3b. errno is a region of its own: checked code holds no pointer into
   errno, and `__unsafe` code hands it none (user, 2026-12-19, "Yes",
   to errno writes modelled as an effect on a separate region). With
   ownership on Sema refuses to keep errno's address ("the address of
   a '_Thread_local' variable is not kept"; probes r128/ev.c, ev2.c)
   and to pass it to a call ("errno's address is not passed",
   SafeCOwnership.cpp `call`; pair round 130's p1.c, a callee's `*p`
   kept across `fopen` while `p` pointed into errno, trapped natively).
   `memcpy`, `memmove` and `memset` are not calls in CIR and take
   errno's address; they keep no pointer into it. The lowering states
   the premise in the row, `call ... writes errno library-fact
   separate-region`, which erases no place the prover keeps; with
   ownership off Sema accepts `&errno` and `(struct word *)__error()`,
   the row has no `separate-region`, and design 10's rule stays. The
   errno functions are `__error`, `__errno_location` and `___errno`
   (SafeCTypes.cpp `errnoFunction`); a platform whose errno is another
   function or a variable is outside the premise.
4. Sema's punning ban: no integer load reads the bytes of a stored
   pointer, and no pointer store overlaps bytes an integer fact reads.
   It is a premise of the theorem for the rule of static-bounds.md:500-502
   in its later slice.
5. The prover's facts satisfy layer 2.
5a. Premises of slice 1's main theorem besides link 3: the frames and
   the globals are disjoint (`Layout`); a run starts with pointers only
   into the globals (`InitClean`); each function with no body meets its
   `_Post` and writes only what its arguments and the globals reach
   (`Described`), modelled as one deterministic `impl` per function,
   so an external function with hidden state is not modelled; the call
   graph has no cycle (`NoRec`). The theorem is partial correctness: a
   run that runs out of fuel is allowed.
6. Each `assume` with no `check` that proves it: library facts,
   `__unsafe`, `_Post` of a function with no body (the semantics keeps
   only the runs that meet it; an indirect call's target is such a
   function in the model, and the contract-identity rule is the reason
   in C), `_Pre` at entry of a function a caller outside the core calls,
   and `single`: a `T *__single` parameter, call result, loaded field,
   array element or pointee its declaration makes non-null points at a
   whole T, and any other is null or does (`bounds_or_null`). And
   `string-literal`: a string literal's last byte is 0 (C11 6.4.5p6);
   the fact lasts until the next store or call. Safe C's
   nullability errors keep a null argument, return or store out, and
   its conversion rules keep a `__single` pointer null or at a whole T;
   a caller, callee or store outside the core or in `__unsafe`, and
   zeroed or uninitialised memory read as a non-null pointer (a struct
   field, an element of `T *_Nonnull a[2] = {0}`, calloc'd memory, an
   uninitialised local), are trusted (review round 74: the nullability
   analysis checks none of these). And `string-length`: `length p`
   is C's strlen of the string at p, `__null_terminated_to_indexable(p)`
   has the bounds [p, p + strlen(p)), a string's length is less
   than 2^61, the largest object, and the argument of a `strlen` call
   is a pointer inside its bounds (`assume bounds(p, 0)`): strlen's
   parameter is `_Nonnull`, Safe C's nullability errors keep a null
   argument out, and p's bounds reach its terminator, as below. The
   conversion's operand is non-null the same way: the conversion
   reports an operand that may be null as a dereference. For both, and
   for `*p`, an explicit cast to `_Nonnull` is trusted as well. Until
   design 26 so was the analysis's fact that a tested member path
   (`n->name`) or `*pp` stays non-null across an unknown call and a
   store through an alias (review round 90: `if (!n->name) return;
   wr(n);` then the conversion of `n->name`, with `wr` storing null,
   had no error and faulted in strlen; cJSON.c:1660 has this shape);
   in Safe C the analysis now drops such a fact where the call or the
   store may write it, and what it keeps rests on the call's `_Writes`
   (link 6's call row), on design 14's plain-data premise and on design
   27's typed write premise. A null operand
   there faults in the conversion's own read, before any access the
   length proves runs. Lean's `strLen` reads only the cells
   inside p's bounds and is 0 when they hold no 0, so it is C's strlen
   only when p's Lean bounds reach its terminator: the link trusts
   that they do (the `single` assume gives a lower bound on them, not
   their end). Where they stop short, Lean's length is not C's strlen
   and `assume bounds` still holds, so the Lean run says nothing about
   the C run.
   The list of such
   `assume`s in a function is its trust inventory.
   And a call's row (design 10): `call free(p) writes errno` says
   free writes only p's block, the allocator's own state and errno;
   free may set errno (Gnulib: Mac OS X; glibc before 2.33). Design 11
   gives the row to every function `safeCLibcWrites` (SemaSafeCBounds.h,
   the old prover's list, now shared) calls `Nothing`: each reads,
   allocates or frees, and calls no code of the program's (not stdio:
   funopen streams call the program back), on glibc, musl, picolibc and
   Apple's libc. `malloc`, `calloc` and `aligned_alloc` write only the
   block they return, disjoint from every object live before the call
   (N1570 7.22.3p1), the allocator's state and errno; `fopen` writes
   the `FILE` it returns, which lies in the library's state, and errno;
   `rename` and `remove` write files and errno; the rest write at most
   errno. The
   prover keeps every frame slot, and every field place but one whose
   base has no known bounds wider than an `int`. p's block is never
   read again (link 3a). The allocator's state is outside each block
   it hands out (N1570 7.22.3p1: "a pointer to an object disjoint from
   any other object"), so no place read in bounds of a program object
   is in it. macOS's `malloc_default_zone()` hands checked code the
   allocator's zone; with ownership on that program stops at an
   unimplemented CIR lowering (block pointers), not at an ownership
   rule, and with ownership off the core keeps no fact on `z->version`
   across `free` (design attorney's mz.c, 2026-12-18), so the route is
   open, not fenced. Checked code reaches errno's bytes through an errno
   function's result (`safec::errnoFunction`), a pointer whose bounds
   are one `int`, and the prover keeps no place through such a base;
   a place read in bounds of a wider base is not errno, but for one
   trusted route. On macOS errno lies inside the thread's `pthread`
   struct, in its `__opaque` bytes, and a fact on
   `(&t->__opaque[156])[0]` is kept across `free` through the array's
   8176-byte bounds (safe-c-notes/probe-free-row-pthread.c: `pick` is
   a gained key, over errno's byte). Checked code gets a `pthread_t`
   only from an `__unsafe` function: `pthread_self` has no ownership
   contract, so `checked_caller` is rejected (with `pick` returning
   `c[0]`, which hides no ownership error behind a bounds error), and
   `unsafe_caller` passes the result of an `__unsafe` wrapper, trusted
   as every `__unsafe` result is. So the premise is that no fact is
   held on libc's private thread state reached through an `__unsafe`
   result. Samples, not a class proof (design attorney's p5, p12 and
   p13, 2026-12-17).

   And design 14's row: `call memcpy(d, s, n) writes args(T)`, and
   that of any C library function whose `_Writes` names its arguments
   (design 18), or of any function whose `_Writes` the body check
   passed, says the call writes only what those arguments point to, as
   the types T written there.
   The prover keeps a field place an `_Invariant` names unless a T may
   hold the field's struct. The premise is Safe C's rule for invariant
   fields (static-bounds.md:293-308, :506-508): the field's address is
   refused (`invariant-address`), a struct with an invariant is in no
   union (`invariant-union`), a byte view of it is refused (the cast
   "can treat memory as the wrong type", the `void *` rule), and it is
   copied or cleared only whole; so a write of a type that does not hold
   the struct does not reach the field. An `__unsafe` function can
   return a byte view of such a struct to checked code, which may then
   pass it to `memcpy` (design attorney's q_unsafe6.c, 2026-12-18):
   trusted, as every `__unsafe` result is; the old prover keeps the
   field there too. A call inside an `__unsafe` region gets no row.
   stdio's `fclose`, `fflush`, `fread`, `fputc`, `putc`, `fputs`,
   `fwrite` and `snprintf` get the row from their `_Writes` in the libc
   types file: a handler the library runs inside one (funopen; glibc's
   printf handlers), registered through code outside ownership-checked
   Safe C, is trusted to keep the program's invariants (user,
   2026-12-19). Samples, not a class proof (design
   attorney's q_addr.c, q_whole.c, q_nested2.c, q_arr.c, q_union.c,
   q_unsafe3.c, r2_memset.c, 2026-12-18).

   And design 20's `terminated_or_neg(p, r) library-fact` after
   `snprintf` into a local char array with a constant size from 1 to
   the array's: the array holds a 0 unless the result r is below 0
   (C11 7.21.6.5p2-3). The prover keeps the fact across every call and
   store that writes no byte of the array, on the premise that no
   pointer to the array exists outside the registers derived from its
   slot. The lowering emits the assume only when every evaluated use
   of the array is an argument of a direct call of a C library
   function, at a parameter its `_Writes` names where the result holds
   no pointer, or, converted to a terminated pointer, at a parameter
   whose pointee is const where the result is no pointer to plain data
   or an incomplete type, and where no parameter of the function is a
   pointer to a writable type that may hold a pointer (`strtol`'s `end`,
   a stream, an incomplete struct).
   The function holds no variably modified type: a size expression in
   one is evaluated and no AST child holds it (`va_arg`, a cast). The
   premise trusts that such a function keeps no pointer to that
   argument past the call (`pthread_setspecific` takes `const void *`
   and keeps it: the walk refuses a direct const argument, and a
   conversion to a terminated pointer goes only to string
   parameters). A types file that declares a function with a const
   string parameter and a result that holds a writable pointer into
   that string breaks the premise, and the walk cannot tell it from
   `fopen`'s `FILE *` (design attorney's q1f.c, 2026-12-19): trusted,
   as every types file's declaration is.

## Decisions

Cut-over, 2026-12-22 (design 32). The old prover is removed; the core's
verdicts go to CodeGen (`ASTContext::SafeCBoundsVerdicts`) and give the
errors (SemaSafeCReport.cpp). A `Check` names the AST nodes its error
needs: `Atom`, the conjunct of a contract; `Element`, the initializer
value an each-element invariant was checked of; `Exit`, where a `_Post`
was checked. A failed check's `Outcome` says which side failed, set in the
last pass, so a proven check costs nothing more. Design attorney
OVER-BUILT: three bools for the failure became the one `Outcome`, and
the design had not said who reports the errors that come from no verdict
nor who checks a global's initializer (SemaSafeCReport.cpp does both). It
also charged `Exit`, which a parent lookup finds from a returned
expression; kept, since a `_Post` is also checked at `return;` and at the
end of a body, which have no such expression. The loop invariant's error
"keeps no facts on this operand" is gone: the core proves some of those
conditions, and the plain error covers the rest.

Three faults found while the tests moved over:
- An arm of `&&`, `||` or `?:` that is a call with a counted buffer never
  reached the join, which kept its first value: `a[f && rd(s, 4)]` was
  proven with `rd` returning 1000. The join was keyed by an expression the
  CFG does not list. The lowering now asserts that each arm has a value.
  The fuzz test's shape `arms` finds the fault: 7 findings in 12 programs
  before the fix, none after.
- `return f && fgets(s, n, f) != 0;` lost `_Post(return == 0 ||
  _Terminated(s))`. A call's conditional terminator now goes through a
  join: at each arm the joined value is 0, or the arm carries the
  condition for the value it holds. This is a case split on the arm taken,
  so no Lean rule is new. safe-c-core-post-terminated.c.
- `_Post(n >= 1)` on a parameter written in `__unsafe` code was not checked
  against the written value. safe-c-core-post-exit.c.

A fourth, from the review: the core assumes a failed check once it is
reported, but a failure in a system header is not reported. With
`-Wsystem-headers` such a function is analysed, so an access after a failed
`_Pre` there lost its run-time check. A failure in a system header is now
not assumed. safe-c-system-header-unproven.c.

Verdicts that changed and are accepted: a program with an unsequenced
write and read (undefined in C) is now refused in four places of
safe-c-core-unsequenced.c; a check inside a VLA's `sizeof` or `typeof`
gives its own error; some checks the old prover refused are proven.
Tests of the prover are the lit tests, `ports/bounds-fuzz.py` and
`ports/alias-fuzz.sh`. `ports/compare-census.sh OLD NEW` compares the
messages of two compilers over the tests, ports and corpus.

Surface comparison, 2026-12-17 (design 10, trigger (c): which kept
places a `call ... writes errno` erases). Candidates: S, erase a field
place no wider than an `int`; O, the old prover's rule, erase `*p`
places and keep `p->f` places (a mark the core does not carry, set at
the lowering's loads and stores); B, erase a field place no wider than
an `int` whose base has no known bounds wider than an `int`. Verdict:
B, then S, then O. O is unsound with ownership off (the `-cc1` lit
mode): Sema accepts `(struct word *)__error()` for a 4-byte struct,
and the old prover keeps `s->v` across `free` (`same_size_struct` in
safe-c-core-call-row.c pins the key the old prover proves; with
ownership on the cast is rejected, "a pointer cast has no ownership
rule", unless an `__unsafe` function makes it; SemaSafeCBounds.cpp:2535-2542 applies the
same rule after every `libcWrites` function but `Unknown`, including
the `strto*` family, which is not probed). S is sound but erases
narrow places through a wide base (pool.h's `uint32_t` fields, 20
census keys). B's condition reads bounds the prover already keeps and
whose overstatement the bounds proofs already exclude; it costs one
read of prover state in `writes` and one boundary. Its residual: an
honest 4-byte struct (`struct word *s` from a parameter) is erased as
the cast one is, and the boundaries (place size and base size at
`sizeof(int)`), the or-null base, the base with no known value and
`LengthPlace` are not each pinned by a test. After the verdict the
design attorney charged two arms of B: keeping a place wider than an
`int` whatever its base, and reading an or-null base's bounds; both
were cut with no census change (design 10 under Slices), so the place
size boundary is gone and an or-null base is erased. Later evidence
the comparison did not have: B keeps a `char` place over errno's byte
in a thread's `pthread` struct, which S erases (one byte); a
`pthread_t` reaches checked code only through an `__unsafe` result, so
B stays, with that route stated as trusted in link 6 (the session's
decision, 2026-12-18, not a second comparison).

Surface comparison, 2026-12-16 (D1 and D2 from the dispatch on
core-language.md at 40cb91f; D3 from the second, on e409781):

- D1, layers: predicates proven sound; the prover's atoms are meant to
  be an instance of them, which is not built. Over atoms only: "the soundness theorem covers
  every fact the prover may hold" is structural with predicates and
  conventional with atoms (the prover's State also holds Unit, NonTerm,
  TermPaths, Objs, Escaped, Guards, and up to 8 States per block,
  SemaSafeCBounds.cpp:207-316, :6728-6733). Over predicates only: only
  a layer with a denotation for atoms can host a checker. The verdict's
  limit: without the checker, both equals predicates only; the checker
  is not planned, so only layer 2 is built.
- D2, control: blocks and terminators. The prover's facts are per CFG
  block and per edge (SemaSafeCBounds.cpp:6965, :7127, :7207-7216), and
  C4 fixes the CFG as input; structured statements need entry at a
  label for each form and a map from CFG blocks to tree positions.
  Divergence from the cohort's structured `Stmt` and `exec`
  (Bounds.lean:37, :90) is declared here, and from `Fn.lib`'s `impl`
  (Bounds.lean:61-62): a function with no body is a set of runs that
  meet its `_Post`, since the library's code is not in the model.
- D3, locals: every local in a slot, with one escape set over slots
  computed over the core. The surface comparison judged it again on
  e409781 (2026-12-16) against lowering every local to a slot and
  promoting a slot whose address is used only as a `load` or `store`
  address to a register. Pick: every local in a slot, "by rule 3: B1
  and B5 are two equivalence terms that A does not have": promotion
  needs a theorem that it preserves the semantics, proved under the
  escape invariant and trusted link 3, and a C++ promotion believed to
  match the Lean one. "promotion does not buy T1 off. B must first
  prove, for the program before promotion, that nothing but a direct
  store changes a non-escaped scalar slot. That statement is A's keep
  of a scalar fact." The first comparison picked registers for
  never-addressed locals, classified in the lowering; its own flip
  condition ("settles frame pop and `end` so that T3 vanishes and wants
  the escape decision inside the Lean perimeter") fired in revision 3.
- D4, the keep rule (in slice 1 only the call rule's `Agree` is built;
  a store's rule is exact): one keep rule over may-write sets, over a
  kill rule
  for each instruction. A kill rule for each instruction must ask the
  escape answer at each site; C9 quotes that correction repeated at
  kill sites by 6c17ae2 and 9f41191 and missing at a third. The verdict
  at bounds-memory-model.md:139-153 judged the same two shapes over
  atoms.

Design attorney round 1 (40cb91f), cut in revision 2: storage end and
begin events, the unwind successor and `resume`, `switch`, `stop`, a
switch per fault (now one per rule). Round 2 (71cb436), cut in revision
3: layer 3, the checker and its build step, the back-edge test,
promotion. Round 3 (e409781), cut in revision 4: `effect` (a call to a
function with no body covers it) and its rule, merged with the call
rule. Round 4 (8909ff5), cut in revision 5: `call_indirect` and σ (an
indirect call is a `call` of a function with no body and the type's
contract), "compared" in the escape set; the punning premise moves to
the slice of the rule it serves; the call rule is split again by cause
into a call rule and a store rule. Round 5 (5014fcd, minimal), revision
6: the switches follow the map's causes; the contract rule's two
switches; one home for the contract; the contract-identity Sema rule;
each lvalue operand of an unclassified construct by address. Round 6
(86f0c64, minimal), revision 7: the switch rule as one per rule that
keeps a program from being accepted, with the cohort's three more
switches; the call rule for every call; what the contract switches
turn off; the reason for `_Pre` at entry.

Surface comparison, 2026-12-18 (design 13, triggers (a) and (c): how
the core prover names `x + y` and `x - y` over variable terms, and a
pointer offset built by more than one `add`; judged on the design
sketch at v6, by reading, with no build). Candidates: A, numbered
terms, one variable per (kind, operand term, operand term) in the name
id range with its operands kept, read through `Reads`, its facts
dropped when an operand is redefined or a join name is re-bound, and
the offset of `p + a + b` a numbered offset-sum term; B, a table from
(kind, operand terms) to the first register with that definition,
later registers reading that register's variable, a per-register
operand record, and a second offset term field in `PointerValue`.
Verdict: A, by rule 1; the raw totals do not separate them (A six
items over nine sites, B eight items over nine sites). Under A two
registers that share a term hold the same value by the term's
construction: the term has no definition site and no `Values` entry,
and its facts are per state. Under B the same holds only where the
first register's definition dominates the second, because `hi` and
`lo` read `Values` of the first register (SemaSafeCCore.cpp:3614-3616)
in a state that may never have run it, and where the table entry is
still current across sweeps; B's sketch stated neither guard, the
dominator tree is local to `dominanceHolds` (:3491), and a miss
accepts an unsafe program. B's operand record also stays set after an
operand is re-bound until the register is redefined; its two offset
fields have a junk state and a cap of two addends. A's costs: the kill
in `define` (:3804, :3807, :3821, :3826) and `isNameOf` (:3596) must
reach terms over the variable; a numbered term needs a row in the name
id space (:3598, :3602); its interval must reach the term
(:3676-3678); every two-variable add or sub register changes its term,
an equivalence the census discharges; and an offset sum must expand
with no exactness test and an add or sub only where exactness holds
(`n_ptrwrap_u.c`). The comparison's third candidate, C, A with the
offset kept as a list of addend terms in `PointerValue`, beats A on
the offset by the same rule: no variable denotes an unwrapped sum, so
no offset kind and no dispatch, and the offset costs no expansion
level; its one item is that `OffsetTerm` becomes a list, with a list
path in `within` and an append at the pointer `add`. Taken: C. The
numbered term's key also carries the op's type, which both candidates
had left out. Residual: no state names a term over a re-bound operand
(laws); the census and the linear prover against the old prover's
proveLin on the 49 lines (equivalences); the wrap edges, the budget
and the fuel (boundaries). Commuted operands do not share a term: the
key keeps the operand order, and the linear prover's expansion meets
both orders.

Surface comparison, 2026-12-18 (design 13, trigger (c): how a register
reaches its numbered term, the earlier winner A against A′; by
reading, with no build). Candidates: A, an integer `add` or `sub`
register of two variable terms reads as its numbered term through
`Reads`; A′, the same numbered term and table, but the register keeps
its own variable and the prover adds `r - N <= 0` and `N - r <= 0` to
the state after the definition, so facts pass between the register,
the term and any other register with that definition through the
store's closure. Verdict: A′, by ledger totals (A′ six items, A
eleven); rule 1 splits, since A′ makes "a numbered term is held only
in Bounds" structural and A makes "one definition, one set of facts"
structural. Under A′ `term()` never returns a numbered term
(SemaSafeCCore.cpp:3639-3644), so E2's kill reaches Bounds only
(:3821, :4560, :4571) and not Guarded, SizedBy or Cells at `define`
and `join`; the register's interval, `narrowDefinition` (:4337) and
the sum rule (:4060) are untouched; the interval reaches the term
because `le` seeds the register (:3728) and `addBound` composes it.
A′'s costs: sharing is two facts in the state and not an identity, so
two arms that store registers of one definition get a join name that
equals the term only through the hull; as first stated a nested
definition keys on the intermediate register, so `(old - n) + wn`
through two registers gives two terms, and the linear prover needs one
more substitution for each register operand inside an expanded term;
the linear prover must go from a register to its term through the two
facts; the bind can contradict the state and must reset it; up to six
facts per defined register against two. Shared by both: `define`'s
kill of Bounds facts sits behind `Tracked` (:3818), so the kill of a
term over an operand that holds no fact must sit outside that gate.
Taken (after an addendum on those two findings): A′ with operand
normalization, where a key takes an operand register's numbered term
when the state holds the register's two equality facts, else the
register's variable; one per-register field holds that term, reset at
`define`; the kill is then transitive, as under A. Totals: A′ six
items, A ten. A form whose own term is an add or sub register reaches
its term by the linear prover's bound substitution through the stored
`r - N <= 0` (design attorney, round 9). Residual: every fact on a
register has its mirror on the term while both facts are present, no
state holds a fact on a term over a re-bound operand, and an added
fact never unproves a check (laws); the census with the two facts
added, the linear prover against the old prover's proveLin on the 49
lines, and E2 against Lean, which does not model it (equivalences);
the budget with the register step, and MaxSweeps (boundaries); one
case of two arms storing the same definition (cases).

Surface comparison, 2026-12-18 (design 13, trigger (c): the search
control of the linear prover; by reading, and by runs of the built
binary on scratch probes). Candidates: A, iterative deepening, one
pass for each step limit 1 to 11, the steps left a parameter of the
search and of the exactness question; B, one pass at depth 11 with the
substitutions collected and partitioned so that a numbered term that
reaches a variable of the form goes first. Both find v_double_b.c's
proof (40 nested `y = y + y`, about 3 steps deep), which a plain
depth-11 pass does not finish in 900 s. Verdict: A, by rule 4: A's
cost for a provable form depends on the depth of its proof alone, B's
on the shape of the state; B's ledger has three items (two order
classes with no bound, a form with a register and an operand of its
term in the first class, every expansion before every substitution),
A's none. Residual: a form with no proof costs the whole tree under
both; a cap that visits at most 16384 forms and keeps each form it
failed for with the steps it had left was not built, as no requirement
bounds the check's time. Measured: without fuel or memo,
v_double_b.c's shape with its guard removed, a program Safe C must
reject, runs past 60 s from 6 doublings on; with the memo and no fuel,
its 40-doubling form takes 67 s, against 0.08 s with both; with the
fuel and no memo, v_k4dsti.c is lost at fuel 16384, 65536 and 262144
(boundaries); a proof at depth 11 found and at 12 not, `exact`
spending the same steps (boundaries).
Built 2026-12-19 with heatshrink_encoder.c:637's route in `within`
(user, 2026-12-19, "Add step limit (Recommended)", to the option "Land
the heatshrink:637 fix together with the 16384-step limit per linear
proof", whose question said a correct program whose proof needs more
steps would be rejected): one limit for each `provesLinear` call,
shared by its 11 passes. The route took rejected programs with offset
and size terms to 2-10 s (r_1.c 9.8 s, 754394 forms); the cap brings
them to 0.06-0.13 s (0.02-0.04 s before the route). `doubled_unguarded`
ran past 45 s before the route too, design 13's defect above; the cap
brings it to 0.13 s. The memo leaves the cost of these programs
unchanged; it keeps two keys the cap alone loses (lit
safe-c-core-linear.c `tail_grown` and `doubled`, lost at 14600 and
15400 forms with the memo; 16384 is 5% above the second; design
attorney, design 22). Lit: `doubled_unguarded` (safe-c-core-linear.c)
and `window_terms` (safe-c-core-compare.c).

Design 24, 2026-12-19: a `sub` with a constant left operand, `c - x`,
is numbered, `Numbered { Kind; Type; Term X; unsigned Y; }`; the Shift
path already holds `x + c`, `c + x` and `x - c` as equalities, and `c -
x` is a sum, which no difference fact holds. `exact` now adds the
type's bounds to its forms' constant part, which held a folded `c`.
Surface comparison (trigger (c), the surface-compare agent, 2026-12-19): A, `Term`
operands, against B, a name for each constant read through `hi`/`lo`,
and C, a second map beside `NumberedOperands`; A, narrowed to a
constant on a `sub`'s left, wins because the compiler makes each
reader of `X` handle the constant, where B and C need every reader to
look elsewhere by convention, each with an unproven equivalence. The
`Numbers` key writes X as a tag and its words (0, the variable; 1, the
constant's ProofBits words), so a variable and a constant of equal
value differ. Lean: `op_sub_exact` holds for any two values. Lit
(safe-c-core-compare.c): `window_rest` proven; `window_rest_long`,
`window_rest_wrapped` rejected; `window_rest_two`'s `65 - k` call
rejected beside a proven `64 - k` call, which a key without the
constant's words fails.

Design 25, 2026-12-19: a call's write effect is read from `_Writes`,
merged over the callee's declarations, and the old prover's name table
(`safeCLibcWrites`) is gone ("we should have the effect annotations
written in the types file as well"). `safeCWrites` (SemaSafeCBounds.h)
reads the merged contract: no `_Writes` is `Unknown`, one that names
nothing is `Nothing` (the call writes at most errno), one that names an
argument is `Args`. The core gives `Nothing` the row `writes errno`,
and a `_Writes(p)` call whose named arguments are all null pointer
constants the same row (`strtol(s, 0, 10)`); its source is
`library-fact` where a declaration the library wrote is the callee,
else `post-after-call`. Every table entry is now a `_Writes` in a
types file or safec.h: string.h, stdlib.h, stdio.h, safe-c-free.h,
and new ctype.h, _ctype.h, errno.h and sys/errno.h, each placed in the
header its libc declares the function in, as _strings.h is (Apple's
ctype functions in _ctype.h, its `__error` in sys/errno.h). Apple
defines its ctype functions inline; their restatements take its
`__DARWIN_CTYPE_TOP_inline` under its own condition, since a
restatement without `inline` makes the definition external (C99
6.7.4p7) and two translation units then fail to link (pair round 133).
The old prover believes a length or a write effect only from a
declaration the library wrote (`libraryWrites`, the eccc1c7 rule), so
a program's own `strlen` gets no length fact
(safe-c-core-strlen-own-declaration.c) and a library-written
`_Writes(args)` function takes its `Args` path. Declared change: a
function the table named has no row on a route no types file restates:
a call with no types file at all, and Apple's private headers included
alone, `_stdlib.h`, `_string.h`, `_stdio.h` and `malloc/_malloc.h`,
each of which only its public header includes in the SDK (`_stdio.h`
also from xlocale's, whose routes give d30's errors), so a program
that includes one of them loses the key d30 proved (pair round 134). The compare
census's lit jobs now take lit's own `%clang_cc1` include flags (the
resource directory), where they took `-I clang/lib/Headers` and so
read safec.h as a program header whose restatements of no library
declaration are dropped. Census, in that form and over the same headers: d30 and
d33 give equal keys (lost 952 with ownership on, 944 off, gained 27908)
and equal statuses; in the old form against HEAD's headers, lost
954 → 953 and 946 → 945. CPU, d30 to d33 over 10883 jobs: +0.72% (660.04 s to 664.81 s). Lit:
safe-c-core-call-args.c (`writes_nothing`, `pointer_writes_nothing`,
`null_end_writes_nothing`), safe-c-core-strlen-own-declaration.c,
safe-c-libc-types-ctype-errno.c (link and route pins, C99 and GNU
inline), safe-c-libc-strings.c's compare run.

Design 26, 2026-12-19: the nullability gap ("tested field/*pp kept
non-null across calls": the user chose, 2026-12-17, "fixing the gap after
the remaining lost groups"; with ownership on, the d33 census has no lost
key in an accepted program). In Safe C the flow-sensitive nullability
analysis (NullabilitySafety.cpp) keeps a non-null fact only while nothing
may write the place. A place is in memory when it is a global, a `*pp`, a
member path through a pointer, or a local once its address is taken (`&v`,
`&v.f`, or an array that decays; the state's `Escaped` set, joined by
union, so a call before the address is taken keeps the local's tests). A
call drops the narrowing of every place in memory, read from its row as
the core reads it: `_Writes()` writes nothing; `_Writes(args)` outside
`__unsafe` writes through the arguments it names (all null: nothing), and
when each as-written pointee (`safec::writtenPointee`, the core's rule) is
plain data only places that are not pointers drop (the guards), as the
core's `writes args(T)` erases a pointer field only for a type that is not
plain data; no `_Writes` writes any memory. A compiler builtin writes
through its non-const pointer parameters (the old prover's rule); `_Take`
stores null. A store, compound store, `++` or `--` into memory drops the
narrowing of every other place in memory it may overlap, keeping two
variables reached with no pointer and two different fields of one object (a
union overlaps); plain data drops only the guards. The core keeps pointer
places across a plain store only on another base; the analysis keeps them
on the same base too, which no program reaches: a plain-data object holds
no pointer place, and Safe C rejects reading a pointer from a union whose
members have different types. A chain of `&&` or `||` read as a whole (a
guard `ok = a && b`, `!(a && b)`, a bool cast, a `?:` condition) keeps an
operand's fact only when no later operand may write its place, by the rules
above: a store, `++` or `--` to the place, to one that holds it, or to one
that may overlap it (so `p && ((p = 0), 1)` drops the test of a local `p`
and `n->name && i++ < k` keeps it); `_Take` of such a place; an atomic on
memory; a call whose row may write it. The walk enters an `OpaqueValueExpr`'s
source, where a `__sized_by` call such as memset sits when its result is
used. Before, the whole condition's facts were applied after it, so
`if (n->name && chk(n)) strlen(n->name)` passed with `chk` freeing the name
and crashed in strlen (pair round 135), and so did
`n->name && memset(n, 0, sizeof *n) != 0` (round 136). Nullable facts stay. The row reader
is shared: `safec::writes`, `safec::writtenArguments` (the core's reader,
moved), `safec::writtenPointee`, `safec::contractType`, `safec::isWritesAtom`
and `safec::isPlainData` moved to the AST library, and the analysis learns
`__unsafe` regions from Sema (`NullabilitySafetyOptions::InUnsafeRegion`).
Declared change in the core: an indirect call through a `_Writes()`
pointer inside `__unsafe` now has the row `writes errno`, as a direct one
had (`contractType(CE)` reads the pointer's contract; it was `Any`).
Correct programs this rejects, all with no census instance and each a
change to a premise the user accepted, so open: a call with no `_Writes`
between the test and the use (printf, puts and putchar, which write
stdout's FILE that no argument names, and a program function with no
row); fputs, fprintf and the other stream calls, whose FILE holds pointers,
so both provers drop pointer places; and a store of `_Bool`, an invariant
struct or a terminated array, which `isPlainData` refuses though none holds
a pointer. Census against d33 (d42; d43 and d44 differ only in inlined functions
and comments, with the same diagnostics on 235 probes): with ownership on,
lost 952 and gained 27908 keys in both, the same keys but for a 2-line shift
in safe-c-static-bounds-reject.c, no status change, and no lost key in an
accepted program. With ownership off, lost keys in accepted programs fall
from 330 to 306, and 136 programs that were accepted are rejected: 129 in
attack4/own, a8_null2, a8_null30 and a8_null31, core/w o15 and o15b, and
holes void/v12.c and frees/oo7.c. With ownership on, d33 already rejects all 136; in each, a
call frees or re-takes a tested owner and a store or use through it
follows (`if (l.h) l.h->s = g(&l)` with `g` doing `free(_Take(l->h))`).
CPU against d33 over the 10883 compare jobs: +1.21% in a parallel
run, +0.08% in a serial minimum-of-3 run over 300 sampled jobs; the
jobs with the largest parallel deltas run within 1% serially. A nullability error stops the
ownership check for its translation unit, so ownership's "may be null after
the call" programs in safe-c-owner-out.c and safe-c-owner-out-empties.c
moved to their own split files, which expect the nullability error. Lit:
safe-c-nullability-memory.c, safe-c-core-call-args.c
(`pointer_writes_nothing_unsafe`).

Design 27, 2026-12-20: the typed write premise. The user extended the
plain-data premise ("Extend the premise", 2026-12-19): a write of an
object of type W changes a pointer place only when W is not plain data
and, for a field of struct P, W is a pointer or may hold a P
(`safec::mayHold`, moved from `safeCMayHold`), or, for a `*pp` or a
variable, W holds a pointer anywhere, is void or is incomplete
(`safec::mayWrite`); a void W or an incomplete struct may write
anything, and an array of unknown size is read by its elements (pair
round 139: `int (*p)[]` was dropped). A member
path (`h->np->name`) changes when W may write any field on it. Objects
never partly overlap, so a write changes a place only where the written
object is the place or holds it. Pair round 138 found both clauses
missing, each a fault in strlen: the analysis tested only the path's last
field, so a write of `h`'s struct kept `h->np->name`; and `isPlainData`
called an incomplete struct plain, so a write through an opaque handle kept
a pointer field in the analysis and in the core (its other callers:
"Incomplete structs", below). Unions are
outside the premise: Safe C refuses a member access on a union whose
members have different types, so no pointer member of one is read. Lean,
with no types on cells, cannot state it; it is a premise of link 6, beside
design 14's. In Safe C the nullability analysis reads a call's row as a
`MemoryWrite` (nothing, the written types, anything) and a store as the
stored type; the core's `writes args(T)` and its store keep a pointer
field place of another base unless `mayWrite(T, P)`, where a field place
now carries its struct (`FieldPlace::Parent`, beside `Invariant`, now a
bool; surface comparison, 2026-12-20, record below). `_Writes` names a
global as it names a parameter: a definition's `_Writes` lists every
global its callees' rows name, a listed global may be passed for a
callee's written parameter, `_WritesZero(global)` is refused, and a store
through a global is still refused; the old prover kills through a named
global's pointee as through an argument's. The libc types file gives
printf, vprintf, puts and putchar `_Writes(stdout)`, perror
`_Writes(stderr)` and fprintf `_Writes(f)`: glibc, musl, picolibc and
Apple's libc declare stdout and stderr as globals (Apple's through
`__stdoutp`; design attorney, round 2: a gate on the libc lost the rows on
musl, and newlib, whose streams are `_REENT` members, is not supported).
Correct programs this keeps that both provers rejected: a tested pointer
field used after printf, puts, putchar, perror, fputs or fprintf, and
after a store of `_Bool`, an invariant struct or a terminated array.
Still open: a program function with no `_Writes` between the test and the
use; putc_unlocked and
putchar_unlocked, which have no row; a store through a listed global in
the function's own body (`_Writes(gp)` with `*gp = 1`), which the body
check refuses as it refuses any store through memory a row does not name
by a parameter. The analysis applies `mayWrite` to a store on the same
base too, where the core decides by offsets; a program reaches no
difference, as with design 26's plain stores. Census against d42 (d48):
with ownership on, the same 1043 lost and 28198 gained keys but for a
line shift in safe-c-static-bounds-objects.c, no status change, and no
lost key in an accepted program. With ownership off one program is
newly accepted, attack4/own/p/j-36.c: pool.h's grow loop stores a slot
that cannot hold the pool, so `p->slots` keeps its test; the core lost
its key at :15 in d42 too, so lost keys in accepted programs go from 306
to 307, and with ownership on the program is still rejected (it copies
owners). CPU against d44 over the 10883 compare jobs: +0.25% in a
parallel run (d46: -0.02%; inflate.c, the largest delta, 10.68 s to
10.91 s serially). Lit:
safe-c-nullability-typed-writes.c, safe-c-core-field-store.c
(`keeps_pointer_bool_store`, `keeps_pointer_other_struct`,
`drops_pointer_incomplete`),
safe-c-static-bounds-objects.c (`_Writes(out)`), safe-c-core-stdio-rows.c
(`after_printf`).

Incomplete structs, 2026-12-22. Three checks read a struct with no
definition as one that holds nothing:
- The allocators, in both provers: `struct P *p = malloc(8)` before
  `struct P { long a[64]; };` passed, because there was no size to check,
  and `p->a[63] = 5` then wrote outside the block (ran). malloc, calloc,
  realloc, aligned_alloc and `alloc_size` functions now refuse an
  incomplete struct as the result (`fresh_opaque`).
- The conversion check let `long *` and `struct opaque *` convert to each
  other without a cast under `-Wno-incompatible-pointer-types`; only casts
  had `cast-incomplete` (`implicit_opaque`).
- Design 20's walk admitted a library function that takes an opaque
  handle: after `lib_attach(s, tmp, sizeof tmp)` the core proved tmp's
  terminator across `lib_push(s, junk, 20)`, a gained key the old prover
  does not have (`remove_attached`).
The first two hold for an incomplete enum (a GNU extension) too: `enum E`
defined later with a 64-bit value was stored through a `char *`'s cast, past
a one-byte object (pair round 141's en2.c, ran; `widen_enum`).
`isPlainData` now refuses an incomplete struct or enum. With ownership off, a
conversion of a pointer to one to a non-const `void *` is refused, a library
function's callback data included, as it is for a complete struct that holds
pointers. Census against d48 (d51): the same lost and gained keys; one
program newly refused, with ownership off, spatial/p/w6/f019.c, which
returns such a pointer as `void *`. CPU over the 10883 compare jobs:
+1.25% in one run and +0.20% with the binaries' order swapped.

Steps back, 2026-12-22. The prover gave a pointer minus an integer no
value, so `p = p - 1`, `p--` and `*(p - 1)` lost their bounds, while
`p[-1]`, which lowers to an `add`, kept them. A `sub` at a pointer type
now moves the offset's range down and keeps the bounds; a step of one
known size also joins the offset's terms, negated, so `a + n` stepped
back by 1 is proven for n >= 1. A step back by a variable keeps only
the range (`p - (n - i)` stays lost). Lean: `op_sub_ptr`. Lit
safe-c-core-step-back.c. Census against d51: 13 lost keys gone in each
ownership mode, none new, gained keys and errors unchanged. CPU over a
sample of 624 compare jobs, both orders: +0.9%.

Const tables, 2026-12-22. An integer read by a subscript of a const,
non-volatile, non-weak array of static storage, whose initializer is
visible, gets two assumes after its load, `ge` and `le`, source
`const-table`: the least and greatest value of the initializer, with 0
where elements are not listed. Both provers take the range from one
function (`safeCConstTableRange`, static-bounds.md:619). The premise,
that no checked code writes a const array, is the one the old prover
has: a cast or an argument that drops `const` is refused. Lean: the
`assume` rule, with the range as the premise. Lit
safe-c-core-const-table.c. Census against the steps-back commit: 39 lost
keys gone in each ownership mode, none new, gained keys and errors
unchanged. CPU over the sample: +0.65%.

Quotients and shifts, 2026-12-22. The core gave `/`, `<<` and `>>` the
type's range. A shift scales by a power of 2, whose range is the count's:
`x << n` is read as the product, for x >= 0, and `x >> n` as the
quotient. A quotient of x in [a, b], a >= 0, by y in [c, d], c >= 1, is
in [a / d, b / c], and at most x. A count that may reach the width is
undefined, and a machine may take its low bits, so a right shift then
scales by any of the powers and a left shift keeps the type's range.
Lean: `Op` gets `div`, `shl` and `shr`; `op_div_range`, `op_shl_mul`,
`op_shr_div`, `pow_two_mono`. Lit safe-c-core-shift-div.c.

Null and `__indexable`, 2026-12-22. The conversion of a pointer with
bounds to `__indexable` checked `bounds(p, 0)`, which a null p fails, so
`return malloc(n)` as an `__indexable` pointer was lost. The run-time
check is `lower <= p`, and a null pointer's bounds are null, so the
check is `bounds_or_null(p, 0)`. Lit safe-c-core-null-indexable.c.
Census of both against the const-table commit: 55 lost keys gone in each
ownership mode, none new, one gained (`(q ? q : "x")` for a null q, in a
program both provers reject). CPU over the sample: +3.1%.

Null moved, 2026-12-22. A wrong proof, found by pair review: after
`int *q = 0; if (n) q = a + 4;`, `(0, q) - 4` was null or in bounds
because its offset was 0, but where q is null the step gives null moved
by -4 elements, which passes a null test, and `r[0]` was proven. The
value that may be null inferred null's own movement from the pointer's
offset, and a join of null with a pointer at another offset breaks that.
`MaybeNull` now holds the movement (`FromNull`), 0 at a join, and a step
adds to it. The same value now proves `q ? q[-4] : 0`. The nullability
check also misses the arithmetic behind `(0, q)`. Lit
safe-c-core-null-moved.c.

Differences and counted loops, 2026-12-22. `if (n - k < 4) return 0;`
bounded the difference and said nothing of `k` against `n`, the
contraction design 13 left open. A comparison with a register that names
an exact difference `x - y` now states the register's bounds on `x - y`
too (`bothSides`; Lean `sub_le_of_le_diff`, `sub_le_of_diff_le`).

A loop `i = 0; while (i < n) i++;` lost `i <= n`: `i = 0` and `0 <= n`
imply it on the entry, but only through zero, which the join reads at no
loop head (its cost, above), and the widening then drops a fact the
state before did not have. A loop head now reads through zero for the
pairs a comparison names, and its widening keeps a new bound of such a
pair once, so the visits still end. A comparison with `y + c` names the
pair with `y` too, for `i < n - 1` and `i + 1 < n`. The bound kept is
the join's own, so soundness is the join's. Lit
safe-c-core-difference.c.

A call's array member, 2026-12-22. `f().a[i]` was lost: the lowering
keeps the struct a call returns in a slot, and did not know the
`MaterializeTemporaryExpr` around the call. It now reads through that
node for a call only: the temporary of any other struct value
(`(0, s).a`) is a copy, and the lowering has the address of s. Lit
safe-c-core-call-member.c.

Element invariants of an initializer, 2026-12-22. An atom over `order[]`
had no element at an initializer, so `{0}` was lost: each such atom is
now checked at every element (at most 64), loaded after the stores. A
store `s.order[1] = 2` loaded the element back through a narrowed
address, which names no cell; the check takes the stored value. Lit
safe-c-core-element-init.c.

Named offsets and sizes, 2026-12-22 (design 28). A pointer cell whose
arms differ got the hull of constant offsets and the least constant size,
so `*p++` in a counted loop and `line = realloc(line, max)` beside `max`
were lost. The join's pointer name now has two integer names: its offset
and its size, counted in units of the size of the type it points to
(`measureName`). Each is a cell of the join like an integer name's: its
operand on an arm is a constant, or a variable plus a constant
(`measured`; Lean `measure_arm`), and the pointer's value cites it scaled
(`ScaledTerm`), so the value stays the same while its facts move
(`measuredIn`). The join reads each pair of such a name and an integer
name through zero, as no comparison states it. A size term that every arm
holds is kept instead. Null arms count: `p = 0` before a loop that sets
`p = resize(m)` holds no size term, and a hull that skipped that arm kept
`m`'s name of an inner loop, which a later turn gives a larger value.

Why a variable and not a relational domain of offsets: a domain would
need its own join, widening and closure beside the facts', and its
relation to the integers is what the loops need; a variable adds none of
the three. Why units: `4 * i` against an offset in bytes is no difference
bound. Why a size name and not "the cell equal to the size": equality does
not hold where `m--` or a larger buffer keeps only `m <= size`. Left out,
both provers or this one alone rejecting: a step by 8 with a count by 1
(`offset = 8 * i`, both), and a bound from `p < end` or a step by a
variable (this one). Lit safe-c-core-pointer-loop.c.

What a join keeps, 2026-12-22. Closing the facts costs more than their
number, and a state kept every fact on every register ever defined, and
copied them to each name. A join now keeps the facts on what a later
instruction can still read (`readable`): the block's live registers, what
the arms' cells and conditional facts hold, and each variable that states
one of these. Dropping a fact is sound.

What the prover visits, 2026-12-23. `readable` counted the key of each
`Where` set as read, so a set kept itself, and every fact on its key, in
all later states, and each join computed its hull again. A key is no root
now: a set goes when nothing else reads its value, since no test can then
reach it. A store visits the places its bytes may overlap, not every held
place: `Cells` is ordered by slot or base and then by offset, and
`WidestHeld` bounds how far before the store an overlapping place starts.
A struct copy of thousands of fields made the full scan quadratic. An
address has a constant offset only up to `LargestObjectBytes` from its
base, so that the range's ends do not overflow (lit
safe-c-core-far-offset.c). CPU over 624 compilations: 48.5 s before,
31.0 s after, and 28.9 s with the prover this one replaced.

Sums a loop keeps, 2026-12-22 (design 29). `if (i + s > t) return;` before
`while (s--) l[i++] = 0;` bounds `i` inside the loop only through
`i + s`, which no turn changes. The core lost it twice: a comparison said
nothing of the operands of a sum, and a join dropped every fact on a
numbered term (design 13) over a cell it renamed. Now a comparison states
`x - T <= -lo(y)` and `y - T <= -lo(x)` for each numbered sum `T = x + y`
that does not wrap and that the comparison touches (Lean `sum_operand`),
as design 13 did for a difference. And a join that renames an operand of
a numbered term carries the term over its names, as design 28 carries an
offset: an arm's operand is the arm's own numbered term plus the net
constant step of the two operands, where the result is in the type's
range (Lean `carried_sum`, `carried_difference`). An `add` with an
operand that reads a constant is numbered too, for a loop entered with
`i = 0`. `x <= T` stays stated where constants imply it, since widening
drops the constants.

Design attorney verdict: the first design (a record of each comparison's
form, asked of every arm by the linear search) was over-built; the
numbered term is the record, and a constant step needs no search. The
step is read from the arm's two facts, not from the defining instruction,
which may be an earlier visit's. Not covered: a step by a variable
(`i += k; s -= k`), which the old prover rejects too, and an operand
behind a conversion. CPU +5% over 624 jobs. Lit safe-c-core-sum.c.

After a failed check, 2026-12-22. A check that did not pass taught the
core nothing, so `rows[row][0]` gave a second lost key after the error on
`rows[row]`. What follows a check runs only where it passed (Lean
`check_passed`), so a check that is not proven is assumed after it is
asked. The first check to fail in a run follows only checks that passed,
so its proof rests on true facts; every check assumed is reported. A
check in `__unsafe` code is not reported and is not assumed. A second run
with the failed checks assumed gave the same verdicts for 47% more CPU
over 624 jobs; asking at each visit costs 5%. The checked bytes are what is learned, not a bound
on the index: after a join a pointer's size is only a lower bound, and
`p[i]` with `p` one of two arrays says nothing of `i` against the smaller.
Lit safe-c-core-failed-check.c.

The lost keys that block the removal, 2026-12-22. The census's "lost in
accepted" counts only programs both provers accept, so a lost key in a
program that the bounds prover alone rejects was hidden. In d51, with
ownership on, those are 313 distinct keys in 180 files. 45 of them follow
an unproven check in the same block (assuming that check after its error
proves them). Compiled with `-fsafe-c-bounds=runtime`, which leaves the
other checks' verdicts, 137 of the 163 jobs that hold the rest are still
rejected, most by the ownership rule for a variable length array. The
other 26 jobs are ten programs: ini.c, jsmn's tests, puff.c, comm.c,
sort.c, stb_image, safe-c-element-invariant.c,
safe-c-static-bounds-weak-table.c, spatial/p/gen/g0897.c and
spatial/p/w12/l115.c. Reduced to small programs the old prover accepts,
the causes found so far are: a const table's range, a count with a
division (`n/2`), a pointer stepped in a counted loop, a shift's range, a
loop bounded by `size - 1`, an element of a call's result (`f().a[i]`),
`strlen(p) + 1` as a size, a `__ended_by` call other than `f(a, a + n)`
on an array, and a step back by a variable.

Where a pointer comes from, 2026-12-22 (design 30). A pointer's facts were
an offset interval and a size, so `end - p` and `p < end` said nothing of
`p` unless both were steps from one register. A pointer value now names its
origin, the address its offsets count from, and two pointers of one origin
are compared by their offsets (Lean `pointer_order`, `pointer_difference`,
`one_origin`). A join of pointers with different origins makes one of its
own. An offset may be stated from another offset (`q = p + n`), so a test on
one bounds the other (`below_end`, `above_start`), and a difference is at
most what its operands' limits give (`difference_most`). A pointer given
bounds narrower than its object's keeps its address: without that,
`q != a` with `q = a + 4` was taken to be false and the code after it was
not checked (safe-c-core-narrow-origin.c). Comparisons with
`__builtin_get_pointer_lower_bound` and the upper one read the bounds
themselves (safe-c-core-pointer-compare.c).

Where a terminator is, 2026-12-22 (design 31). Designs 20 and 21 recorded
that a slot holds a 0 somewhere, and a store in the slot dropped it. The 0's
offset is now recorded with its origin, so a store kept apart by its offset
leaves it, a loop that has not passed it may take one more step, and
`strlen` gives an offset that is in bounds with no 0 before it (Lean
`Cond.terminated_at`, `strLen_reads`). A call keeps it where the call writes
nothing it reaches: a `restrict` parameter's object is apart from the other
arguments' by the check at each call (`Cond.terminated_apart`); with
ownership on, a function of the program with a plain result and pointers to
plain data alone keeps no copy of an argument, and one with a `const`
pointee and result does not write it. Lit safe-c-core-terminator.c,
-terminator-calls.c, -string-step.c.

Variable length arrays, 2026-12-22. A slot's size may be a value of the
run. The driver already tested the count to be at least 1; a count over
`2^61 / size of an element` passed, and `int a[(1ull << 62) + 1]` made an
array of 4 bytes that both provers took to hold every index. Code
generation now tests that limit too, and the core assumes what the tests
give (`array_bytes`). Lit safe-c-core-vla-bounds.c, CodeGen
safe-c-vla-size.c.

A pointer to a struct that ends in a counted array, given bounds by the
count, spans the fields before the array and its elements, or is null (Lean
`flexible_span`); it had no bounds before, so `p->n` after
`p = make(4)` was lost. Lit safe-c-core-flexible-made.c.

An index that starts as a constant, 2026-12-22. `best = 0` before a loop
that assigns `best = i` lost `best < n`: neither arm of the join states a
relation, one having `best <= 0` and `n >= 1` and the other `best <= 1` and
`n >= 2`. The census had no such program; a set of 109 short functions
written for this did, in the index of the greatest element, the write index
of a compaction and the last index seen. Where a join's arm holds a
constant, the join now also takes the bound each arm's two constant limits
give (Lean `through_zero`, `join_bound`), for the values a branch compares
and those the join itself renames, and only where both limits differ between
arms. A widening keeps a relation that the old state's limits imply for a
value that was a constant there. Lit safe-c-core-best-index.c.

What the search costs, 2026-12-22. In zlib's inffast.c, 44 linear searches
that failed used all of the 16384 forms while the loops' states were still
changing. A check not proven then is assumed as a failed one is, so such a
search decides nothing: before the states are final a check gets 4 steps,
and the full 11 in the last run, which decides the verdict. A search also
stops where no branch of it met the step limit, keeps each sum it proved
exact, and reads only the facts on numbered terms.

A bound was a 256-bit integer with storage of its own, so a copy of a state
allocated once for each fact. A bound is now two words held in the fact, the
closure is one pass over an index of the variables, and the old facts on the
registers a block defines are dropped once at its start. Against build d85,
CPU over 624 jobs went from +50% to +8%. The two closures gave the same facts
in 340,394 calls.

A loop whose facts did not settle, 2026-12-22. In safe-c-std's sort.c, the
widening dropped `i`'s bound, the closure stated it again through `argc` with
a bound 2^32 greater, and the reverse on the next visit, up to the visit
limit; `main` then had no proof. A loop's head now lets the closure state a
dropped fact again 4 times; dropped once more, the fact stays dropped. The
facts are then not closed, which can lose a proof and adds none. The sums of
safe-c-core-sum.c need 3 times. The first rule counted all changes at the
head, up to 16: review round 160 found a generated function with three
nested loops that took 3.4 s, and takes 1.3 s with the count for each fact
(0.2 s in d158, which states fewer relations at a join). Lit
safe-c-core-settle.c.

The lost keys left with ownership on, 2026-12-22 (d165, 10,856 jobs in each
mode). 306 keys are lost, 267 of them in functions that another check's error
rejects. The other 39 each have a cause, and none blocks the removal:
- The old proof is wrong (decision of 2026-12-17), 14 keys: `n` in
  safe-c-contracts-reject.c:56, a parameter assigned before its `_Post`;
  y-04.c, `f(p, (p = o, free(o), 1))`, whose arguments have no order;
  a10_at16.c, a8_null12.c and a8_null13.c, a null pointer read;
  a7_vla5.c, the size of a VLA type after its variable changed; and four in
  the cJSON port, counted once more in its tests, now changed in the port:
  a buffer of 0 bytes passed as one element, and an offset taken as below
  a length with no test.
- Another Safe C check rejects the program (decision of 2026-12-17), 25
  keys: the 11 other attack4/rest programs and t103.c, a global any thread can change;
  s05 and s06, a redeclaration that adds a promise; w2/b25.c and w3/c018.c,
  each in two sets, a struct with a flexible array inside another;
  safe-c-opaque-local.c, arithmetic on an incomplete type;
  safe-c-unannotated-libc-pointers.c, an index into a pointer to one
  element; safe-c-cast-atomic.c, a cast to an atomic type; and
  parson_core.c, four keys, a field read after a call that may set it null.
  That file has a syntax error, which hides the null check's errors: lines 1
  to 65 alone give them at the same places.

Two faults of the `restrict` check, found by review round 160; both let -O2
change what an accepted program prints. A later declaration could add
`restrict` to a parameter, after a call that was not checked: refused now, as
the other promises are (safe-c-restrict-redecl.c). The check compares a call's
arguments with each other alone, so `h(&g)` is accepted where `h` writes the
global `g` by name through no parameter: CodeGen no longer marks a `restrict`
parameter `noalias` in Safe C, which leaves the prover's use of `restrict`,
the separation of two parameters, as the only one (CodeGen/safe-c-restrict.c).

The check is the core's `apart(p, q)` at the call (Lean's `Cond.apart`). It
holds for two slots, two global variables, a slot and what a parameter or a
global names, and a slot and a pointer not made from its address where no
store or call that may run before the check keeps that address
(safe-c-core-restrict.c).

A `_Post` is checked at each return, with or without a value, and at the end
of the body. Before, `return;` in a `void` function was accepted with no proof
(safe-c-core-post-exit.c). An `#embed` in an initializer list gives one array
element for each byte; before, an `_Invariant` was checked of the first alone
(safe-c-embed-initializer.c).

One gained key is in safe-c-static-bounds-reject.c, `*op++`: `ip - anchor` is
always 1 there, so the branch `litLength >= 15` never runs. The test's
expected error goes when the old prover does.

The gained keys, 2026-12-22 (d165, ownership on). 28,115 keys in 703
programs, each of which the old prover rejects. 27,327 are in the 318
generated fz programs of attack4/own: a member read or a pointer to one
element through one of about ten struct pointers in one long `main`. They
were not checked one by one against Lean; the rules that prove them are the
table's below, and the keys were tested as follows. The 666 corpus programs
were built without Safe C and run with ASan and UBSan, going on after an
error: 658 built. A wrong proof would show as an error at a gained key that
no earlier unproven check explains. 24 programs have such an error; in
17 of them an earlier check fails in the new prover too, and the other seven
are rejected by another rule or by a second unproven check on the same
access. 36 programs have an error only at places with a gained key. In 32 of
them the ownership check or another check still gives an error; the other
four (spatial/p/gen/g0044, g0064, g1167 and w7/g154) are accepted at the
switch and run with no error. Limits: a program runs with one input, and the
37 jobs from the ports and the tests were not run this way.

The fuzz test, `ports/bounds-fuzz.py`: run it for each change of the prover.
Random programs of eight shapes (pointers of one or two arrays, a sized
allocation with mixed integer types, end pointers, flags, loop counters,
structs, indexes kept in memory that another pointer may change, and calls as
arms of `&&`, `||` and `?:`) are
checked, then built with runtime bounds checks and run with 40 inputs for each
function. A run that stops at a line the prover accepts is a finding. The
refused accesses are then taken out and the rest is tested again, since a run
stops at its first bad access. To test the test, seven faults were put into
the prover one at a time (a relation's bound and a range's bound off by one, a
negation of `<` as `>`, a sum taken not to wrap, a join that keeps one arm's
facts, a widening that keeps a bound that grew, a write that forgets no
place): two programs of each shape find every one, and none without a fault.
The first six shapes missed the last fault, so the seventh was added. Not
covered: ownership, nullability, varargs, unsequenced writes, program
functions with contracts, and the bound builtins (`ports/alias-fuzz.sh` has
those).

Surface comparison, 2026-12-20 (design 27, trigger (c): how a field place
names its struct). Candidates: A, a `Parent` pointer beside the
`Invariant` pointer; B', one `FieldDecl`, the invariant test made at each
use; B'', a `Parent` pointer and an `Invariant` bool. Pick B'': it carries
two obligations (the state bool true with no parent, and both members set
at each tag write, which `fieldAddress` does at its one site), against
A's five (two junk states, `Invariant` naming another struct among them,
and two consumers choosing between the members). B' has no junk state but
re-reads the struct's contracts for each kept place at each write, work
no check needs, or a memo that must agree with it, and it gives two union
members of one type two keys, where a load after a store to the other
member misses. Both members enter `FieldPlace`'s order, as `Invariant`
did.

Surface comparison, 2026-12-18 (design 13, trigger (c): how facts on a
numbered term over a re-bound operand are excluded, E2; by reading).
Candidates: A, the kill at the event: `define` erases every Bounds key
on a term that reaches the redefined variable through `NumberedOver`,
and the join filters its arms and `Targets` by `boundToNameOf`; B, no
kill, and the invariant recorded on the argument that a loop header's
hull keeps a key only when every arm holds it and the entry arm cannot
hold a key on a term over a register or name of the cycle. No probe,
lit line or census line separates them. Verdict: A, by rule 1: each
transition (define, join, the add) keeps A's invariant on its own, and
`define` already erases six other kinds of fact on a redefined
variable at the event; B's invariant is a theorem about the fixpoint
with no checker (five sites must cooperate: the hull, the arm skip and
the one-arm return, `Targets`, `widenAt`, dominance), and a miss
accepts an unsafe program with no failing line. Residual: no state
holds a fact on a term over a re-bound operand, checked on states
(laws); `NumberedOver` is the inverse of the numbered terms' operands
(laws); E2 against Lean's `op_apply_same`, not modelled
(equivalences); the nine `n_stale` negatives (cases).

Design 16, 2026-12-19 (typed stores): a `store` keeps a field place an
`_Invariant` names unless `Within`, the type of the object it writes
within, may hold the field's struct (`safeCMayHold`). `Within` is the
struct whose field the store's lvalue names, else the lvalue's type
(`writtenWithin`); `void`, which every struct may be in, in an
`__unsafe` region and where no lvalue is written (parameters,
initializers, join slots, havocs), so those stores erase as before. A
struct assignment passes its left-hand side's `Within` to every leaf
store; `_Take` passes the member's struct to the pointer and count
stores. `Store` has a constructor that takes `Within`, so each of the 19
sites states it. A store through a FieldPlace keeps another base's
place by the same rule; a place on the same base that it overlaps is
erased. Premise: design 14's (link 6); Lean, with no types on cells,
cannot state it. The old prover's rule (`killIntStore` with
`storePath`) is not the reference where it differs: it keeps
`a->head` across `arr[k].head = 7`, `(*b).head = 7` and `b[0].head =
7`, and the built programs read out of bounds (attorney's ring8.c,
ring3.c: exits 113 and 46 at -O0 where an in-bounds read gives 65-68),
so the core leaves those keys lost. Coarser than the old rule: a store
to another field of the same struct (`b->tag = 7`) erases. An element of
a member array (`b->buf[2] = 7`) writes within the element's type, and
its bounds check keeps it inside the array (attorney's t4.c: every store
that could reach `head` from a member array has its own bounds error).
Residual: an element of an array an `_Invariant` names with `each` is
sound only because an element place carries no `Invariant` mark (the
mark is on `fieldAddress`'s register alone); marking element places
would let `y->order[j] = 3`, `Within` = `int`, keep `x->order[j]`
(safe-c-core-typed-store.c pins the key lost). A store through an
`unsigned *` an `__unsafe` function returns into the struct keeps
`a->head`, as the old prover does: trusted, as every `__unsafe` result
is (design 14's premise). The pointer field leg: a store of a
plain-data type keeps a pointer field place of every other base, on
the `__unsafe` premise widened from a byte pointer to any plain-data
pointer (user, 2026-12-19). Checked code cannot make such a pointer:
the casts are refused ("can treat memory as the wrong type"), a union
whose members differ refuses every read of its pointer member, so no
pointer place of one is kept, a count field's address is refused, and
a pointer into a plain member stays inside it by its bounds check
(pair round 124). Lit safe-c-core-field-store.c holds the keys
(`keeps_pointer`, `keeps_pointer_past_bytes`), the negative
(`drops_pointer`, a pointer stored through another struct pointer)
and the cast and count-address refusals; pool.h's copy loop
(`n[i] = p->slots[i]`, pool.c:6) keeps `p->slots`. Design attorney: round 1 MINIMAL with
findings (the store's own type proves false keys); round 2 OVER-BUILT,
the counter-design (one `Within` field, `void` for `__unsafe`, over a
variant `Unsafe | Checked{Within}`) built; the fresh-allocation rule B
fails vec.h:123, whose loop also stores through `v->p`. Round 3, as
built: no charge, MINIMAL. Census
tmp.nktNfxmMpl -> tmp.uONrFRfRMt: 3 lost keys gone in each ownership
mode (vec.h:123, :129 in accepted programs; stb_image.h), none new.
Still lost: pool's `n[i]` and `p->used = used` (the `p->cap ? p->cap *
2 : 8` join) and `p->slots[i]` (the pointer leg).

Design 14, 2026-12-18: A (a field an `_Invariant` names kept under a
typed write) over B (a fresh destination: an argument rows call whose
every written argument derives from an allocation not yet escaped writes
nothing else). B covers vec.h:68 and text.h:158 and fails text.h:189,
whose destination is `t->p`, not fresh; R1 (core-language.md:471-473,
"zero lost keys with ownership on"). Design attorney, rounds 1 and 2:
JUSTIFIED.

Surface comparison, 2026-12-18 (design 14, trigger (c): where the core
holds the struct whose `_Invariant` names the field a load or store
accesses; by reading at 7f9dba3). Candidates: B0, built at 7f9dba3:
`fieldAddress` marks the address register in a lowering table, `emit`
stamps each Load and Store, `placeAt` takes the mark as a parameter; M2,
the mark per register on Function, read in `placeAt`; M3, the
dereferenced register's type and a field lookup at the offset, in the
prover. Factoring (Control x Data x Composition x Effects + Equivalence;
lower bound, ceiling): B0 6 x 6 x 2 x 2 + 1 (145, ⊤); M2 3 x 6 x 1 x 1 +
1 (19, ⊤); M3 10 x 6 x 2 x 1 + 2 (122, ⊤). The shared term and the ⊤ are
link 6's design 14 premise, which is samples. B0 against M2: B0 carries
`placeAt`'s caller-supplied mark, where a wrong struct keeps a wrong
fact, and the stamp by emit order, under which two accesses on one
register can differ; M2 carries a mark on a register no access
dereferences, which no code reads. M2 against M3: M3 carries its lookup
against the FieldDecl the lowering holds (an unproven equivalence), a
type recovery with an arm per defining instruction (`narrow` and `call`
carry no type), and a second route for offset 0. Pick: M2, by rule 1
over B0 and by rule 3 over M3. Built as the mark on the register's own
row (`RegInfo`, `Function::Regs`), the comparison's variant that leaves
no container beside the instructions. Residual: a place kept across the
row has a mark and no written type may hold its struct, and
`safeCMayHold` is monotone under nesting (laws); link 6's premise and
the census (equivalences); offset 0 against offset > 0, and the
`__unsafe` region edge (boundaries); the lit keys and negatives (cases).
The comparison also found that a whole-struct store (`copyLeaves`,
through `leafAddress`) sets no mark, so its places and a later field
load's have different keys; the leaf mark that closed the split was cut
as OVER-CITED (design attorney, round 3), and the split is recorded in
the design 14 paragraph.

Design 15, 2026-12-18 (facts under a value). Design attorney, round 1:
the cap of 8 sets and the liveness drop with its dropped state
OVER-CITED (guarded-facts.md:33-40 allows a cap for the old prover's
cost and states no bound; no key needs either); cut. A over B (a state
per flag value, which holds one state at a block a back edge reaches and
fails the loop-head keys) and A over C (a join term with no sets, which
fails safe-c-guarded-facts-accept.c:38).

Surface comparison, 2026-12-18 (design 15, trigger (c): what a guarded
set is keyed by). Candidates: A, a set per flag cell, with a rule per
store kind; D, a set per term (a register or a join name), made where a
comparison's value is stored and at a join. Factoring (lower bound,
ceiling): A (15, ⊤), D (12, ⊤); the ⊤ is the facts' terms and the
unproven equivalence with the old prover. A carries a set kept for a
cell whose Cells entry a write erased (four erase sites to mirror and a
register-to-cell link from each load), and loses a copy's set; D carries
the erase of a redefined key, the join's skip of its block's earlier
names, and widenAt. Pick: D, by rule 1: the key is a value, so a store
or a call needs no set rule. Built with two of its findings: an arm adds
its state with its operand's set (the edge rule for `ne o, 0`, one
function `assume`), and an arm's own facts learned after the set was
made stay.

Design 15, 2026-12-18, design attorney rounds 2-4. Cut as UNCITED: a
name's set only where some arm narrows (`Narrower`; the guarded-facts.md
rejection of "storing a G only where stronger than D", and no key
changes without it) and define's two erasures of `ComparedBy` (a
register is defined by one instruction; an instrumented census never
reached them). Held on d15-cost-held as UNCITED, since no requirement
covered check time: sets that store only what the state does not give, a
carried key over any arm joined per fact, and `assume` taking the sets
apart from the state (48.0 s against 75.9 s, the same census keys). C10
(2026-12-18, design attorney round 5): JUSTIFIED, the join's filter and
`assume` taking the sets apart; UNCITED, the any-arm carry and the
per-fact join, each of which loses keys pushed proves; OVER-CITED, the
filter at a store and the erase of an empty set's key. Built as the
attorney's counter-design. Open: probe w1.c:22, a correct access only
the any-arm carry proves. Findings built:
thresholds and facts follow a comparison held as a value through `!= 0`,
`== 0` and `__builtin_expect` (the `!=` tightening moved into `compare`;
a conversion takes its source's comparison); a lemma for each comparison
kind at a store (`guarded_store`) and for a conversion. MINIMAL.


Design 20, 2026-12-19 (snprintf's terminator): after `snprintf` into a
local char array, `assume terminated_or_neg(buf, r) library-fact`
(Lean `Cond.terminatedOrNeg`), recorded under the array's slot and
kept across every store and call the prover shows writes no byte of
it, on link 6's premise (design 20). It closes file.h:44:36, :51:20
and :54:10 in programs/edit.c and tests/file_args.c (R1,
core-language.md:565-566). Rejected: the old prover's rule, which keeps
the fact across a call whose writable arguments all point to
pointer-holding types (`nonTermAfter`): `fmemopen(tmp)` before the
snprintf, then `fwrite` and `fclose` on that stream, write over the 0
(native run `nul=0`), and the old prover still proves `fopen(tmp)`;
with ownership on fmemopen has no ownership contract, so that program
is rejected. Design attorney, round 1 OVER-BUILT: the counter-design K
built (no size field, no subscript or direct-const clause, no
`__unsafe` guard, the conversion's row `args()` with `writes()`
unchanged); round 1's F2-F4 (`&tmp[0]` kept in a pointer, `fread` into
the array in `__unsafe`, `pthread_setspecific`) closed by K's walk and
kills. Round 2 MINIMAL with two routes: a `_Writes` function whose
result holds the array (closed: that clause needs a plain-data
result) and a size expression in a `va_arg` type (closed: the walk
refuses any variably modified type). The other-parameter clause
(`strtol(tmp, &end, 10)` hands `end` a pointer into the array) and the
`sizeof` of a VLA type came from a sibling search and a security
review. Lit safe-c-core-snprintf.c holds the key, every route as a
negative, and the fmemopen key pinned lost; a gained bounds key on
`memset(p, ...)` after a `va_arg` VLA type, where the old prover
errors, is pinned there as a lowering gap (the size expression of a
`va_arg` type is not lowered). Census tmp.dOY9T3TETL ->
tmp.hogCAtRl9z: 6 lost keys gone in each ownership mode, none new,
gained keys and errors unchanged. Lean: `terminatedOrNeg_nonneg`,
`terminatedOrNeg_frame`, and BoundsCoreTerminated.lean's `snprintfQ_ok`
and `snprintfQ_unguarded_rejected`.

Design 21, 2026-12-19 (a stored 0; design 31 replaces `Stored` by the 0's
offset): a store of a constant 0 through an
address from one slot, with the store's own `bounds` proven (which is
the lemma's hypothesis that the stored cell lies in p's window, and
which an `__unsafe` store does not check), records `Stored` under the slot, beside design
20's `UnlessNegative{r}` in one map, and `terminated(p)` holds for p at
the slot's start with at least the slot's bytes. Any store into the
slot erases the entry (a store of 0 sets it again), `writes(any)`
clears every entry, and a typed `_Writes` row erases every `Stored`
entry and the entries of the slots it is passed. It closes
safe-c-libc-strings.c:14:17 and :14:39 (`char buf[8] = "hi"`) and
r_tokens.c:3:184 (`t[n] = 0`). Design attorney round 1 OVER-BUILT: the
draft's byte count, guard walk and kill by register argument cut
(counter-design K21). Surface compare (trigger c): a two-constructor
value over a `Term` per slot, since a `Term` leaves the call rule's
"store-made" test to a convention at the store site. Lean:
`Cond.terminatedOrNeg_store_zero`, and BoundsCoreTerminated.lean's
`storedQ_ok` (a store of 0) and `storedQ_one_rejected` (a store of 1).
Lit safe-c-core-stored-zero.c.
The census found a false gain at a4_nt_cl2.c:11:46: the lowering walked
`(char[2]){"ab"}`'s braced string as a list, storing the literal's
address and a 0; a braced string initializer now lowers as its string.
Design attorney round 2 MINIMAL; its `__unsafe` store finding closed by
the bounds test above.
