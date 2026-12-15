# A bounds prover on ClangIR (investigation)

Status, 2026-12-15: an investigation of the prover at 9f41191, whose line
numbers and set names the sections up to Verdicts use; candidate A was
then approved and built (Decision and build). It answers the
user's question "if we make the prover work on the CIR level, the
structure of data and control flow seem more explicit. Am I missing
something?" and "lets investigate a CIR design for the prover".

## Problem

The prover (`SemaSafeCBounds.cpp`, 8,902 lines) reads the Clang CFG. Three
functions sort each CFG element by what it writes: `transfer` (integer
and pointer facts, :5882), `nonTermAfter` (string facts, :4930) and
`writtenLValue` (:3499, used at :6369). Which locals a
pointer may reach is three sets, each an open list of the forms that
escape: `AddressTaken` (`&x`, Collector), `ArrayEscaped` (an array that
decays other than to be subscripted, `findEscapes`) and `State::Escaped`
(an address stored in memory). Each kill site tests the sets it names.

Four soundness faults were fixed on 2026-12-14 and 2026-12-15 (6c17ae2,
9f41191), and the surface comparison of this note found two more at
9f41191, not fixed (programs in the session scratchpad `sc-probe`;
the struct assignment run with plain clang reads index 9 of `a[4]`):

| Fault | Kind |
|---|---|
| a string pointer stepped past the terminator after a local array was declared again (`local_redeclared`, 6c17ae2) | the `nonTermAfter` declaration arm asked no escape answer (it called `dropString(VD)`) |
| a fact on `*r` kept across an initialized local array declared again (`deref_after_redeclaration`, 9f41191) | the same, in `transfer`'s `DeclStmt` arm |
| a fact on `*q` kept across a compound literal run again (`deref_after_literal`, 9f41191) | no arm: the element killed nothing |
| facts on `r->n` with `volatile struct box *r` (`volatile_pointee`, 9f41191) | `pathKey` tested the field's declared type, not the access type |
| a fact on `*p`, `p = s.arr`, kept across `s = o` (open at 9f41191) | the assignment arm kills a bare local's paths only when `isLocal` is false, and `isLocal` does not read `ArrayEscaped` (:6025, :1718-1723) |
| `deref_after_redeclaration` with a union holding the array (open at 9f41191) | `localRoot` returns null through a union member (:4717), so `findEscapes` records no escape (:4750) |

Four are an escape answer that says "private" for a local that escaped:
a kill site that asked one set and not the other, or a list of escaping
forms that missed one. One is a missing element, one a qualifier read
from the wrong type. A default arm that kills for an unlisted element
reaches one of the six.

## What CIR shows (measured 2026-12-15, build at 9f41191)

- The driver builds CIR for `-fsafe-c` today: it turns on the ownership
  check (`Clang.cpp:8398-8403`; the cc1 default is off,
  `ExecuteCompilerInvocation.cpp:206-208`). That check
  (`SafeCOwnership.cpp`, 4,192 lines) builds CIR after Sema, flattens it
  (`FlattenCFG`, `GotoSolver`, verifier off for jumps past a
  declaration), checks it, and throws it away. It runs only when Sema
  gave no error (`SafeCOwnership.cpp:3937`). The census turns it off
  (`-mllvm -safe-c-ownership=false`).
- It reads annotations from the AST, not from CIR: records by CIR type
  name (`Records`), `AnnotateAttr` (:299), and a source-range walk from
  an `mlir::Location` back to a `SourceLocation` (`sourceOf`, :3912). A
  bounds extension of the CIR dialect is one option, not a precondition.
- Nine of the ten port files give CIR with `-fsafe-c
  -fsafe-c-bounds=runtime -fclangir -emit-cir`, with no NYI error. lwrb
  stops on its 6 atomics errors (static-bounds.md, Progress). cJSON
  21,185 lines, parson 22,700, stb_image 49,035, lz4 18,664.
- The four fault shapes are explicit in CIR: the declaration and the
  compound literal are a `cir.store` into their own `cir.alloca` (hoisted
  to the entry) after the `again` label; the volatile read is `cir.load
  volatile`; the decay is a `cir.cast array_to_ptrdecay` use of the
  alloca. An escape is any use of an alloca other than as the address of
  a load or store, one rule with no list of escaping forms.
- 55 op kinds occur in the nine files (`func` and `global` among them).
  Those that write memory: `cir.store` (6,965), `cir.call` (2,214),
  `cir.libc.memcpy` (67), `cir.libc.memset` (34), `cir.libc.memmove`
  (4), `cir.copy` (2). Calls declare no memory effects, so the C library
  lists stay.
- CIR erases every bounds: `__counted_by` parameters are `!cir.ptr`, and
  `VisitBoundsCheckExpr`, `GetBoundExpr` and the pointer promotions emit
  a plain pointer (`CIRGenExprScalar.cpp:293-345`). No obligation and no
  count reaches CIR. Only `AnnotateAttr` survives (`#cir.annotation`).
- Verdicts reach code by AST node: `ASTContext::SafeCBoundsVerdicts` maps
  `const Expr *` (`ASTContext.h:3375`); classic CodeGen skips a check
  whose verdict is `Proven` and fails the build on a check the prover
  never saw (`CGExpr.cpp:1794-1822`). The 12 access kinds get a verdict;
  the 4 contract kinds only an error (`record`, :7661-7668). CIR with
  bounds is never lowered (`ExecuteCompilerInvocation.cpp:68-79`).
- A location does not name an access: `CIRGenFunction::getLoc` uses
  `getPresumedLoc`, the expansion point, so every access in one macro
  expansion (parson's `SKIP_WHITESPACES`, stb_image's macros) has the
  same line and column.
- The prover's parts: `Term`, `Bounds`, join and widening at 80-506,
  with `State` keyed on `const VarDecl *` (:212-267); contract reading
  and `OblKind`/`Obligation` at 507-1237; `Collector` at 1238-1475;
  `Analyzer` at 1476-7655, which holds transfer, proof, `report` (:7198)
  and `reportContract` (:7447); `record` and `srcText` after it. 17
  files outside `clang/lib` quote "Safe C cannot prove".
- R2's "SSA form for locals" (CIR's mem2reg would give it) has no
  counted site (closing-fact-gaps.md, table row "SSA form for locals |
  bookkeeping | none counted").

## Requirements

- R1 (closing-fact-gaps.md, Requirements): the unproven count per port is
  the progress number. An element is built when Phase 0 counts sites it
  would close (closing-fact-gaps.md, Phase 2 onward).
- R-sound (static-bounds.md, Gates): holes 0; the ASan audit of accepted
  programs catches a prover bug.
- R-class (the user's working rule "Fix the class, not the instance",
  global CLAUDE.md): a confirmed cause is a hypothesis about every site
  sharing it; one fix at the enforcement point beats N patches; fixing
  the siblings is the user's call, finding them is not. `|| ArrayEscaped.count(VD)`
  was added at :4938 by 6c17ae2 and at :5890 by 9f41191, and :6025 still
  lacks it (`git blame`): the same correction repeated at kill sites.
- R-model (static-bounds.md:14-15, decided 2026-12-03 by the user): the
  prover is a front-end analysis in Sema over the Clang CFG, run from
  AnalysisBasedWarnings so `-fsyntax-only` runs it.
- R-text (closing-fact-gaps.md, Requirements, constraints): an unproven
  access is an error that names the check to write.
- R-verdict (static-bounds.md:102-104): CodeGen keys each check on the
  innermost expression it emits.
- R6 (closing-fact-gaps.md): a Lean proof before an element that keeps
  more facts. TermStep.lean:7-8 assumes the prover counts every other
  element as a havoc, a classification the Lean file cannot check.

## Candidates

- **A. Sema, closed.** One escape answer in place of `AddressTaken` and
  `ArrayEscaped`, asked by every kill site and by `isLocal`.
  `State::Escaped` stays: it is per state, and the terminator kills use
  it through `Objs`. Each of the three sorters dispatches on the
  statement class; a class not on a reviewed list of classes that write
  nothing kills every memory fact. The volatile test on the access type
  is built (9f41191).
- **B. A prover on CIR.** CIRGen emits one marker op per access
  obligation (12 kinds), with an identity that maps to the `Expr` and the
  operands the proof needs (pointer, index, count or terminator, as
  `-fbounds-safety` CodeGen evaluates them). The prover runs on the
  flattened CIR, sorts ops by a closed list, treats any non-address use
  of an alloca as an escape, and hands failures keyed by `Expr` to the
  existing report code. `State`, keyed on `VarDecl`, needs an alloca to
  `VarDecl` map; contracts come through `CondReader`; the `Analyzer`
  transfer and proof are rewritten.
- **A′. Sema, closed, as values** (proposed by the surface comparison).
  A, plus: one total function from a CFG element to its write effect, a
  closed sum (none, reviewed; a store to a region of a type; a call;
  unknown), default unknown, replacing the three sorters; one kill
  function from an effect to every fact family (paths, terminator
  ghosts, call frames, strings), in place of the
  ten kill and drop functions the sorters call (:4862 to :5655); and the escape answer with default "escaped": a local is
  private only when every reference sits in a reviewed use (load, direct
  store, `.field` chain through a struct or union, subscript base). Not
  described yet: where the value half of `transfer` (assignments,
  increments, declarations) goes, what a store effect carries (the
  storage key, the root, the fresh target), and where the libc lists
  and `_Writes` sit under `call`.
- **C. Sema prover, kills from CIR.** The Sema prover keeps obligations,
  proofs and text, and asks CIR which memory each CFG element writes. A
  sound link needs per-node identity as in B, since a location is not
  unique under a macro.

## Costs

| | A (and A′) | B | C |
|---|---|---|---|
| Faults of the six its structure reaches | A: 5 of 6 (the union needs `localRoot` to look through a union member, as `markAddressTaken` does at :1316-1317); A′: 6 of 6 | 6 of 6 | 2 of 6; 6 of 6 if it also takes the escape answer from CIR |
| CIRGen change | none | a marker op per access kind, with counts and terminators CIRGen now erases | identity per CFG element |
| Prover code rewritten | the escape sets and the two sorters' dispatch | transfer and proof in `Analyzer`, most of 1476-7655 | the kill half of `transfer` and `nonTermAfter` |
| R-model | kept | reversed (a user decision) | kept for proofs |
| R-text | unchanged | report keyed by `Expr` kept; names of terms rebuilt from allocas and `get_member` names | unchanged |
| R6 | the element list in TermStep.lean's assumption | correspondence argued per op | per op, for kills |
| R1 count | none closed; an over-kill can open sites | none closed; a file with another Sema error (lwrb, zlib) gets no count, since CIR is not built after an error | none closed |
| Verdict timing | unchanged | the ownership consumer builds CIR in `HandleTranslationUnit` (`SafeCOwnership.cpp:3935-4016`) and is first in a `MultiplexConsumer` (:4180-4183); classic CodeGen emits each external function at its `HandleTopLevelDecl` (`CodeGenModule.cpp:5428`, `ModuleBuilder.cpp:193-206`), before a CIR verdict exists | the same |
| Unproven equivalences added (surface comparison) | 0 | 6, two of them one bridge per obligation kind (marker to `Expr`, marker operands to the values CodeGen checks) | 4 |
| Proof is about | the Clang CFG | CIR, while classic CodeGen emits the code | both |

## Verdicts

Surface comparison (A, B, C as first written, plus A′): A′, by rule 3: with an unreviewed keep unrepresentable in A′, B and C,
A′ adds no unproven equivalence, C adds 4 and B adds 6. Among A, B and C
as first written, A won only on totals, and its count included the two
sites wrong today. The residual A′ keeps: the law that "unknown" kills a
superset of every other effect; a proof of each reviewed no-write class
and private use; the Clang CFG against classic CodeGen; the libc lists.
It did not compare A as rewritten (one escape answer, a closed default
in each sorter) with A′.

Design attorney, round 2: one escape answer asked by every kill site,
and a closed default for an element no list names, are justified over
the next patches by R-class. B is over-built against A (B's counter-design
is A). A′'s effect sum and single kill function, a default "escaped"
over reviewed uses, and folding `State::Escaped` are charged: the six
faults do not require them. Choosing A′ over A is a trade (one type
and four states against one classification site in place of three).

## Decision and build

The user approved A on 2026-12-15 ("unified escape answer (A) approved").
Built in two steps. First, one escape answer: the Collector's walk records
every local a pointer may reach (an address taken, an array that decays
other than to be subscripted, through `.` members of structs and unions),
and every kill site asks `pointerReaches`. This diverges from A as written
in one point: `isLocal` does not ask the answer. With the decay folded in,
`remove_tmp` (safe-c-static-bounds-accept.c:323, static-bounds.md,
`snprintf` into a local byte array) lost its terminator fact, since a
decayed array would no longer be tracked; `isLocal` stays the question
whether a local's facts live in the state, and `pointerReaches` the
question whether a store or call may write it. It closes both open faults
and opens no port site (census 739). Second, the closed default: one
predicate, `unknownWrite`, true for a CFG element of a class no sorter
names and not on the reviewed list of classes that write nothing; the
three sorters kill everything for it. The list came from logging every
element that reached no arm over the lit suite, the ports and the corpus
(89 class and operator keys); the writers among them were `AtomicExpr`
(110) and `VAArgExpr` (6), and an atomic store was a hole (two lit
cases). Census 739 after both steps.

A review of both steps found two more forms of the same class, each
fixed with a lit case run accepted first. The store and call
kills kept a path in a local's own storage when the root was not a
pointer, without asking the escape answer, so `t->n` of a local array of
structs `t` held across `set(t, k)` and across a store through
`q = &t->n`; both now ask `privatePath`, which asks `pointerReaches`. And
the Collector's walk skipped every `sizeof` operand, though a
variable-length array type in one has its size evaluated: `r = t` in
`sizeof(int[(r = t, n)])` was no escape (the path keep test is older
than A; the `sizeof` gap was A's: `findEscapes` walked a `sizeof`'s
children, which are its operand expression and the size of a VLA type
written directly, and the Collector's walk returned at every `sizeof`;
9f41191 rejects both programs); the walk now visits those size
expressions, as the CFG adds them (a `sizeof` of a type, through array
types written directly: `FindVA`, CFG.cpp); visiting more (a pointer
to an array, `_Alignof`) made obligations the CFG never reaches,
rejected as unknown bounds. Census 739.

Expressions in a variably modified type, found by the second review.
CodeGen evaluates them where a `sizeof` or `_Countof` operand, an
explicit cast, a declaration, a typedef, a compound literal, a `va_arg`
or a parameter has such a type (the `EmitVariablyModifiedType` callers);
the CFG holds only the sizes of VLA types written directly, so the
prover sees no other side effect there. `unknownWrite` named
`UnaryExprOrTypeTraitExpr` and casts as writing nothing, which was A's
error: a store `*p = 9` in `sizeof(vl[(*p = 9, 0)])` (with
`int vl[n][n]`) kept `*p`'s fact. Such an element now kills every
memory fact when an expression CodeGen evaluates there has side effects,
counting the variably modified types and the inline assembly nested in
it, which `HasSideEffects` skips (deref_after_asm_in_vla_operand,
deref_after_store_in_vla_operand,
deref_after_store_in_vla_typeof, deref_after_store_in_nested_vla_sizeof,
deref_after_store_in_nested_vla_operand);
`int vl[m]` keeps them (field_after_vla_declaration); census 739. Safe C
refuses the cast, `va_arg` and parameter forms that carry an
expression with side effects, before the prover. `HasSideEffects` counts a
call to a `pure` or `const` function as free of effects, so such a call
there keeps the facts; Safe C refuses a definition of such a function
that writes memory, and an external one is trusted. A decay or an address
taken in a `sizeof` operand of such a type is an escape: the walk
records both there and classifies no obligation.

Closed by a rule (2026-12-15, user decision): with static bounds, Safe C
rejects a write (assignment, increment, a call, `pure` or not, an
atomic operation, `va_arg`, inline assembly) or a jump (`goto`,
`return`, `break`, `continue`) in an expression that a variably
modified type makes CodeGen evaluate, outside the sizes of the arrays a
declaration's or a `sizeof`'s type is directly made of, which the CFG
holds; in `__unsafe` code too (safe-c-vla-type-write.c). Before it,
these were accepted and went out of bounds at run time:

```c
int f(int n) {
  int a[4] = {0, 0, 0, 0};
  int i = 0;
  if (n < 1 || n > 4) return 0;
  int vl[n][n];
  unsigned long sz = sizeof(*(i = 9, vl));
  (void)sz;
  return a[i];
}
```

- a write of a local or a parameter there (`i = 9`; `n = -5` breaking a
  `_Post(n > 0)`), which no memory kill reaches;
- an address taken or an array decayed there outside a `sizeof` operand,
  in any `typeof`, typedef, `_Countof` or `sizeof` of a type
  (`typeof(vl[(r = &t[0], 0)]) row;`), which no escape walk reaches, so a
  redeclared `t` kept `*r`'s fact;
- a `goto` out of a statement expression there, which the CFG does not
  hold, so a fact from the skipped path held after the label.

Measured on a throwaway build before the rule: clearing every fact at
such an element rejects the local writes but not the escapes (with
`int *__single r` the loop form stays accepted); the rule fires on no
port and on 19 corpus programs that were rejected already. A volatile
read is not a write there. With run-time bounds every access keeps its
check, so the rule does not apply. The memory kill and the escape walk
above stay as a second line behind the rule. An access there is
accepted by `-fsyntax-only` and fails at code generation ("unproven
bounds check reached code generation"). The offsetof index and block
bodies, which the walk also skips, are refused by Safe C elsewhere.

## Not taken

- An oracle gate that checks each writing CIR op against a CFG element
  that killed: no requirement asks for it, and the prover keeps facts
  across stores to unreachable locals by design, so the gate would need
  the escape answer too.
- An unlisted element as an error (core-subset.md rule 8): that note is
  an unbuilt ownership proposal; an error would reject accepted programs
  for an element that writes nothing.

## The two open faults

At 9f41191 (`clang -fsafe-c -fsyntax-only`), both are accepted; the
second is `deref_after_redeclaration` (safe-c-static-bounds-reject.c)
with `union U { int arr[2]; int x; }` for `s0` and `t` and `r = s0.arr`,
`r = t.arr`. The first:

```c
struct S { int arr[2]; };
int struct_assign(struct S o) {
  int a[4] = {0, 0, 0, 0};
  struct S s = {{0, 0}};
  int *p = s.arr;
  if (*p < 0 || *p >= 4)
    return 0;
  s = o;
  return a[*p];
}
```

Siblings of the `s = o` fault probed at 9f41191: `s = make()`,
`s.in = o.in` with `p = s.in.arr`, and `u.x += 9` with `p = u.arr` are
rejected. A `strlen` length across `s = o` was not probed to the
assignment (the probe failed earlier).

## Open

- The sibling inventory R-class asks for: the statement classes that
  reach the three sorters, and the forms the escape lists do not name
  (the union member is one), on the lit suite, corpus and ports; and how
  many sites A's default arm opens (R1).
- What "escaped" does to tracking: `isLocal` gates both, so one answer
  touches static-bounds.md's rules for fields of a local struct whose
  address is never taken and for a local byte array passed to
  `snprintf`.
- R1 says an element is built when Phase 0 counts sites it would close;
  A closes none. A is a soundness fix, which the gates (holes 0) require,
  not a counted element.
- Whether CIR and classic CodeGen order unsequenced operands the same
  way (the user left unsequenced code accepted); the Sema CFG has the
  same question.
- Two front-end crashes the rule's review found (2026-12-15, at
  bda9625; not caused by the rule, the stacks are in Sema before the
  checker), each with `int a[4];` and `int i = 0;` in `f(int n)`:
  `int vl[n][n]; sizeof(vl[__builtin_memset(&i, 9, 4) != 0])` crashes
  in `TreeTransform<FieldRebinder>::TransformOffsetOfExpr`, reached from
  `TransformToPotentiallyEvaluated`; `int (*q)(int x[(i=9,n)]) = 0;`
  crashes in `Sema::ActOnPopScope` (`DiagnoseUnusedButSetDecl`).
