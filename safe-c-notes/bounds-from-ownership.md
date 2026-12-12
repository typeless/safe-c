# Bounds facts from the other Safe C checks (possible enhancement)

Status, 2026-12-12: an idea from a design discussion. It is not part of the
static-bounds PoC, and nothing here is built. The first step is the
measurement under Open questions.

## Where facts are used today

- The prover makes and uses its facts in one Sema pass for each function:
  `checkSafeCStaticBounds`, called from `AnalysisBasedWarnings.cpp`.
- The pass writes one verdict for each access to
  `ASTContext::SafeCBoundsVerdicts`. CodeGen leaves out the check of an
  access whose verdict is `Proven` (`safeCSkipBoundsCheck`, `CGExpr.cpp`).
  No fact reaches LLVM.
- The pass needs only that verdict (and the reason, for the error text). A
  dropped fact can turn a proof into an error, never an error into a proof.

## The facts that need alias information

The prover tracks two kinds of value:

1. Integer locals whose address is never taken (`intVar`). No pointer can
   write them, so they need no alias information.
2. Field paths such as `p->len`, and integers read through a local pointer
   (`*p`): `VarInfo::Path` and `VarInfo::Deref`.

A fact on a path lives only while nothing can overlap the path
(static-bounds.md, "What a call or store kills"). A call outside the known
C library functions kills every path reached through a pointer. A store of
a scalar kills the integer paths, except the fields of a local struct whose
address is never taken, a fresh object, and a field an `_Invariant` names.
Alias facts would let more path facts live across calls and stores.

## What the other checks guarantee

| Check | Where it runs | What it guarantees | Use for bounds |
|---|---|---|---|
| Ownership (`_Owned`, `_Take`, `_View`, borrows) | ClangIR, after the bounds pass; on with `-mllvm -safe-c-ownership` (`ExecuteCompilerInvocation.cpp`) | An owned pointer moves. A borrow is `noescape` by default. A free or a realloc ends the borrows derived from it. | Used already: with ownership on, a pointer passed to an unknown call does not escape (`ownershipChecked()`, `SemaSafeCBounds.cpp`). It does not say that no other pointer writes `p->len`. |
| `_Invariant` | the bounds pass | A field fact, checked at every write to the field | The sound way to state a fact on memory today |
| `_Exclusive` borrow | designed in m2-ownership.md (rule 5; Lean correction 2), not in `safec.h` | An exclusive argument is disjoint from every other argument of the call | Covers ownership changes (free, realloc, owned-field writes) only, not ordinary writes |
| Clang lifetime safety (loans, origins) | off under `-fsafe-c` (`SemaLifetimeSafety.h`) | In Safe C++ mode, the fork's checker ends a borrow at a write to an overlapping path (`safeCXXInvalidates`, `LifetimeSafety/Checker.cpp`) | The rule bounds needs, but for Safe C++ only. `safeCXXMayOverlap` treats two parameters as disjoint; that holds only if each call site is checked, which nobody verified. |

## The enhancement

**Rule to add to the language:** exclusivity for writes. A write through one
pointer and a live borrow of an overlapping path cannot exist at the same
time (Rust's "shared or mutable, not both"), and a violation is an error.

**What the prover gets:** a fact on a path reached through a borrow `b`
lives across every call and store that does not use `b` or a path derived
from `b`, while `b` is live.

**When the bounds pass may assume another check's guarantee:**

- The other check rejects every violation, so a violation stops the build.
  The order of the two checks does not matter, because both must pass
  before an object file exists. The existing `ownershipChecked()` use
  follows this rule and is weaker when ownership is off.
- A fact that depends on the guarantee is dropped where control enters
  `__unsafe` code, a system header, or a library call that no types file
  describes. The other check does not look there.

## Related: which facts are relevant to an access

For each access, the relevant facts are its backward slice over the program
dependence graph: the data dependence and the control dependence of the
access's variables (Weiser 1981; Ferrante, Ottenstein and Warren 1987).

- Control dependence comes from the post-dominator tree: Clang has
  `CFGPostDomTree` and `ControlDependencyCalculator` (`Dominators.h`).
- Data dependence comes from reaching definitions. Clang has no pass for it.
- The slice can be too large, but it never misses a relevant fact. Over
  paths, the data dependence needs the alias facts above.
- Use: keep in a flag's guard set only the facts in its slice, which bounds
  the cost of guard sets (guarded-facts.md, Cost). Known techniques:
  variable packing (Astrée) and the online split of a bound set into
  independent parts (Singh, Püschel and Vechev 2015).

## Open questions

1. How many unproven sites in the ports and the corpus are path facts that
   a call or a store killed? That count decides whether the enhancement is
   worth a language rule.
2. Does Safe C++ check at each call that a mutable borrow argument does not
   overlap another argument? `safeCXXMayOverlap` depends on it.
3. Can the exclusivity rule reuse the `_Exclusive` design and its Lean model
   (`safe-c-lean/OWNERSHIP.md`), or does it need a new rule for writes?
