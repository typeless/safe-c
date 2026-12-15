# A terminator step through a field (design note, 2026-12-14)

Status: built 2026-12-14; parson 158 to 146, as measured (design
attorney: MINIMAL at round 2, after the `.` roots were cut; surface
comparison: C1). RED test run failing before each code change.

## Problem

static-bounds.md (Prover, the terminated-string paragraph) lets a local
null-terminated pointer `p` step once after a branch shows `*p` is not
the terminator. The fact is keyed by the local alone, so a pointer field
read through a pointer (`reader->p`) never gets it. parson's parser keeps
its cursor in `JSON_Reader`, passed by pointer to every parse function,
and steps it with `SKIP_CHAR(reader)` (`(reader)->p++`).

Count (Phase 0 rows, the `skip kind` line's "44 terminator steps"):
parson has 43 "does not step past the terminator" errors. A sweep of the
43 (scratchpad term/sites.tsv) puts 24 on `reader->p`; 22 of them follow
a test of `*reader->p` with no store or call between, 10 of those 22 in
`SKIP_WHITESPACES`, whose test is `isspace(...)`.

Measured with C1 (below) on the round 2 build: parson 158 to 146. It
closes 858, 863, 869, 872, 1050, 1053, 1075, 1091, 1102, 1121, 1124 and
1146, opens none, and no other port's count changes (census, all ports). Left on `reader->p`: the 10
`SKIP_WHITESPACES` steps (a true `isspace` does not imply a nonzero byte
to the prover, for a local either: its own row), 400 (`skip_chars`, a
loop of n with no test), and 1158 (a store between).

## Requirements (the corpus)

- R-count: closing-fact-gaps.md, Phase 2 onward: "An element is built
  when Phase 0 counts port sites it would close".
- R3: closing-fact-gaps.md: "If there needs a proof/fact, it should be
  provided by a dominating node (like a if control statement)".
- R6: closing-fact-gaps.md: "Lean first", for an element that keeps more
  facts.
- R-sound: static-bounds.md, Model: "Proven: recorded so CodeGen emits
  no check. Not proven: error with a note showing the check to add." The
  terminated-string paragraph states the kill rule this element keeps:
  "dropped for every pointer by a store anywhere except to a local ...
  and by any call other than a C library function that writes nothing.
  Only such a store or call could write the byte p points to."
- R-port: port-specification.md, class 4: "Two rewrites the prover can
  follow with no change in behavior, and no others".
- R-gap: closing-fact-gaps.md, Problem: a site with no check in the
  source is fixed by "a port edit that writes the check"; an abstraction
  gap, where "the domain cannot express the set", is "Fixed by stronger
  operators or a stronger domain".

## The element

The fact "the current element is not the terminator" is kept for a
pointer field of a path through a local pointer, as pathKey names such
paths for integer facts today (`r->p`, `r->a.p`; one `->`, from a local
or parameter whose address is never taken). It is set by the branches
that set it for a local, read by the step obligation, and ended by
everything that ends the local fact, plus any write of the pointer.
Stores through any pointer end every fact already, so a write of `r->p`
itself, of another field of `*r`, or of `*r` as a whole ends it.

Two kills are added, for local facts as well: a declaration of a local
whose address is taken or whose array becomes a pointer, and a compound
literal, each evaluated again after a backward `goto` while a pointer
reaches its object, end every fact, as a store to that object does. The
first closes a hole the rules had before this element: a local
null-terminated pointer to a `char buf[__null_terminated 2]` declared
again with `""` stepped past the terminator with no error (lit
`local_redeclared`, accepted with the kill disabled).

Paths of a local struct (`s.p`) are not keyed: no counted site needs
them (the five `unprocessed.p` sites take the struct's address), and the
Lean model covers cursors reached through a pointer only (R6). The cut
costs one test, that the path's local is a pointer.

The declaration kill is wider than needed: a local whose address is
taken anywhere in the function (`AddressTaken` is function-wide), or a
volatile one, ends every fact where it is declared, even before any
pointer reaches it. It costs no port site.

After round 23, probes found two holes in the shared path facts and one
more reach of the declaration hole, each fixed with a lit case run
failing first: pathKey refused a field declared volatile but not a field
read through a pointer to a volatile struct (the term fact and the
integer facts both proved after a test); a compound literal run again
killed no integer path fact (`*q`); the declaration hole reached the
strlen length too (`whole_after_redeclaration`, accepted with the kill
disabled); and round 24 found the integer facts kept across a declaration
of a local array that becomes a pointer (`r = t`), since the integer
kill tested only that the address was taken; a probe ran `a[9]`
(`deref_after_redeclaration`). Locals reached through a decayed array
count as reachable on both sides now (one answer since 2026-12-15,
static-bounds.md, What a call or store kills).

Lean: `safe-c-lean/SafeC/TermStep.lean` models cursor objects with
fields, reached through local pointers, a store, a call, or a
declaration or compound literal evaluated again as any change that keeps
every field terminated, and proves the rules sound (`sound`,
`steps_sound`). Four theorems show each kill and the field in the key
are needed (`need_step_kill`, `need_havoc_kill`, `need_setPtr_kill`,
`need_field_key`), as Bounds.lean's "Each rule is needed" section does.

## Candidates (encoding)

- C1: one fact set, `NonTerm`, keyed by (path, local), the empty path
  standing for the local itself. One set, one lookup, one kill by local.
- C2: `NonTerm` unchanged, and a second set `NonTermPaths` of (path,
  local) beside it, as `TermPaths` sits beside the local terminator facts.

The spike is C1. C1 and C2 accept the same programs; they differ in the
number of sets the join, the kills and the state's equality must each
name.

Surface comparison (trigger c): C1. With one set, every lifecycle
operation (join, widening, equality, the root kill, the kill of all, the
empty check) covers every fact by construction; C2 names the second set
at five sites, where an omission keeps a stale fact and accepts a step
past the terminator. C1's residual: the empty path must stay outside
pathKey's range (it is: pathKey returns no key for an empty path, and
every key starts with the local's address), and the local facts now go
through `terminatedOf`, checked by the unchanged local-fact tests. Not
taken here: folding `TermPaths` into the same set, which the comparison
found has the same lifecycle at the same five sites.

## Not taken

- A port rewrite: copying `reader->p` to a local cursor and back is not
  one of class 4's two rewrites. The index rewrite (a counted string, its
  length and an index in `JSON_Reader`) is one; it is not taken because
  these sites have their check in the source (the branch on `*reader->p`)
  and lack only a domain that names a field, which R-gap assigns to the
  prover, not to a port edit. It would change the 11 functions that take
  a reader and the 29 lines that read the cursor. cJSON's NUL walk (closed
  by an index rewrite, cJSON fourth edit) differs: its cursor was
  `__indexable`, and its errors were bounds errors the prover has no
  terminator fact for; parson's cursor is `__null_terminated`, its
  errors are terminator steps, and the fact existed for locals.
- The `isspace` fact (10 sites): a different fact (a library result's
  meaning), with an open question whether any locale may class 0 as
  space; its own row.

## Open for the review

- Whether the kill set is complete: are there writes of `*r`'s bytes
  that are not a store, a call, a write of `r`, or a declaration or
  compound literal evaluated again? Round 1 found the last two (the
  surface comparison and the attorney). The integer path facts reject
  both shapes (probes: `a[r->n]` after a test of `r->n`, with `r` moved
  to a declared struct or a compound literal that is evaluated again).
- The element has no row in the Phase 2 table of closing-fact-gaps.md;
  the count comes from a sweep in the scratchpad. The row is added with
  the build.
