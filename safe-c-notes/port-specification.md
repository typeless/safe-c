# Port specification: Phase 1 of closing the fact gaps (design, 2026-12-14)

Status: a design; built on puff, cJSON, inih and stb_image (their PORT.md, Static bounds), lwrb and parson examined. Phase 1 of
closing-fact-gaps.md. Line numbers are before the Phase 1 edits.

## Problem

The ports have 964 unproven sites (closing-fact-gaps.md, Phase 0 result).
The PoC goal is that count at 0 per port. Phase 1 writes the
specification the ports lack, with annotations the compiler already has,
and the checks the sources lack. It changes no compiler code.

## Requirements

All in closing-fact-gaps.md unless named.

- R1 (Measure of success): "The unproven count per port
  (`ports/census.sh`). A census line that changes ending is not progress
  unless a count drops."
- R2 (Phase 1): `_Pre`, `_Post` and `_Writes` in the port's types files,
  `_Invariant` in the source; "Sites with no check in the source get the
  check, as a port edit."
- R3 (Phase 0, Output, and Phase 0 result): the 305 `skip bounds` sites,
  pointers whose bounds the prover does not know, go to "a Phase 1
  annotation".
- R4 (Phase 1): "a `_Pre` on a public function moves it to the port's
  tests and harnesses, which must still build. A `_Pre` the callers
  cannot prove marks a site with no check in the source."
- R5 (Phase 0, "No Phase 0 item tells a parameter root with no bound
  apart from a site with no check in the source: Phase 1 does"): each
  site Phase 1 examines gets its outcome.
- R6 (Every phase): the gates, and "A review by a second model before
  each push."
- R7 (static-bounds.md, Progress): the unproven number counts "the
  port's library sources only: no tests, harnesses or benchmarks", and
  "a port moves to static mode when its count is 0".

## Edit classes

1. `_Pre`, `_Post`, `_Writes` in the port's types files, `_Invariant` in
   its source (R2); a `_Pre` on a pointer-to-function type goes where the
   type is declared, and each function converted to it carries the same
   `_Pre` (static-bounds.md, Contracts).
2. `__counted_by` (`__counted_by_or_null` for a nullable pointer) on a parameter, a field, a local or a function's
   result, in place of `__indexable`, `__bidi_indexable` or no attribute
   (R3); `__single` on a local that only ever holds one object (cJSON's
   `tail`: `__counted_by_or_null(1)` closes 5 of its 10 sites and opens 10,
   136 against 121). A contract cannot give a pointer bounds (static-bounds.md,
   Contracts: "Anything else is an error at the annotation (... a
   pointer)"), and `__counted_by` gives the count (static-bounds.md,
   Prover (phase 1), Sources). Sites of each kind: parameter `out`, stb_image.h
   3458; local `output_pointer`, cJSON.c 761, set from `ensure`'s result
   (cJSON.c 640); field `out`, stb_image.h 4743, read into a local at
   4955. The 305 are counted by the row the census line shows, not by
   the sites an attribute closes.
3. A check the source lacks, written in the source (R2). A check that
   can wrap (`a + n > b`, unsigned) is no check, and is rewritten in a
   form that cannot (static-bounds.md, Conditions: "The C test
   `if (off + 4 > n)` can wrap and proves nothing").
4. Two rewrites the prover can follow with no change in behavior, and
   no others: an index stepped in place of a pointer (ports/lz4/PORT.md, Static bounds) and
   a struct with an invariant built by an initializer (static-bounds.md,
   Invariants). 23 of the 305 step a pointer.

A site whose fact needs a prover change is left unproven, with its row,
also where the source implies the fact and a test that never fails would
close it (user, 2026-12-14: "leave those sites unproven for Phase 2"),
as evidence for Phase 2 (closing-fact-gaps.md, Phase 2: "An element is
built when Phase 0 counts port sites it would close").

## Acceptance

An edit is the smallest set of changes, from the classes above, that
lowers the count: without any one of its changes the count does not
drop as far (R1; static-bounds.md, Types files for a codebase: a
codebase "leaves its C sources as upstream wrote them"). An edit lands
when:

- the port's `unproven` from `ports/census.sh` drops and its `other`
  does not rise (R1, R7);
- each file that calls a changed function and that the ports gate builds
  with Safe C shows no new error under the census flags (R4). A `_Pre` on
  a function whose callers are not built with Safe C (puff's
  `test/diff.c` builds with plain clang) is not written: no caller proves
  it, so the site has no check in the source, and the check goes in the
  callee (R4: "the check goes in the callee or the callers");
- the gates pass (R6).

A second model reviews each push (R6). A port whose `unproven` and
`other` reach 0 moves to static mode (R7).

The gate builds the ports in runtime mode, where nothing relies on a
contract (static-bounds.md, Contracts), so it tests behavior, not the
contracts. lwrb has no build in the gate (test-ports.sh names it in a
comment only) and 6 `other` errors on atomics (static-bounds.md,
Progress), so it reaches static mode only after those.

## Ledger

Each port's PORT.md gets a "Static bounds" section, as heatshrink's and
lz4's have: per edit, the changes, the cause of each site, the sites it
closes, the sites it opens, and each site examined and left with its gap
row (R5). A site not examined stays in the Phase 0 table.

## Prerequisites by port

- Every port's first types file: `ports/census.sh` passes
  `safe-c/<source>.h`, but `test-ports.sh` passes one types file by name
  (parson's), so each new types file needs a line in the gate.
- stb_image (582 sites): its types file `safe-c/stb_image.c.h` restates
  `stbi_uc` and holds contracts on functions whose parameters name only
  it; the gate's builds and `test/run.sh` and `test/cve.sh` pass it. A
  contract on a function whose parameters name a struct type the header
  defines is written in `stb_image.h`, as lz4's are in `lz4.c`
  (ports/lz4/PORT.md, Static bounds). Measured 2026-12-14 with one `_Pre`
  on `stbi__extend_receive`: a types file read before the header cannot
  name `stbi__context` or `stbi__jpeg_scan`, which are typedefs of
  unnamed structs defined in the header (209 other errors, from `typedef
  redefinition with different types`); a types file that defines the
  macros and includes the header puts the contract after the function's
  definition (`gets a contract after it is used or defined`) and defines
  the implementation twice (190 other errors).
- inih: its types file is `safe-c/ini.c.h`, and `test-ports.sh` passes it
  to each inih build.

## Pilot: puff (measured on a copy)

Base: 25 unproven. One change at a time, then together:

| Change | Unproven | Closes | Opens |
|---|---|---|---|
| `_Invariant(incnt <= inlen)` on `struct state`, built by an initializer in `puff_n` | 29 | 137, 306 | 177:25, 178:26, 179:23, 180:23 (the stores at 177-180), 190:49, 194:18 |
| `s->incnt + 4 > s->inlen` as `s->inlen - s->incnt < 4` | 25 | | |
| `s->incnt + len > s->inlen` as `s->inlen - s->incnt < len` | 25 | | |
| the first two together (the edit) | 21 | 137, 177, 178, 179, 180, 306 | 190:49, 194:18 |
| all three | 21 | as the edit | as the edit |

Without the invariant the count is 25, without the `+ 4` rewrite 29, so
the edit is the first two; the third adds nothing and is not made. The opened sites and
190's two accesses follow `inlen - incnt >= len` and `while (len--)`, a
sum of two variables (the octagon row). 474 needs `outcnt <= outlen`
only while `out != NULL`, which `_Invariant` cannot state: with
`out == NULL` puff counts the output and `outcnt` passes `outlen`.
puff's differential test (20,000 cases) gives the same results as the
original on the edited copy, and the gates pass with the edit in the port.
