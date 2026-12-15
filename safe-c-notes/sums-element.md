# Sums and loop invariants: the R7 element (design note, 2026-12-15)

Status: built 2026-12-15 (C4, static-bounds.md, Loop invariants);
reviewed 2026-12-15 (design attorney: OVER-BUILT), then cut by a
measurement (Step through a difference, below). The user approved
building R7 together with sums of variables (2026-12-15, "go ahead" on
"build it with sums, because alone it closes only 1 site"). Decision:
C1, C2 and C3 are dropped; C4 is built with `_Pre`'s condition forms
and no new one. The three-value form the review kept for puff 190:35
and 190:49 is dropped: those sites, and 194, close with no invariant
once the step past a bound read through a difference proves. "Sums of
variables" is read as the sums the counted sites need; the user can
reverse that reading.

## Step through a difference (2026-12-15)

The surface comparison (below) measured puff 190:35 and 190:49 closing
with a bare local in the loop body and no invariant. Traced with
dumps of the prover state at each block (temporary, not committed):

- Straight line: after `inlen - incnt < len` and `len >= 1`, the store
  `incnt + 1` was taken to wrap. `fits`, for a type too wide for facts,
  accepted `x + c` only with a direct fact `x - y <= -c`, and the fact
  here is on the derived variable `inlen - incnt`.
- Loop: the head's join drops the direct fact `incnt <= inlen` (the back
  edge holds `incnt - inlen <= 1`), so in the second pass `fits` had no
  `y` to try, and the store killed the derived variable.
- `fits` now asks `proveLE(x + c, y)` for each `y` that a fact bounds `x`
  by or that shares a derived variable with `x`.

With the test at 184 rewritten (class 3), puff goes 16 to 13 (190:35,
190:49, 194), and the evidence below on locals and on `in[incnt + 1]`
no longer holds: both prove. `sumBelowVar` takes its candidates the
same way except the derived variables over a part; two probes found no
program that needs them there.

## Surface comparison (2026-12-15)

Verdict (surface-compare agent, trigger a and c):
- The statement: an attribute on a null statement (A), over a new
  keyword and statement class (B), by fewer unproven equivalences: B
  parses the struct form a second way, edits 13 header copies and about
  19 files, and adds two allow-lists. A builtin call (C) is not possible
  with the one macro name. A needs `SubjectList<[Struct, NullStmt],
  ErrorDiag>`, a case in the statement attribute handler, and the
  attribute added to the CFG, else the invariant is neither proven nor
  assumed with no diagnostic.
- The grammar: a third value only for the loop kind (G2) over a third
  value for every kind (G1), whose handling would be repeated at 9 sites,
  2 of them soundness sites. Moot after the measurement above: the loop
  kind takes the two-value forms.
- The loop kind's operands: locals and parameters the prover tracks
  (not volatile, not atomic, address not taken), a path of fields from a
  local or a parameter, constants. A global, two arrows, a local whose
  address is taken and an array element are not kept, so they are
  refused.

## Review result

The attorney's report (round 1) charged:
- C1 (kept sums from tests): the prover keeps a test on `a - b` against
  a third value today (`diffTemp` returns the derived variable); a test
  on `a + b` serves only puff 184 and 187, unsigned sums that can wrap,
  which port-specification.md's class 3 rewrites; no S1 site has a field
  held by another variable; the loop join suffices once the relation is
  proven at the body top.
- C2 (octagons): closing-fact-gaps.md's row "Sums of two variables, `x +
  y <= c`" counts no site, and S1's relation has three values.
- C3 (scaled derived variables) and the struct invariant S2 needs:
  `_Invariant(num_bits <= 32)` on `stbi__zbuf` takes stb_image from 412
  to 417 (it opens the writes at 4249, 4259, 4278, 4292 and 4306); with
  a stand-in that closes 4475 and 4482, 415.
- The choice of C1 over C2 had no requirement or verdict behind it.

It cleared C4 (the statement, the proof on each arrival, the assertion
after, and `_Pre`'s comparison forms, entailed by R7) and the Lean
statement of the cut rule (R6).

Counted sites, each probed with the stated relation proven at the body
top and then assumed:
- stb_image 5209: 412 to 411, no new error.
- puff 190:35 and 190:49: 16 to 14, no new error, with the test at 184
  in the form `s->inlen - s->incnt < len` (class 3) and the invariant
  `len < s->inlen - s->incnt`, three values, which `_Pre`'s grammar
  refuses ("each comparison in a _Pre may relate at most two values").
- Not closed by any candidate: puff 190:13 (`outcnt <= outlen` holds
  only while `out != NULL`, PORT.md), puff 194 (`s->incnt += len` fails
  where `s->incnt = s->incnt + len` proves; not a loop site), stb_image
  4475 and 4482 (net +3 today).

Corrections the report made to the problem below: S1 holds 2 supported
sites, not 4; with `unsigned long` counters (puff's types),
`in[incnt + 1]` and `incnt++; in[incnt]` prove after the difference
test with no named difference, and with `unsigned` or `int` counters
none of the three forms proves.

Open after the review: the surface comparison of the new annotation
form (closing-fact-gaps.md, Phase 2 onward), and R7's "at the top level
of the loop body" and "no `goto` around it", which C4's text omitted.

## Problem

Unproven sites whose fact relates three values, or two values with a
scale, recounted at 56d253b (census 728) after the shift step refuted
the R7 count's reading of puff 716 and 732 (closing-fact-gaps.md, R7
count):

- S1, a difference that two counters step through, 4 sites. puff 190:13
  `s->out[s->outcnt++]`, 190:35 `s->in[s->incnt++]`, 190:49 and 194 (the
  invariant `incnt <= inlen` after `s->incnt++` and `s->incnt += len`).
  The tests before the copy, `s->incnt + len > s->inlen` and
  `s->outcnt + len > s->outlen`, give `len <= inlen - incnt`; `while
  (len--)` steps `len` down and `incnt` up together.
- S2, a scaled sum, 2 sites, conditional. stb_image 4475 and 4482
  `header[k++]`: `a->num_bits + 8*k <= 32` while `num_bits -= 8` and
  `k++`. Not isolated: `num_bits` has no bound at entry (no invariant on
  `stbi__zbuf`), so the sites also need `_Invariant(num_bits <= 32)` on
  the struct, which every store must prove.
- S3, a fact from an earlier pass, 1 site. stb_image 5209
  `palette[i*4+3]`: `pal_len <= 256` on the PNG chunk loop (R7 count:
  closes 418 to 417 as a check at the loop top).

Evidence on what the prover does today (scratch copies, 2026-12-15):

- After `if (incnt > inlen) return; if (inlen - incnt < len) return;
  if (len < 2) return;`, `in[incnt]` proves, but `in[incnt + 1]` does
  not, and neither does `incnt++; in[incnt]`. Naming the difference
  first (`unsigned d = inlen - incnt;`) makes `incnt++; in[incnt]`
  prove. The same rewrite in puff closes none of S1: the fields and the
  loop lose the relation as well.
- `while (len--) sum += in[incnt++];` with locals and the same tests:
  not proven.
- The domain (SemaSafeCBounds.cpp): facts `X - Y <= C`; derived
  variables for `X + c*Y`, c = 1 or -1 (`derived`), which `shift`
  moves with their parts and `kill` drops with them; `assertLin` keeps
  forms of one or two variables; `provePairs` substitutes a derived
  variable for its definition.

## Requirements (the corpus)

- R1 (closing-fact-gaps.md, Requirements): the unproven count per port
  is the progress number.
- R2 (closing-fact-gaps.md, Requirements): the element list includes
  "octagons or zones on small variable packs" and "user loop
  invariants (R7)".
- R3 (closing-fact-gaps.md, Requirements): a fact comes from a
  dominating node in the source.
- R6 (closing-fact-gaps.md, Requirements): a Lean proof before an
  element that keeps more facts.
- R7 (closing-fact-gaps.md, Requirements): `_Invariant(cond);` at the
  top level of a loop body, proven where it is written on each arrival,
  then assumed there.
- User decision (2026-12-15): R7 is built together with sums of
  variables.
- C (closing-fact-gaps.md, Constraints): proofs come from the source
  only; an unproven access is an error that names the check to write.
- G (closing-fact-gaps.md, Phase 2 onward): holes at 0, the ASan audit,
  and a one-past variant for each newly accepted corpus program.

## Candidates

- C1. Kept sums from tests: a test on `a - b` or `a + b` against a third
  value keeps its relation as a fact on the derived variable for `a - b`
  (`a + b`), created at the test; the derived variable survives a field
  store's kill when another variable holds the field (`killVar` does
  this for a local), and a loop join keeps its facts (`defineDerived`).
  Closes S1 if the loop join and the field paths keep the variable;
  closes nothing in S2 (scale 8) or S3.
- C2. Octagon facts: the domain keeps `±X ±Y <= C` for every pair, by
  the doubled-variable encoding (each X as X+ and X-, a fact on a sum as
  a difference). Replaces derived sums of two variables; a relation of
  three values still needs a derived variable. Closes what C1 closes and
  sums of two variables that no test names.
- C3. Scaled derived variables: `derived(X, Y, k)` for a constant k
  written in the function, so `num_bits + 8*k` is a variable that the
  two steps leave unchanged. Closes S2 with the struct invariant; the
  products element's C1 (products-element.md) has the same need.
- C4. R7: `_Invariant(cond);` as a statement; the prover proves `cond`
  on each arrival and asserts it after. `cond` takes the forms a `_Pre`
  takes. Closes S3 alone; with C1 or C3, a relation the prover cannot
  find itself (S1 or S2 stated by the user).

## Open for the review

- Whether S1 (4 sites, one port) and S3 (1 site) justify C1 and C4 now,
  with S2 left until its entry bound is isolated.
- Whether C4 needs any candidate beyond itself: R7 is a standing
  requirement, and with only C4, S1 and S2 can be stated but not kept
  (the domain cannot hold the stated relation).
- The Lean statement each candidate needs (R6): C1 the transfer of a
  derived difference through a step of each part and a join; C3 the
  scaled form; C4 the cut rule (an invariant proven on each arrival
  holds there on every pass).
