# Products: the first Phase 2 element (design note, 2026-12-14)

Status: reviewed 2026-12-14 (design attorney: OVER-BUILT). Nothing is
built. Decision, from the review below: C2 and C3 are dropped, C1 is
kept as the constant-factor element, and its count is at most 11 sites,
so it follows array contents in the Phase 2 order.

## Review result

- C1 (scaled facts) is the only candidate a counted site needs. It closes
  at most 11: 2484's 8 reads, and only if the join keeps the relation of
  `v`'s offset to `i` across `v += 8` and `++i` (a copy stepping by 1
  proves, by 8 fails); and `hv_2`'s 3516, 3517, 3519, which also need a
  bound on `w` so that `2*w` cannot wrap (a copy with `_Pre(0 < w)` fails,
  with `w < 1000000` added proves). No candidate gives that bound.
  `hv_2`'s 3507 (2) and 3512 need the `w` bound alone. cJSON 732 stays
  unproven with the product removed (a sum of two variables, cjson/PORT.md).
- C2 (product atoms) has no counted site. `h_2`'s 8 writes are false
  inside the kernel at `hs == 1` (only the caller tests `hs == 2`, and the
  pointer type carries one contract); `v_2`'s 3464 needs `hs >= 1`; the 26
  `src` reads also need a loop counting down with the pointer stepping up,
  which is unproven with no product at all (a copy counting up proves), a
  gap no row named. Only `generic`'s 3650 holds its facts in the kernel.
  P2 waits for a design note that cites a count (closing-fact-gaps.md,
  Phase 2 onward).
- C3 (SMT) is unbuilt: the plan counts that row by a prototype or leaves it
  (closing-fact-gaps.md, Phase 0 result), no requirement names Z3 or a
  time limit, and a result that depends on a time limit fails "proofs come
  from the source only" (static-bounds.md, Model and opening).
- P1 and P2 are two elements, constant factor first.
- Not taken, and why: the index-form rewrite of the IDCT pass (`val[i*8+k]`)
  closes 2484's 8 today (452 to 444) and edits upstream source, which
  port-specification.md's two allowed rewrites exclude; a test bounding `w`
  in `hv_2` closes 3 (452 to 449) and never fails (the decision of
  2026-12-14).

## Problem

Unproven sites whose fact needs a product, counted at 5d3b9b4
(closing-fact-gaps.md, Phase 2 table, the two products rows):

- P1, a constant factor, 15 sites. stb_image `hv_2` writes `out[i*2-1]`,
  `out[i*2]` and `out[w*2-1]` against a count of `2*w` (3507-3519, 6);
  the IDCT pass steps `v += 8` with `i < 8` over 64 values (2484, 8);
  cJSON `ensure` returns a size of `total * 2` (1).
- P2, a product of terms, 36 sites. stb_image `stbi__convert_format`
  reads `src = data + j * x * img_n` against `img_n * x * y` (26, after a
  count on `data`); the resample kernels write `out[i*hs + j]` and
  `out[i*2 + 1]` against `w * hs` (10). About 92 more read at the
  declaration only (closing-fact-gaps.md, Phase 1 result, Not examined).

What the prover does today (reduced copies, closing-fact-gaps.md, the
products rows): a term is `S*V + C` (SemaSafeCBounds.cpp, `Term`);
`x * k` scales a term (`scaleTerm`); `proveLE` relates two terms only
when both have the same scale or scale 1 (3248-3251); a fact is
`X - Y <= C` between two variables of scale 1. So `n == 2*w` cannot be
kept, `i*2 < n` cannot be proven from `i < w`, and a product of two
variables is no term at all. A `_Pre` refuses `2 * w`.

## Requirements (the corpus)

- R1 (closing-fact-gaps.md, Requirements): the unproven count per port
  is the progress number; the element is built for the sites it closes.
- R2 (closing-fact-gaps.md, Requirements): the element list includes
  "octagons or zones on small variable packs" and "an SMT query as a
  fallback".
- R3 (closing-fact-gaps.md, Requirements): a fact comes from a dominating
  node in the source.
- R6 (closing-fact-gaps.md, Requirements): a Lean proof before an element
  that keeps more facts.
- C (closing-fact-gaps.md, Constraints): proofs come from the source only;
  an unproven access is an error that names the check to write.
- G (closing-fact-gaps.md, Phase 2 onward): holes at 0, the ASan audit,
  and a one-past variant for each newly accepted corpus program.
- Order (closing-fact-gaps.md, Phase 2 onward): one element per phase, in
  the order of the counts. Products: 51 counted sites; array contents: 48
  lines (the Phase 2 step 1 tables).

## Candidates

- C1. Scaled facts: the domain keeps `X - k*Y <= c` for a constant
  `k >= 1` written in the function, beside `X - Y <= c`. A store
  `n = 2*w` keeps `n - 2*w` in `[0, 0]`; `proveLE` reads `a*X + c <= b*Y`
  through a fact on `X` and `Y` with the matching factor. Closes P1;
  closes nothing in P2 alone.
- C2. Product atoms: a product of two non-constant terms (`x * img_n`,
  `w * hs`) becomes a variable of its own, keyed by its operands, with
  facts from their signs (`>= 0` when both are) and from monotonicity
  added where a comparison uses it (`j < y` and `P >= 0` give
  `j*P <= y*P - P`). Needs C1 for `i*2` against `w*hs`. Closes P1 with C1
  and the P2 sites whose operands are bounded below by 0.
- C3. An SMT query where the domain fails: the State's facts and the
  obligation go to Z3 in integer arithmetic with products. Closes what the
  solver decides in its time limit; adds Z3 to the build, which LLVM
  supports as an option (`LLVM_ENABLE_Z3_SOLVER`, used by the static
  analyzer); non-linear integer arithmetic is undecidable, so a result
  can depend on the limit.

## Open for the review

- Whether P1 alone (15 sites) justifies C1 before C2 is designed, or the
  two are one element under the plan's rule.
- Whether the count `img_n * x * y` needs a no-wrap fact on the unsigned
  product before any candidate closes P2: the count is computed in
  `unsigned int` (`stbi__malloc_mad3` checks it with `stbi__mad3sizes_valid`, stb_image.h 1008 and 1033).
- The Lean statement each candidate needs (R6): C1 a scaled transfer and
  join; C2 the monotonicity lemma; C3 none for the solver, a soundness
  statement for the encoding.
