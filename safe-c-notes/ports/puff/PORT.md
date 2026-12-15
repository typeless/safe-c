# puff under Safe C

Source: zlib `e3dc0a8`, `contrib/puff` (puff.c 840 lines, puff.h): Mark Adler's reference DEFLATE decoder, written to be read.
The pristine copy is the first commit of this directory, and `orig/` keeps it for the differential test.

Result: `puff_n`, the decoder, compiles under `-fsafe-c` (ownership on) with 0 errors and no `__unsafe` (24 errors before the
port). `puff()`, the original interface, is a small `__unsafe` wrapper around it.

## What changed

| Change | Why |
|---|---|
| `setjmp`/`longjmp` on running out of input became a flag, `s->eof`, that `bits()` and `decode()` set; `puff_n` returns 2 when it is set, as the original did | `longjmp` goes back past checks |
| The Huffman tables are arrays in `struct huffman`, not pointers to arrays on the side | their sizes are then part of the type, and every index is checked |
| `struct state` is a `_View` with `__counted_by` on `in` and `out` | it borrows the caller's buffers |
| The match copy takes two `_Slice`s, `to` and `from`, and copies between them | one check per copy instead of one per byte: the cost below went from 0.86x to 1.00x |
| `puff_n(dest, destlen, source, sourcelen)` takes the counts by value and returns `{err, outlen, inlen}` | a count read through a pointer could be changed through another name |

Lines: puff.c +70/-42 in all, with the wrapper and puff.h. The decoding loops are unchanged.

## Tests

`test/diff.c` (in `../test-ports.sh`, 20,000 cases there):

| Run | Result |
|---|---|
| 200,000 streams from zlib (every level, strategy and memory level), a third cut short, a third with bits flipped | the same return value, lengths and bytes as the original on every one; 58,659 checked against the input |
| The distance check (`dist > s->outcnt`, error -11) deleted from both | the original returns 0 on a corrupt stream and outputs bytes from before its buffer (ASan sees nothing: they belong to another global). Safe C traps at the read |
| The gate, with -11 changed to -12 in the port | fails on case 5 |

So puff's own checks were already right: the fuzzing found no difference. What Safe C adds is that a missing check is a trap, not a read of
other memory.

## Cost

`test/bench.c`, 13.8 MB of C++ (3.0 MB compressed), both builds by the same compiler at -O2, best of 7:

| Decoder | MB/s | vs original |
|---|---|---|
| original puff | 341 | 1.00x |
| Safe C puff, a check on every byte of the match copy | 289 to 295 | 0.85x to 0.86x |
| Safe C puff, the copy between two slices (this port) | 341 | 1.00x |
| the port built without Safe C (no checks) | 341 | 0.99x |
| zlib's inflate | 1,912 to 1,967 | 5.6x to 5.75x |

The Static bounds edits (2026-12-14) change no measured speed: on the first 40 of clang's `clang/lib/Sema/*.cpp` files in `ls` order (5,467,105 bytes), best of 7, the port at 7e72ccc ran at 0.98x the original and the port after them at 1.01x; a second reviewer, on all of them (14.4 MB), measured 0.97x for both.

All of the 14% was the checks in one loop, and checking each copy's slices once took all of it back. With the distance check deleted,
the slice version still traps, at the slice.

puff is written to be read, not to be fast, and zlib's inflate is the one programs use.

## Static bounds (2026-12-14)

puff still builds with runtime bounds: 21 sites are unproven (`../census.sh`), 25 before. The edit and the sites it leaves
follow port-specification.md.

| | |
|---|---|
| Edit | `_Invariant(incnt <= inlen)` on `struct state`, which `puff_n` now builds with an initializer; the stored block's length test `s->incnt + 4 > s->inlen`, which can wrap, is `s->inlen - s->incnt < 4` |
| Cause | `bits()` (137) and `decode()` (306) test `incnt == inlen` before a read, which proves `incnt < inlen` only with `incnt <= inlen`, a relation between two fields that holds at every store; the stored block's four reads (177-180) follow a test that wraps |
| Closes | 137, 177, 178, 179, 180, 306 |
| Opens | the invariant writes at 190 (`s->in[s->incnt++]` in the copy loop) and 194 (`s->incnt += len`) |
| Each alone | the invariant: 29 (it opens the four stores at 177-180 until the test is rewritten); the rewrite: 25. Rewriting the next test, `s->incnt + len > s->inlen`, closes nothing and is not made |
| Left, sum of two variables | 190:35 (the read `s->in[s->incnt++]`), 190:49 (its invariant write) and 194 (`s->incnt += len`): after `inlen - incnt >= len`, `while (len--)` steps `incnt` and `len` together; 190:13 (`s->out[s->outcnt++]`) needs the same of `outcnt` and `outlen` |
| Left, a relation no annotation states | 474: `outcnt <= outlen` holds only while `out != NULL`; with `out == NULL` puff counts the output and `outcnt` passes `outlen` |
| Against the original (`test/diff.c`) | 20,000 of 20,000 the same |

## Static bounds (2026-12-15)

16 sites are unproven, 21 before.

| | |
|---|---|
| Edit | `safe-c/puff.c.h`, the port's first types file: `_Pre(0 <= need && need <= 13)` and `_Post(0 <= return && return <= 8191)` on `bits()`; `test-ports.sh` passes it with `-include` |
| Cause | `bits()`'s result had no bound, so `nlen`, `ndist` and the repeat counts had none, and `index + symbol <= nlen + ndist` could not hold; the prover proves the `_Post` from the mask `(1L << need) - 1` once a shift of a constant by a bounded count is bounded |
| Closes | 515, 716, 722, 732, 741 |
| Left | 697: `ncode = bits(s, 4) + 4` needs the result below `1 << need`, which a `_Post` cannot state |

## Static bounds (2026-12-15, the copy loop)

13 sites are unproven, 16 before.

| | |
|---|---|
| Edit | the stored block's copy test `s->incnt + len > s->inlen`, which can wrap, is `s->inlen - s->incnt < len` (184) |
| Cause | the prover kept `len <= inlen - incnt` through `while (len--)` only while a fact named `incnt <= inlen` directly; the loop's join drops that fact, and the step `incnt + 1` was then taken to wrap. It now finds `inlen` through the difference |
| Closes | 190:35, 190:49, 194 |
| Left | 190:13 (`s->out[s->outcnt++]`): the byte stored through `s->out` may be a byte of `outcnt` or `outlen`, since neither is in an invariant, so their facts end at each store; `outcnt <= outlen` is no invariant (474). Measured: on a copy of the port a test that cannot wrap at 187 leaves it; on a reduced copy of the loop `_Invariant(outcnt <= outlen)` proves it |
| Against the original (`test/diff.c`) | 20,000 of 20,000 the same |
