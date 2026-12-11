# lz4 under Safe C

Source: lz4/lz4 `dev` at 94171b0 (v1.11.x): lib/lz4.c (3,014 lines) and lib/lz4.h
(897 lines). The pristine copy is the first commit of this directory;
`git log -p -- .` shows the port. lz4hc and lz4frame are not in scope.

Result: lz4.c compiles with 0 errors under `-fsafe-c` (226 before the port), and
`test.c` passes under Safe C -O2 (with and without `-mllvm -safe-c-ownership`),
Apple clang -O2, and Apple clang with ASan+UBSan. `../test-ports.sh` runs it. The
compressed output is byte-identical to upstream's.

## Cost

Lines: lz4.c +412/-694, lz4.h +43/-72 (against 3,911). About 570 of the deleted
lines are the removed APIs below; the rest is the rewritten history handling.

Annotations (lz4.c + lz4.h; a public function's annotations appear twice, in the
header and the definition): 89 `__counted_by`, 8 `__sized_by`, 68 `__bidi_indexable`
(parameters of internal helpers that do pointer arithmetic), 62 `_Nullable`,
4 `_Unchecked __unsafe_indexable` (the stream fields), 4 `_Owned`,
4 `_Returns_owned`, 4 `_Lifetimebound`.

The public API keeps its names and parameters; the annotations say what the
documentation already said (`src` has `srcSize` bytes, `dst` has `dstCapacity`).
`*srcSizePtr` is the count of `src` in the destSize and incomplete functions.

Removed (deprecated or obsolete upstream):
- `LZ4_decompress_fast`, `_fast_continue`, `_fast_usingDict` (no input bound;
  documented as unsafe on malformed input) and their decoder
  `LZ4_decompress_unsafe_generic`.
- The obsolete exports removed from lz4.h in v1.11.0: `LZ4_compress`,
  `LZ4_compress_limitedOutput`, `_withState`, `_continue`, `LZ4_uncompress*`,
  `LZ4_create`, `LZ4_sizeofStreamState`, `LZ4_resetStreamState`,
  `LZ4_slideInputBuffer`, `LZ4_decompress_*_withPrefix64k`.
- `LZ4_resetStream` (deprecated), `LZ4_compress_forceExtDict` (a hidden test
  entry point that writes up to `LZ4_compressBound(srcSize)` into a dst of unknown
  size).
- The byPtr hash table mode (32-bit targets only; the table held pointers): 32-bit
  targets use byU32. The `LZ4_FORCE_MEMORY_ACCESS` 1 and 2 variants (packed structs,
  direct unaligned dereference): memcpy into an integer is the only one.

Other changes:
- Helpers take `BYTE*` with bounds instead of `void*` (a byte view of `void*` is
  rejected: it could forge a pointer stored there).
- `LZ4_stream_t` and `LZ4_streamDecode_t` lost their `char minStateSize[]` union
  member (gap 2). Their size is unchanged on 64-bit targets (static asserts).
- The history (the stream's unchecked pointers) becomes bounded pointers once per
  block in `LZ4_compress_generic()` and `LZ4_decompress_safe_continue()`, and is
  passed down as parameters.
- `LZ4_resume_t` stores offsets instead of pointers (gap 1).
- `LZ4_decompress_safe_usingDict`, `_partial_usingDict` and `LZ4_decompress_incomplete`
  decode a dictionary that ends at `dst` as an external dictionary instead of a
  prefix, without a pointer spanning two buffers (gap 3). Valid blocks decode to
  the same output. A malformed block given to `_partial_usingDict` can return -1
  where upstream returns a length: a match that reaches the partial output limit
  inside the dictionary continues into the next sequence, where upstream's prefix
  mode stops.
- Asserts that guarded memory safety became checks: a misaligned state makes
  `_extState` return 0, a NULL `src` with a size returns 0, `saveDict` with a NULL
  buffer saves nothing.
- A negative size passed for a `__counted_by` parameter traps at the call under
  Safe C (upstream returns an error). Plain C builds behave as upstream.

## __unsafe: 15 blocks, all in lz4.c, each with a one-line reason

- 9 for the streaming API's history (gap 1): the stream keeps borrows of the
  caller's previous block, loaded dictionary, or attached stream across calls,
  which the API requires to stay alive. Each block forges a bounded pointer from an
  unchecked field and its size (`LZ4_compress_generic` x4, the dictCtx copy in
  `LZ4_compress_fast_continue`, `LZ4_saveDict`, `LZ4_decompress_safe_continue` x3).
  Two of these also join the prefix with the current buffer after checking they
  are adjacent (gap 3).
- 2 casts of `void* state` to `LZ4_stream_t*` (gap 2): `LZ4_initStream` (after
  checking size and alignment and zeroing the buffer) and
  `LZ4_compress_fast_extState_fastReset` (the bytes are read as integers through
  bounds-checked pointers; the two pointers are cleared before use).
- 3 that read an unchecked pointer's address as an integer, or move it within
  its history (gap 4).
- 1 around `LZ4_copyMatchExact`'s copies, which keep run-time checks in the
  static build (see Static bounds).

Before the speed work below, no `__unsafe` silenced a check in the compressor or
decompressor loops. That fully checked build runs at 0.77x (compress) and 0.58x
(decompress). The port marked the two cores audited (`LZ4_AUDITED`, see Speed); they
and every helper have since been proven instead, and `LZ4_AUDITED` is gone (see
Static bounds).

## Tests (`test.c`)

Round trip of (a) lz4.c + lz4.h (169,827 bytes), (b) 1 MB of random bytes,
(c) 1 MB of a repeated pattern, (d) empty input. For each: a dst one byte short is
rejected, inputs truncated by 1 to 16 bytes are rejected, 2,000 single-byte
corruptions decode without a crash and never past dst, and partial decoding works.
Also streaming (64 KB blocks with `_continue` both ways, a loaded dictionary decoded
with `usingDict` both separate and as a prefix) and `LZ4_compress_destSize`.

```
safec: PASS (all passed: 0 failure(s))
apple: PASS (all passed: 0 failure(s))
asan: PASS (all passed: 0 failure(s))
```

A mutation fuzz of the three decoders (300,000 inputs, 1 to 4 corrupted bytes,
random truncation and capacity) under Safe C -O2: no trap. A caller that lies about
`dstCapacity` (16-byte buffer, says 8192) traps at the call under Safe C.

## Speed and size (Apple M-series, -O2, 20 MB of C sources from safec-census, best of 5, 3 runs)

| build | compress MB/s | decompress MB/s | lz4.o __TEXT |
|---|---|---|---|
| upstream lz4.c, Apple clang | 1004 to 1028 | 6033 to 6250 | 59,975 |
| port, Apple clang | 989 to 1017 | 6033 to 6202 | 47,155 |
| port, the fork without -fsafe-c | 997 to 1023 | 6131 to 6289 | 50,015 |
| port, Safe C | 770 to 786 | 3469 to 3620 | 82,654 |

Those were the numbers before the changes below. Now (2026-11-24, same input, best of
10, runs interleaved): Apple clang compress 917 MB/s, decompress 5814 MB/s; Safe C
compress 917 MB/s (1.00x), decompress 5921 MB/s (1.02x, within noise). Same speed.
On 2026-12-11 (20 MB of clang's C++ sources, `-mno-outline`), that port decompressed at
0.92x of Apple clang, and the static build of the current port at 0.85x; see Static
bounds.

**Where the time went** (a SIGPROF sampling profiler inside the process; lines from this
tree's `dsymutil` and `llvm-symbolizer`): bounds checks on nearly every access in the
compress and decompress cores (nine compare-and-branch checks per fixed-size copy), and
`-fsafe-c`'s null and integer trap checks on every dereference.

**What changed:** `LZ4_AUDITED` (`__unsafe _No_bounds_checks`) on the two cores and the
memory primitives they inline: compiled without run-time bounds, null and integer trap
checks. The audit argument is in the comment above its definition in `lz4.c`: lz4 checks
every access itself (it is built to be safe on any input, and fuzzed upstream), and Safe C
still checks every call into these functions against the buffers' sizes. One check stays
inside: in 64 KB prefix mode a match's lower bound is the caller's promise, so it is
checked against the destination's real lower bound (free in the other modes, where `dict`
is a constant).

**TODO (compiler):** remove checks a loop guard already implies (ConstraintElimination:
relate a pointer difference to a pointer compare; know a forward-only pointer stays above
its start), then drop `LZ4_AUDITED` and measure again. (Done another way: the
static-bounds proof removed every check and `LZ4_AUDITED` with them, see Static bounds.)

## Compiler gaps, by how much fixing them would help

1. **No struct with a lifetime behind a pointer** (9 `__unsafe`, and the resume
   state rewritten as offsets). A stream keeps borrows across calls, like Rust's
   `struct Stream<'a> { dict: &'a [u8] }`. `_View` structs live only in locals,
   and even a `_View` out-parameter cannot be filled in:
   ```c
   struct _View V { const BYTE *__bidi_indexable ip; };
   void f(const BYTE *__counted_by(n) s, size_t n, struct V *out) { out->ip = s + n / 2; }
   // error: writing a borrow into a '_View' through a pointer can outlive what it points to
   ```
2. **A struct whose only pointers are `_Unchecked` counts as pointer-holding**
   (2 `__unsafe`, the union member removed, typed internal entry points). Rust
   treats raw pointers as plain data (making one from an integer is safe;
   dereferencing it is not), so writing bytes over one cannot break safety.
   Here a size-fixing union, passing the struct as `void*` state, and casting a
   zeroed `void*` buffer back are all rejected:
   ```c
   struct S { uint32_t t[4]; const BYTE *_Unchecked _Nullable d; };
   union U { char size[64]; struct S s; };
   int f(union U *u) { return (int)u->s.t[0]; }  // error: ... can read memory as a pointer
   ```
   The same struct passed to `void *__sized_by(64)` gives "reading bytes into
   'struct S', which holds pointers, can forge a pointer"; `memset` then
   `(struct S *)buf` gives "can treat memory as the wrong type".
3. **An unchecked pointer's address and arithmetic need `__unsafe`** (3 blocks),
   though comparing it to NULL does not. Rust's `p as usize` and `p.wrapping_add(n)`
   are safe on raw pointers.
   ```c
   struct S9 { const BYTE *_Unchecked _Nullable __unsafe_indexable d; };
   uintptr_t addr(const struct S9 *s) { return (uintptr_t)s->d; }   // error: 'd' is '_Unchecked'
   void bump(struct S9 *s) { s->d = s->d + 1; }                      // error: 'd' is '_Unchecked'
   ```
4. **Two bounded buffers proven adjacent cannot be joined** (inside 2 of the
   gap 1 blocks; usingDict and incomplete lost upstream's faster prefix path). Rust
   needs `unsafe` here too (`slice::from_raw_parts`), so this is low priority.
   ```c
   int dec(const char *__counted_by(d) dict, int d, char *__counted_by(n) dst, int n) {
     if (dict + d == dst) { /* want one pointer over [dict, dst + n): no safe spelling */ }
   ```
5. Small:
   - Nullability that depends on a mode flag (`dictStart` is read only when
     `dict == usingExtDict`) has no spelling. A 1-byte static array stands in for
     NULL. `inputConsumed` and `srcEndPtr` got null checks.
   - The count pointer of a `__counted_by(*n)` parameter cannot be passed on as
     an `int*`. A local copy works:
     `void g(const char *__counted_by(*n) s, int *n) { consume(n); }  // error`
   - Definitions must repeat every bounds annotation of the header (also in cJSON).
   - Bounds checks the program already guards against are kept in a runtime
     build (see Speed). The static build proves both cores' (see Static
     bounds).

## Ownership (2026-11-25): left off

With ownership on, lz4.c has about 50 findings, nearly all byte casts of raw state, pointers into earlier output kept across calls (now marked
`_Unchecked`), and one hot cursor passed as `BYTE **`. It allocates in two places, so there is little ownership to check.

## Static bounds (2026-12-11): all of lz4.c is proven

Under Safe C, `../test-ports.sh` builds lz4.c with static bounds (the default,
`-fsafe-c-bounds=static`): an access the checker cannot prove fails the build, and a
proven one has no run-time check. `test.c` still builds with `-fsafe-c-bounds=runtime`.
(A runtime build keeps every check, proven or not.)

`LZ4_compress_generic_validated`, `LZ4_decompress_generic` and `read_variable_length`
are no longer `LZ4_AUDITED`: every access in them is proven, so both cores' loops run
without bounds checks and without the audit. The same holds for the hash helpers
(`LZ4_hashPosition`, `LZ4_clearHash`, `LZ4_putIndexOnHash`, `LZ4_getIndexOnHash`),
`LZ4_match8`, the memory primitives (`LZ4_read*`, `LZ4_write*`), the wild copies,
`LZ4_putPosition` and `LZ4_prepareTable`, and the decoder's overlap copies
(`LZ4_memcpy_using_offset_base`, `LZ4_memcpy_using_offset`, `LZ4_copyExtDictMatch`,
27 sites when they were audited), and the compressor's match counter `LZ4_count` (10).
No function is audited: `LZ4_AUDITED` is removed, and lz4.c has no unproven site.
`LZ4_copyMatchExact` (rarely run, at a block's end) keeps
run-time checks in an `__unsafe` block: nothing in it compares its pointers' bounds
with the length.

Edits that serve the prover; each keeps upstream's behavior:

| Where | Change |
|---|---|
| `LZ4_compress_generic`, output mode | no notLimited mode: every entry point passes `dstCapacity` (at least `LZ4_compressBound()` where upstream used notLimited), so the output tests always run and `dst[0]` of an empty block is within `dstCapacity` |
| `LZ4_compress_generic_validated` signature | one buffer `buf` of `total` bytes, the 64 KB prefix then the input (`source = buf + prefixSize`), and the dictionary as `__counted_by(dictSize)`; `LZ4_compress_generic` sets the dictionary where it forges it (a missing one has size 0) |
| compressor, candidates | a candidate is formed from the buffer it is in, `dictionary + (dictSize - back)` or `buf + (matchIndex - bufIndex)`, after a test the table's contents imply (a dictionary entry is at least `MINMATCH` bytes from its end, a buffer entry is before `ip`); upstream forms it from `base`, `dictBase` or `dictEnd`, which may point outside any buffer |
| compressor, catch up | the room back to `lowLimit` is a count (`matchBackRoom`), taken where the candidate is formed, not a comparison of `match` with a `lowLimit` that may be in the other buffer |
| compressor, steps | every step of `ip` and `op` is preceded by a test of the room it needs, in sizes (`(size_t)(olimit - op) < n`, `LZ4_PAST(ip, step, iend, MFLIMIT - 1)`); where upstream's tests already imply it, the port's note says so; the 255-byte runs of a length are one `memset` |
| compressor, resume | the saved positions are tested against the input before they are applied |
| `LZ4_attach_dictionary` | `dictCtx` is set inside `dictionaryStream != NULL`, not from `?:` with NULL, and the size is read through `dictionaryStream` |
| `LZ4_saveDict` | the copy's test restates `dictSize <= maxDictSize` and `dictSize <= dict->dictSize`, which the clamps above give but the prover loses where their paths join |
| memory primitives, `LZ4_wildCopy8/16/32/64` | `__counted_by` parameters instead of `__bidi_indexable`; the wild copies take a count and a length (`_Pre(len + 8 <= n)`) and step an index |
| `read_variable_length` | reads within a counted room and returns the bytes it read; the callers pass `iend - ip` less the bytes that must remain |
| `LZ4_decompress_generic` signature | one buffer `base` of `total` bytes, the prefix then the output (`dst = base + prefixSize`); the 64 KB prefix mode is the reach `prefixReach`, not a lower-bound trap; an offset into the external dictionary is `inDict` bytes before the prefix |
| both decode loops | `op + n > oend - k` is `LZ4_PAST(op, n, oend, k)`, a comparison of sizes that forms no out-of-bounds pointer; the safe loop's shortcut and last-literals tests compare rooms (`iend - ip`, `oend - op`) |
| safe loop, partial decoding | `MIN()` clamps spelled as `if`s |
| `LZ4_memcpy_using_offset_base`, `LZ4_memcpy_using_offset` | take the room from `dstPtr` to `oend` and the match length (`_Pre(16 <= room) _Pre(ml + 8 <= room)`) instead of `dstEnd`, and step an index; upstream's two steps of the source, `+ inc32table[offset]` then `- dec64table[offset]`, are one step from `step64table`, their difference, since the prover bounds each table read alone |
| safe loop, match copy | the shortcut to `LZ4_copyMatchExact` also tests `oend - op < 16`, which adds no case: `ml >= MINMATCH`, or the partial clamp made `ml = oend - op`, and `LZ4_PAST` is then true |
| `LZ4_copyExtDictMatch` | `op` counted by the match length |
| `LZ4_count` | takes the room from `pIn` to the limit instead of `pInLimit`, both pointers counted by it, and steps an index |
| compressor, match length | `matchEnd`, the end of the buffer `match` is in, is set with every candidate; the count's room is the smaller of `matchlimit - ip` and `matchEnd - match` (after the 4 bytes known equal), which in the prefix is always the first: the prover cannot see that `match` is before `ip` in one buffer. In the dictionary the same rooms replace upstream's `limit`, and `ip == limit` is `matchCode == room` |
| compressor, second chance | a candidate whose first 4 bytes match jumps to `_second_match`, after the loop's step, instead of setting `found` and testing it after the branches join: the prover did not relate a flag to the pointer it guards, so after the join `match` had no known room. Since the prover keeps a state per flag value (static-bounds.md), the `found` form proves too |
| `LZ4_decompress_safe_continue` | `prefixSize` read once into a local; the overflow test comes after the sum (`total < prefixSize`) |

Decoding with the overlap copies proven runs as fast as with them audited (the
static builds of this commit's lz4.c and its parent's, -O2 `-mno-outline`, cycles
per decode of the 20 MB corpus, medians of 5, four interleaved runs: 18.1M to 18.2M
against 18.2M to 18.3M; instructions 105.5M against 107.0M). Unaudited, the copies
keep null tests the audit had removed: 3 per instance of the decoder inlined into an
entry point, on reads through `srcPtr` (`srcPtr[0]` and `*srcPtr` by their debug
lines).

Proving `LZ4_count` costs the compressor under 1% (the static builds of this commit's
lz4.c and its parent's, compress, medians of 5, two interleaved runs: 105.0M and 105.2M
cycles against 104.5M and 104.4M; instructions 231.1M against 227.4M). The object has
40 more null tests, 36 of them on the last byte's compare `pMatch[i] == pIn[i]` in the
inlined counts; which of the added tests and stores cost the cycles is not measured.

Prover changes that came out of this port (see `../../static-bounds.md`): loop
thresholds from `a - b < k`, a counted parameter's count bounded by the largest
object, derived variables defined in both states before a join, `&`/`|` of
comparisons read as `&&`/`||`; for the compressor, a room bound the closure derives
carried onto the pointers, `q = p + k` bounded from a difference over p, a pointer
`?:` with a base, and offsets that are mathematical integers rather than
`ptrdiff_t` (a soundness fix the compressor's review found); for the overlap copies,
a read of a const table bounded by its initializer.

**Speed** (20 MB of clang's C++ sources, -O2, best of 5, interleaved runs, decompress):
static build 4,290 to 4,445 MB/s, the same sources with the decoder audited 4,350 to
4,520, the previous port 4,600 to 4,730, Apple clang on the previous port 5,000 to
5,140, Apple clang on this port 5,070 to 5,170 (all with `-mno-outline`). The static
build is about 6% slower than the previous port; most of that (the audited build of
these sources is 4% slower too) comes from the edits, for reasons not yet measured. Without `-mno-outline`, Apple clang's machine
outliner moves code of this port's decoder out of line: plain C drops to about
3,430 MB/s here (5,200 for the previous port), and every stage of these edits
measures the same with the outliner off. Compression is unchanged (750 to 790 MB/s).

**Speed, compressor proven** (the same 20 MB, -O2 `-mno-outline`, medians of 7
interleaved runs on an idle machine, compress): the static build 770 MB/s, the previous
port (core audited) 799; Apple clang on these sources 766, on the previous port 803, on
upstream 791 (817 in limited-output mode, so dropping notLimited costs nothing). The
static build is 4% slower than the previous port, and plain C on these sources is 5%
slower than plain C on the previous port, so the cost is the edits: the static build is
as fast as plain C on the same sources. The checks Safe C still emits in the core are
the 54 on the copies' `memcpy` ("Invalid use of builtin function", most of them inlined
from `LZ4_wildCopy8`), which the previous port has too. The 5% is the search loop's
edits and the tests the edits added (cycle counts of plain C builds, one 20 MB
compression, ±0.3%): these sources 106M cycles, the previous port 101M (100M in
limited-output mode); with the search loop's candidate range tests, `LZ4_PAST` and
catch-up counter reverted to upstream's forms, 103M; with the 16 `return 0` tests also
deleted, 99M, as fast as the previous port in limited-output mode (100M; 173M
instructions against its 175M). Deleted one at a time, only the test after `LZ4_count`
for a match in the prefix (2M) costs more than the ±1M that code layout moves; the first
test of the literals' room (0.7M to 1M) is at that limit. That test cost more than its
instructions because it was written `matchlimit - ip < matchCode + MINMATCH`: the
compiler shared `matchCode + MINMATCH` with the `ip +=` after it, which put one more add
before the next sequence's hash loads, about 1.3 cycles for each of the 1.49M sequences.
Written `matchlimit - (ip + MINMATCH) < matchCode`, at both `LZ4_count` sites, the add
folds into the loads' offset again: plain C with only that test runs at 100.4M cycles
where the first form ran at 102.4M, and the static build compresses in 104.5M cycles
instead of 105.6M. The prover still needs the test. With every test the edits added
replaced by `__builtin_unreachable()` instead, 104M, within layout noise of both; an
earlier wall-clock run read that as no cost. The Safe C static build runs at 105M, the
same as plain C on these sources (114M before the lower-bound null test). Before the
compiler tested a proven subscript's lower bound for null (`static-bounds.md`, Model),
the static build ran at 708: the hash helpers lost their audit, and Safe C's null test
of each hash-table element's address ran on every probe. Decompress: 4,436 MB/s, against
4,520 with the earlier compiler (18.3M cycles against 18.0M): 2.4M more instructions per
run, from a different register allocation of the whole function, not from tests: its
in-loop null tests are one instruction where they were three, and a `mov` and a branch
now sit on the path of a sequence with a short match. Output is byte-identical to
upstream's (a differential over fast, limited, destSize, streaming, ring-buffer and
dictionary modes, with every test the edits added replaced by a trap).
