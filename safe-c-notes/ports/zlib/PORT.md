# zlib under Safe C

Source: zlib `e3dc0a8`. Inflate and deflate are both ported; deflate has its own section, [Deflate](#deflate), below.

## Inflate

Ported: `inflate.c` (the state machine and the API),
`inftrees.c` (code table building) and `inffast.c` (`inflate_fast()`, the loop that decodes almost every byte). They compile
under `-fsafe-c` with ownership off (`-mllvm -safe-c-ownership=false`: zlib's headers are not ported for ownership). `adler32.c`,
`crc32.c` and `zutil.c` are plain C. `orig/` keeps the pristine `inflate.c`, `inftrees.c`, `inffast.c` and their headers, for the
stock build the tests compare against.

Result: every buffer access in the three files is checked against a size that travels with the pointer. What is trusted is
five small `__unsafe` blocks, each one where zlib's API hands over memory whose type or size the code cannot see, and one
header of declarations for the plain C files. Speed is 0.96x to 0.99x stock.

### Where the sizes come from

| Pointer | Size | Where it is declared |
|---|---|---|
| `strm->next_in`, `strm->next_out` | `avail_in`, `avail_out` | `zlib.h`, `__counted_by` |
| `head->extra`, `head->name`, `head->comment` | `extra_max`, `name_max`, `comm_max` | `zlib.h`, `__counted_by_or_null` |
| `inflateSetDictionary()`'s dictionary | `dictLength` | `zlib.h` |
| `adler32()`, `crc32()`'s buffer | `len` | `zunported.h` (and `zlib.h`) |
| `state->window` | `walloc`, new: bytes allocated | `inflate.h` |
| `state->lencode`, `state->distcode` | `lensize`, `distsize` | `inflate.h` |
| `inflate_table()`'s `table` | `limit`, new: `ENOUGH_LENS` or `ENOUGH_DISTS`; `*taken`, new, is how many entries it used, at most `limit` | `inftrees.h` |
| `state->next` (the next free entry) | the bounds of `codes[]` | `inflate.h`, `__bidi_indexable` |
| `inflate_table()`'s `lens` | 320, the size of its struct; `from` <= `end` <= 320 | `inftrees.h` |
| `inflate_table()`'s `work` | 288, the most codes a table has | `inftrees.h` |
| `inflate_fast()`'s `beg` (output start of this `inflate()` call) | `start` | `inffast.h`, new parameter |

`zlib.h` is also read by plain C callers. It includes the vendored `safec.h`, which defines the marks as nothing for other
compilers. The `gz_header` counts are the ones used when reading a header; deflate, which writes one, uses them when they
are set (see [Deflate](#deflate)).

### What changed

| Change | Why |
|---|---|
| One function, `inflate_state_of()` in `inflate.h`, turns `strm->state` into a `struct inflate_state *` | `zlib.h` declares `state` as a pointer to `struct internal_state`, which is never defined. There were 20 casts; now there is one |
| `inflateStateCheck()` tests `strm->state` for null before that call, then `state->strm == strm` as before | the same checks in the same order, with the null test where the cast cannot trap on it |
| Allocation goes through `zalloc_bytes()` (window) and `zalloc_state()`; frees through `zfree_bytes()`, `zfree_state()` | zalloc returns a `void *` of a size Safe C cannot see. These give it that size, once. `zalloc_state()` zeroes the state with a struct assignment, not `memset` on a `void *` |
| Pointer fields and their counts are set together (`lencode` and `lensize`, `window` and `walloc`, `head->extra` and `extra_max`, ...) | a counted pointer is checked against its count when it is stored. Where zlib sets a header pointer to null and leaves its count alone, the count is stored again unchanged |
| `inflate()` keeps `put`'s bounds from the start of the call: after `inflate_fast()` it moves `put` on by what was written instead of reloading it from `strm->next_out` | the check value (`CHECK`, `inf_leave`) and `updatewindow()` read back over this call's output. A pointer reloaded from `next_out` only knows the space ahead of it |
| `struct inflate_state` has an `_Invariant`: `wnext` <= `whave` <= `wsize` <= `walloc`, `have` <= 320, `ncode` <= 19, `nlen` <= 288, `ndist` <= 32 | proven at each write. With the row on `next`, 41 of inflate.c's 68 checks at run time go away |
| The code lengths are `struct code_lens`, whose `_Invariant` says that each is at most 15; `inflate_table()` takes the struct and `from`, `end`, not a pointer into it | its comment says "lens[] are in the range 0..MAXBITS. The caller must assure this", and now the compiler proves it. 3 of inftrees.c's 20 checks go away |
| `inflate()`'s `next` is `__counted_by(have)`; `PULLBYTE()` reads, then moves both | `have == 0` is then the bounds test |
| `wsize` is set from `walloc`, not from `1U << wbits` again; where the window is null, `whave`, `wnext` and `wsize` are set to 0 first; `inflateSync()` searches with a local count | the same values, in an order that keeps the invariant |
| `updatewindow()` allocates the window again when it is smaller than `1U << wbits` | `wsize` is then always `1U << wbits`, and at most what was allocated |
| `updatewindow(strm, buf, n)` takes the n bytes, not the pointer to their end | a pointer to the end has no room before it |
| `inflate_fast(strm, start, beg)` gets the call's output start as a parameter | the same reason: match copies reach back up to `start` bytes from `next_out`. Before, inffast.c forged this range |
| `next_in` may be null with `avail_in` 0 (zlib.h allows it). Inside `inflate()` the local `next` is then `no_input`, a one-byte static array, and `RESTORE()` stores the null back | Safe C rejects arithmetic on a pointer that may be null. `have` is 0, so `no_input` is never read; the caller sees the same `next_in` as with stock zlib |
| `window_of(state)`: the window, or a one-byte static array before it is allocated | the window is null until first used, and whave is 0 then, so nothing reads it. Readers need no null test, and a read that went wrong is out of bounds and traps |
| `inflateCopy()` copies `z_stream` and the state with struct assignments, not `zmemcpy` | a struct assignment keeps each pointer with its bounds |
| `inflate()`'s match copy is one call to `copy_bytes()` (moved from inffast.c to inflate.h) | checked once per match, not once per byte |
| `inflate_table()` compares `used` with `limit` where it compared it with `ENOUGH_LENS` or `ENOUGH_DISTS` by `type`; its caller moves `state->next` by `*taken` | inftrees.c needs 12 checks instead of 17. A `CODES` table, which had no such test, now has one that always passes: it uses at most 128 entries |
| `inflate_table()`: in the `CODES` case `base` and `extra` point at `work` (never read), and the `DISTS` case is the `default` | so every path sets them non-null, as zlib 1.2 had it |
| `inflateSetDictionary()` calls `updatewindow()` with 0 bytes where the dictionary is null | the length is 0 there, so the call is the same; a null dictionary with a length traps, as before |
| `inflateSync()` searches only if `next_in` is not null | a null `next_in` has `avail_in` 0, so there is nothing to search; stock zlib's result is the same |
| `zalloc`, `zfree`, `opaque`, `msg`, `state`, `next_in`, `next_out`, `head`, the header pointers: `_Nullable` | each may be null. Safe C treats an unmarked pointer field as never null and traps on loading a null from it |
| `zunported.h` (marked `#pragma clang safe_c legacy`) declares `adler32()`, `crc32()`, `zcalloc()`, `zcfree()` first | Safe C checks at link time that a function a Safe C file calls was compiled as Safe C. These are not ported, so they are declared as trusted here. Their callers are still checked: a buffer passed to `adler32()` must hold `len` bytes |
| inffast.c's entry block is gone; its exit stores each pointer with its count | everything it forged now arrives with a size |

### Trusted code

| Site | What it vouches for |
|---|---|
| `inflate_state_of()` (`inflate.h`) | `strm->state` was set by `inflateInit2_()` or `inflateCopy()`. Callers have passed `inflateStateCheck()` |
| `set_state()` (`inflate.c`) | the reverse cast, `struct inflate_state *` to `struct internal_state *`, so that `inflate_state_of()` gets back what was stored |
| `zalloc_bytes()` | the application's `zalloc` returned `items` bytes (zlib.h's contract for it) |
| `zalloc_state()` | the same, for `sizeof(struct inflate_state)` bytes, zeroed before use |
| `zfree_state()` | passing the state to `zfree` as a `void *`: it came from `zalloc_state()` and is not used after |
| `inflateGetDictionary()` | the caller's `dictionary` holds `whave` bytes. zlib.h asks for that (32768 is always enough) and has no way to be told its size |
| `zunported.h` | `adler32()`, `crc32()` (crc32.c, adler32.c) and `zcalloc()`, `zcfree()` (zutil.c), compiled as plain C, do what their declarations say |

Everything else in `inflate.c`, `inftrees.c` and `inffast.c` is checked. The pointer the application gives in `next_in` and
`next_out` is believed to hold `avail_in` and `avail_out` bytes: that is zlib's API, and a plain C caller is not checked.

### Tests

`test/run.sh` (in `../test-ports.sh`, 5,000 cases there) builds stock zlib with `Z_PREFIX` from `orig/` and the port into one
program. `SEED` picks the fuzz seed. `CONFIG` picks the build: `safec` (the port under Safe C), `system` or `asan` (the same
sources with the system clang, and with ASan+UBSan); `../test-ports.sh` runs all three.

| Run | Result |
|---|---|
| 20,000 streams from zlib (raw, zlib and gzip wrappers, every level and strategy, small windows), a third cut short, a third with bits flipped, read out in chunks of 1 to 4,096 bytes so copies cross the window; seeds 1, 2 and 3 | every return code and byte the same as stock zlib |
| `test/api.c`: a gzip header read into 10-, 5- and 7-byte buffers, preset dictionaries (zlib and raw, a wrong one first, read back), `inflateCopy()` mid-stream, `inflateSync()` past a damaged block | the same as stock zlib. Each part fails when the port is broken there (a name bound off by one, a dictionary read back one byte short, a window half copied, `total_in` off by one) |
| `test/cve.c`, CVE-2022-37434: a 200-byte gzip extra field, 1 to 4 bytes per call, into a 16-byte `extra` | decoded, the first 16 bytes kept |
| The same, with zlib's fix for it (`< extra_max`) deleted from the port | traps at the copy (exit 133, "Bounds check failed") |
| The same, with the fix deleted from stock zlib, built with ASan | ASan stops the copy: the length is `extra_max - len` wrapped around, 4,294,967,294 bytes |
| inflate.c's "invalid distance too far back" check deleted | traps |
| inffast.c's "invalid distance too far back" check deleted | traps |
| inflate.c's check that a code length repeat fits (`have + copy > nlen + ndist`) deleted | traps |
| The literal/length table's size given one short | traps |
| `updatewindow()` copying the rest of the window regardless of how much output there was | traps |
| The `LIT` state writing without testing for output space | traps |

The mutants are made on a copy, built, and run on the 20,000 streams of seed 1.

### Cost

`test/run.sh bench FILE`, 13.8 MB of C++, both built by the same compiler at -O2, best of 7, three runs:

| Build | Whole buffer | 16 KB chunks |
|---|---|---|
| stock | 608 to 620 MB/s | 545 to 548 MB/s |
| only inffast.c under Safe C (before this change) | 0.99x | 0.98x |
| inflate.c, inftrees.c, inffast.c under Safe C (this port) | 0.98x to 0.99x | 0.96x to 0.97x |
| the same, with `inflate()` itself `_No_bounds_checks` (measurement only) | 0.98x to 0.99x | 0.97x |

With whole buffers nearly all bytes go through `inflate_fast()`, whose cost is unchanged. With 16 KB chunks the last 258 bytes
of each chunk are decoded in `inflate()` itself, one symbol at a time, and the window is copied each call; that part now costs
about 1%. Checking each match once (`copy_bytes()`) instead of each byte took 16 KB chunks from 0.95x to 0.96x or 0.97x. Earlier history
of inffast.c: three quarters of its first cost was per-byte checks in the copy loops (0.75x before `copy_bytes()`). Apple's
system libz is about three times faster than either: it is a different, vectorized inflate.

## Deflate

Ported: `deflate.c` (the API, the window and hash chains, `longest_match()`, the stored, fast, slow, RLE and Huffman-only
compressors, the gzip header) and `trees.c` (Huffman trees, the bit writer). They compile under `-fsafe-c` with ownership off,
as inflate does. `compress.c` is not ported (see below) and stays plain C. `orig/` keeps the pristine `deflate.c`, `deflate.h`
and `trees.c`, and `trees.h`, which the port changes.

Result: every buffer access in the two files is checked against a size that travels with the pointer. What is trusted is
seven `__unsafe` blocks in the default build (eight with `LIT_MEM`): the allocations, freeing the state, and the two places
where zlib's API hands over memory with no size (the gzip header strings when no size is given, and
`deflateGetDictionary()`'s buffer). Speed is 0.77x to 0.80x stock.

### Where the sizes come from

| Pointer | Size | Where it is declared |
|---|---|---|
| `strm->next_in`, `strm->next_out` | `avail_in`, `avail_out` | `zlib.h`, as for inflate |
| `deflateSetDictionary()`'s dictionary | `dictLength` | `zlib.h` |
| `s->window` | `window_size` (2 * `w_size`), now set when the window is allocated | `deflate.h` |
| `s->prev` | `w_size` | `deflate.h` |
| `s->head` | `hash_size` | `deflate.h` |
| `s->pending_buf` | `pending_buf_size` (4 * `lit_bufsize`, the part zlib writes output to) | `deflate.h` |
| `s->pending_out` | the bounds of `pending_buf` | `deflate.h`, `__bidi_indexable` |
| `s->sym_buf` (`d_buf`, `l_buf` with `LIT_MEM`) | `sym_end` | `deflate.h` |
| `tree_desc.dyn_tree` | the bounds of `dyn_ltree`, `dyn_dtree` or `bl_tree` | `deflate.h`, `__bidi_indexable` |
| `static_tree_desc.static_tree` | `elems`, which is 3 to `L_CODES` | `trees.c`, `__counted_by_or_null` |
| `static_tree_desc.extra_bits` | the bounds of the static table | `trees.c`, `__bidi_indexable` |
| `_length_code.code`, `_dist_code.code` | 256 and 512, their sizes in `trees.h` | `deflate.h` (were `[]`) |
| the tree arguments of `gen_codes()`, `scan_tree()`, `send_tree()` | `max_code + 1`, and one more for the guard | `trees.c` |
| the trees of `build_tree()`, `compress_block()` | `2 * elems + 1`; `L_CODES + 2` and `D_CODES` | `trees.c` |
| the tree arguments of `pqdownheap()`, `gen_bitlen()` | `nodes`, passed as `2 * elems + 1` | `trees.c` |
| `gen_codes()`'s `bl_count` | `MAX_BITS + 1` | `trees.c` |
| `_tr_flush_block()`, `_tr_stored_block()`'s `buf` | `stored_len` | `deflate.h` |
| `read_buf()`'s `buf` | `size` | `deflate.c` |
| `head->extra` when writing | `extra_len`, checked against `extra_max` when that is not 0 | `deflate.c`, `gz_field()` |
| `head->name`, `head->comment` when writing | up to their 0, looked for only within `name_max`, `comm_max` when those are not 0 | `deflate.c`, `gz_strsize()` |

`pending_buf` and `sym_buf` share one allocation, as in stock zlib. Each is checked against its own part, but the two parts
overlap by design, so writing pending output over symbols not yet sent (CVE-2018-25032) is not something these bounds catch.

The gzip header: zlib.h asks a writer for `extra_len` bytes at `extra` and for `name` and `comment` to end in a 0, and says
`extra_max`, `name_max` and `comm_max` are only for reading. So an application that leaves them 0 gets stock behaviour: the
sizes are taken on trust. One that sets them (a Safe C caller, or one that reuses a header it read) gets them checked: an
`extra_len` past `extra_max`, or a name with no 0 within `name_max`, traps.

### What changed

| Change | Why |
|---|---|
| `deflate_state_of()` returns `strm->state`, trapping if it is null | `state` is `_Nullable` in `zlib.h`. Every caller has passed `deflateStateCheck()`, which tests for null, so it never traps. Unlike inflate, no cast: `struct internal_state` is `deflate_state` |
| Allocation goes through `zalloc_bytes()` (window, `pending_buf`), `zalloc_pos()` (`prev`, `head`), which return their size, and `zalloc_raw()` (the state); freeing through `zfree_raw()` and `zfree_state()` | as for inflate: these give zalloc's `void *` its size once. Same calls to `zalloc` with the same arguments, in the same order |
| `deflateInit2_()` and `deflateCopy()` allocate the four buffers into locals and write the state only once all four are there, `deflateInit2_()` with one struct assignment, so an application's `zalloc` does not see the new state in `strm->state`; `set_buffers()` stores the buffers with their counts. On failure `alloc_failed()` frees what was got, in `deflateEnd()`'s order, and sets `strm->state` to null | a counted field is stored together with its count. The buffer fields are never null, so no reader tests them; stock zlib called `deflateEnd()` on a half-built state instead. Same return codes and `msg` |
| `deflate_state` and `static_tree_desc` have `_Invariant`s (`level` is 0 to 9, `heap_len` is below `HEAP_SIZE`, `elems` is at most `L_CODES`, `max_length` is 1 to `MAX_BITS`); `build_tree()` counts the leaves in a local, and its `do` loop is a `while` (it always starts with 2 or more) | 26 checks at run time go away |
| `heap[]` holds 0 to `HEAP_LAST`, and `_dist_code`, now a struct, holds less than `D_CODES`; `build_tree()` counts `heap_max` in a local, and its loop also tests `top > 2 && node <= HEAP_LAST` | trees.c needs 129 checks instead of 143, deflate.c 213 instead of 216. The two tests always hold: each pass adds a node, takes one from the heap and two from `top`, but a contract cannot say that a sum of two variables stays below a constant |
| `deflate_state`'s invariant also says `pending <= pending_buf_size` and `sym_next <= sym_end`. `need_room()` and `need_sym_room()` test once that the next few bytes of output, or the next symbol, fit, and trap if they do not; `compress_block()` tests that a whole symbol is left, `deflate_stored()` that 4 bytes are pending. `set_buffers()` sets `pending` and `sym_next` to 0, and `deflateCopy()` sets them again. Two tests for room subtract where stock adds | trees.c needs 66 checks instead of 129, deflate.c 145 instead of 213: every write to the two buffers is proven. A test traps only where one of the checks it covers would have: the gzip header asks for up to 7 bytes more than it writes, but `pending` is 0 there. It stops without the "Bounds check failed" message. Built without `-fsafe-c-bounds=proven`, the port keeps its other checks and gains the tests, at the same speed; built as plain C, the two macros are empty |
| `deflate_state`'s invariant also says `strstart + lookahead <= window_size`, `window_size == 2 * w_size` and `w_size <= 32768`. `strstart` and `lookahead` are set together, before the loop that inserts a match's strings, which goes over them with a local `str`; `deflate_rle()` sets them before its tally, which reads neither. `longest_match()` returns `match_start` through a parameter, and `slide_hash()` takes the two tables. `fill_window()`, `deflate_stored()`, `deflate_slow()` and `set_buffers()` trap where the input would not fit the window, which no sequence of documented calls was seen to reach. `deflate_stored()` sets `lookahead` to 0 and `deflate_fast()` drops a match from before; both change something only where `deflateResetKeep()`, which zlib.h exports and does not document, left input in the window | deflate.c needs 123 checks instead of 145. `deflate_slow()` gains one test per match and one per flushed block, `deflate_fast()` one per call, and no loop gains a test per byte. Each write to one of these fields must be proven, so a new one that is not is an error in every build |
| `lm_init()` no longer sets `window_size` | it is the window's count, set with it; the value (2 * `w_size`) is the same |
| `deflate_state`'s invariant also says `w_mask < w_size`, `255 <= hash_mask < hash_size`, `ins_h <= hash_mask`, `block_start <= strstart` and `lit_bufsize` is 1 to 32768. `fill_window()` stops `block_start` where a `long` would overflow. `deflate_stored()` tests, once per block, that the block is in the window; it stops where a bounds check did, without the "Bounds check failed" message | deflate.c needs 66 checks instead of 123: every access to `head` and `prev` by a masked index, and every block handed to `_tr_flush_block()`, is proven |
| `deflate_state`'s invariant also says `0 < pending_buf_size`; `deflate_stored()` tests once per call that `avail_in` did not grow, which `read_buf()` never does; `_tr_tally()` indexes its two tables with `(uch)lc` | deflate.c needs 62 checks instead of 66 and trees.c 39 instead of 41. `lc` is a byte or a length code already, so the casts change nothing |
| `deflate_state`'s invariant also says `512 <= w_size`, `prev_length <= 258` and `match_length <= 258`; `fill_window()` says that it leaves 262 bytes after `strstart`, `longest_match()` takes that and returns at most 258, and its loop says `best_len` is 0 to 258 | deflate.c needs 39 checks instead of 62: what `longest_match()` reads through `scan` is proven, except `scan[best_len - 1]` before the loop, which needs that `strstart` is not 0. What it reads through `match` is checked: `cur_match` comes from `prev[]`, and nothing says that an entry there is below `strstart`. No test is added and no value changes |
| Trees have their sizes: `build_tree()` takes the tree and `elems` (it holds `2 * elems + 1`) and returns `max_code`, which `build_bl_tree()`, `scan_tree()`, `send_tree()` and `send_all_trees()` take with its range; `compress_block()` takes trees of `L_CODES + 2` and `D_CODES`. `_length_code` is a struct whose codes are below `LENGTH_CODES`, as `_dist_code` is | trees.c needs 41 checks instead of 66. |
| `pqdownheap()` and `gen_bitlen()` take the tree with the number of its nodes, and state which elements of `heap[]` are nodes of that tree: `_Pre(s->heap[1 ... s->heap_len] < nodes)`, and from `heap_max` on for `gen_bitlen()`, which takes `max_code` from `build_tree()`. The loops of `build_tree()` state the same in their `_Invariant`s, and `pqdownheap()`'s `_Writes` says that it changes only these elements | trees.c needs 19 checks instead of 39. No test is added, and the state's layout is as before: the two functions gain arguments, and no longer carry a tree's bounds |
| `deflateCopy()` copies `z_stream` and the state with struct assignments, not `zmemcpy` | a struct assignment keeps each pointer with its bounds |
| `set_buffers()` says which sizes it leaves; `deflateCopy()` reads the source's buffers and sizes into locals before it writes the new state | a write to one state may change another, as far as the compiler knows. deflate.c needs 38 checks instead of 39 (not with `LIT_MEM`) and, with the size of `static_tree`, trees.c 18 instead of 19 |
| `deflate_state`'s invariant also says `insert <= strstart`; where the window slides, `insert` is lowered before `strstart`, not after | deflate.c needs 35 checks instead of 38: where `fill_window()` starts the hash again, the string is in the window. Both orders leave the same values. No test is added |
| `read_buf()` moves `next_in` and `avail_in` together, after the copy | a counted pointer is stored with its count |
| `flush_pending()`, `deflate_stored()`: `next_out` and `avail_out` move together; `next_out_of()` returns `next_out`, trapping if null | `deflate()` returns `Z_STREAM_ERROR` for a null `next_out` before compressing, so it never traps |
| `deflate_stored()` keeps `in`, `next_in` at the start of the call, and reads back the bytes it copied from `in` | stock read them at `next_in - used`; a pointer reloaded from `next_in` only knows the space ahead of it |
| `read_buf()` returns 0 if `next_in` is null | `deflate()` allows a null `next_in` only with `avail_in` 0, when stock returns 0 too |
| `slide_hash()` slides each table with `slide_table()`, an index loop to the table's count | the same result; checked once per table, not once per entry, and it vectorizes as stock's loop does. Before this, slides were 8% of the time at level 1 |
| The gzip header states read `extra`, `name` and `comment` through `gz_field()`, which gives each its size (see above); `deflateBound()` counts the strings with `gz_strsize()` | `gzhead_of()` returns `s->gzhead`, trapping if null: the states from `EXTRA_STATE` to `HCRC_STATE` are entered only with a header |
| `_tr_flush_block()`, `_tr_stored_block()` take `const Bytef *` and are passed `Z_NULL` or a window pointer, without casts to `charf *` | a cast between `char` and `unsigned char` pointers drops the bounds. `_tr_stored_block()` traps if `buf` is null with a length (never: deflate passes null only with 0) |
| `trees.c`: casts like `(ct_data *)s->dyn_ltree` are dropped | they changed nothing but the type spelling, and a cast drops the bounds |
| `deflateSetDictionary()`'s dictionary, `deflateGetDictionary()`'s buffer and length, `deflatePending()`, `deflateUsed()`'s out parameters, `deflateSetHeader()`'s header: counted or `_Nullable` in `zlib.h` | each may be null, as zlib.h says |
| `zunported.h` also declares `crc32_z()` and `z_errmsg` | deflate calls them; they are in plain C files |
| With `LIT_MEM`, `d_buf` is made from the allocation in an `__unsafe` block | a `Bytef *` cannot be turned into a `ushf *` (alignment); see below |

Not ported: `ZLIB_DEBUG` (its `z_error(char *)` and `fprintf` calls do not compile under Safe C, as for inflate) and
`UNALIGNED_OK` (it reads `ush` through `Bytef` pointers). `FASTEST` and `LIT_MEM` build and pass the round trips.

`compress.c` would need `dest` counted by `*destLen`, and Safe C rejects a count behind a pointer ("pass the count by value").
Ported, it would have to forge `dest` from `*destLen` in an `__unsafe` block, which checks nothing a plain C `compress()`
does not: its `deflate()` calls are checked either way.

### Trusted code

| Site | What it vouches for |
|---|---|
| `zalloc_bytes()` (`deflate.c`) | the application's `zalloc` returned `items * size` bytes (zlib.h's contract for it) |
| `zalloc_pos()` | the same, for `items` `Pos` entries |
| `state_at()` | the same, for `sizeof(deflate_state)` bytes, set by a struct assignment before use |
| `zfree_state()` | passing the state to `zfree` as a `void *`: it came from `zalloc_raw()` and is not used after |
| `gz_field()` | with `extra_max` 0: `extra` holds `extra_len` bytes (zlib.h's contract for writing) |
| `gz_strsize()` | with `name_max` or `comm_max` 0: the string ends in a 0 (zlib.h's contract) |
| `deflateGetDictionary()` | the caller's `dictionary` holds the `len` bytes copied. zlib.h asks for up to the window size and has no way to be told it |
| `set_buffers()`, only with `LIT_MEM` | `zalloc`'s memory is aligned for `ush`, and `d_buf` starts at an even offset |
| `zunported.h` | as for inflate, plus `crc32_z()` and `z_errmsg` |

Everything else in `deflate.c` and `trees.c` is checked.

### Tests

`test/deflate.c` (run by `test/run.sh`, so by `../test-ports.sh` in all three configurations) builds the port and stock
zlib into one program, as `test/diff.c` does for inflate:

| Run | Result |
|---|---|
| Round trips: empty, 1 byte, 100 KB of one byte, 64 KB random, 200 KB of text, 1.2 MB mixed (text, runs, random, copies from up to 60 KB back); each at levels 0 to 9 and all five strategies, zlib, raw and gzip wrappers, windowBits 9 to 15, memLevel 1 to 9; input in chunks of 1 to 70,000 bytes, room for output in chunks of 1 to 40,000, a partial, sync, full or block flush between chunks now and then (300 runs) | every return code, `total_in`, `total_out`, `adler`, `data_type` and output byte the same as stock zlib, and stock inflate gives back the input |
| `deflateParams()` between chunks (level and strategy both changing, including to and from level 0), `deflateTune()`, `deflatePending()`, `deflatePrime()`, `deflateBound()`, `deflateReset()` | the same as stock zlib |
| `deflateSetDictionary()` (zlib, raw, shorter and longer than the window, a 512-byte window), `deflateGetDictionary()` into a buffer of exactly the size it reports | the same as stock zlib |
| `deflateCopy()` mid-stream at levels 0, 3, 6, 9, with an allocator that fills new memory with 0xa5; both streams finish | the same bytes from both, and the same as stock zlib |
| gzip headers: a 3,000-byte extra field and a 1,000-byte name through a 512-byte `pending_buf` (memLevel 1), 1 to 7 bytes of output per call, with and without header CRC, with the `*_max` sizes 0 and set to exactly the space | the same as stock zlib; stock inflate reads every field back |
| `deflate trap extra`: `extra_len` 17 with `extra_max` 16 | traps ("Bounds check failed"); `run.sh` checks this under Safe C |
| `deflate trap name`: an 8-byte name with no 0, `name_max` 8 | traps |
| `FASTEST`, `LIT_MEM` (by hand: `-D` added to `run.sh`'s flags) | the round trips and API tests pass |

Mutants, each on a copy, `test/run.sh 200` under Safe C:

| Mutant | Caught by |
|---|---|
| `longest_match()` without its `scan < strend` test | bounds check in `longest_match` |
| `deflate_rle()` without its `scan < strend` test | bounds check in `deflate_rle` |
| `deflate_stored()` copying the window to `next_out` without limiting it to `len` | bounds check in `deflate_stored` |
| `flush_pending()` copying one byte more | bounds check in `flush_pending` |
| the gzip extra field copy one byte long | bounds check in `deflate` |
| `pending_buf_size` one short | differs from stock zlib |
| `deflate_stored()` reading the history from one byte before | differs from stock zlib |
| `send_tree()`'s guard entry one further on | differs from stock zlib |
| `deflateSetDictionary()` taking the tail one byte early | differs from stock zlib |

### Cost

`test/run.sh bench-deflate FILE`: 10 MB of mixed data (5 MB of LLVM C++ source, 3 MB of executables, 2 MB random),
`deflate()` of the whole buffer at once, both built by the same compiler at -O2, median of 5 runs:

| Build | Level 1 | Level 6 | Level 9 |
|---|---|---|---|
| stock, CPU cycles | 424M | 1,153M | 2,832M |
| Safe C, CPU cycles | 541M | 1,443M | 3,672M |
| Safe C speed | 0.78x | 0.80x | 0.77x |
| Safe C instructions run | 2.2x | 2.1x | 2.2x |
| `longest_match()` made `_No_bounds_checks` (measurement only) | 0.87x | 0.94x | 0.99x |
| before `slide_table()` (slides checked per entry) | 0.70x | 0.74x to 0.77x | 0.70x to 0.72x |

The machine was shared with a large build while this was measured (load average about 30), so wall-clock MB/s moved by 2x
between runs. The table gives CPU cycles from `/usr/bin/time -l` (median of 5, a driver that compresses the buffer once
per run), which held steady; on a quieter machine earlier, `bench-deflate`'s wall-clock ratios agreed with the cycle ratios
to within 0.03. Rerun `bench-deflate` on an idle machine before quoting MB/s.

Where the time goes (a sampling profile, and the row above): at levels 6 and 9 nearly all of it is `longest_match()`,
which checks each candidate's bytes and each `prev[]` link. At level 1 about two fifths is; the rest is spread over `deflate_fast()` and `deflate_slow()` (the hash insert and the symbol tally check
`window`, `prev`, `head` and `sym_buf` on every byte) and `compress_block()` (each byte of output is checked against
`pending_buf_size`). Code compiled from the ported sources without
`-fsafe-c` runs the same number of instructions as stock, so the cost is the checks, not the changes. Moving the inner
compare of `longest_match()` to a counted helper or to `_Slice`s did not help: the compiler keeps a check per byte in
both, though `safec.h` says a loop over a slice needs none (reported with a minimal repro).
