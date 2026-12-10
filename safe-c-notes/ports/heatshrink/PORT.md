# heatshrink in Safe C

[heatshrink](https://github.com/atomicobject/heatshrink) (7d419e1, ISC) is LZSS compression for microcontrollers. Its decoder reads
whatever a device is sent. Ported in static mode (`HEATSHRINK_DYNAMIC_ALLOC 0`), as it is used on devices: buffers inside the struct,
no `malloc`. `original/` is the code as it was, with the same setting.

| | |
|---|---|
| Unchanged code under `-fsafe-c` | 4 errors in 971 lines, all one thing: the output buffer's length is not tied to its pointer |
| Port | `__counted_by` on the four buffer parameters and on the output struct, which became a `_View`; one local for a count that was reused. No `__unsafe` |
| Against the original (`run.sh`) | 400 rounds: compress, decompress, and decompress damaged and random bytes, in random chunk sizes: 1,600 of 1,600 the same, every round trip gives the data back |
| Original under ASan and UBSan | no errors on the same input |
| Speed (1 MB, `-O2`) | compress 37 ms against 33; decompress 9 against 10 |

## Static bounds (2026-12-03)

The decoder builds with static bounds: every access is proven at compile time and no check runs. The encoder followed
on 2026-12-10 (below).

| | |
|---|---|
| Unproven sites, decoder | 5 before; 4 with the same prover and no source changes; 0 after |
| Contracts | `_Invariant(input_index <= input_size && input_size <= 32)` on `heatshrink_decoder` (static allocation only), `_Invariant(output_size <= buf_size)` on `output_info` |
| Other changes | `output_info` holds the output count itself, copied to `*output_size` after each step; `get_bits` tests `input_index == input_size` (the same test as `input_size == 0`, since both reset together); `sink` copies byte by byte, checking room at each byte (`input_size + n <= 32` relates three values); `reset` clears the index before the size; `push_byte` checks room (its callers checked before calls the prover does not see through) |
| Against the original (`run.sh`) | the same 1,600 of 1,600 |

## Static bounds, encoder (2026-12-10)

The encoder builds with static bounds too, so no bounds check runs anywhere in heatshrink.

| | |
|---|---|
| Unproven sites, encoder | 16 before; 0 after, with the prover's room check for a library call into an array at a variable offset (`save_backlog`'s `memmove` is unchanged) |
| Contracts | `_Invariant(match_scan_index <= input_size && input_size <= 256)` on `heatshrink_encoder` (static allocation only); `_Post(return == 256)` on `get_input_offset` and `get_input_buffer_size`, `_Post(return == 16)` on `get_lookahead_size`; `_Invariant(output_size <= buf_size)` on `output_info`. 256 and 16 are `1 << HEATSHRINK_STATIC_WINDOW_BITS` and `1 << HEATSHRINK_STATIC_LOOKAHEAD_BITS`: a contract takes no shift, and each `_Post` is proved at its return, so a changed setting is a compile error, not a wrong fact |
| As the decoder | `output_info` holds the output count, copied to `*output_size` after each step (and before the flush falls into `HSES_DONE`); `sink` copies byte by byte; `reset` clears `match_scan_index` before `input_size`; `push_bits` checks room at each byte it writes |
| Search | `find_longest_match` compares at indices `p` and `n` that step together instead of `pospoint[k]` and `needlepoint[k]` (`end + k` is a sum of two values); it returns no match unless `end < end + maxlen <= 512`, and follows the index chain while `pos < end` as well as `pos >= start`. The non-index search (`HEATSHRINK_USE_INDEX 0`) is not compiled in this configuration and is unchanged |
| Tests that never fail | the room checks in `push_bits` and `st_flush_bit_buffer` (callers checked first, through `can_take_byte`, which the prover does not see through); `match_scan_index < input_size` before its increment and `match_length <= input_size - match_scan_index` before the step past a match (both held before a call or a state change the prover does not follow); the `end`/`stop` and `pos < end` tests in the search. Each states what the code already relied on |
| Other changes | `do_indexing` indexes `hse->buffer` and `hsi->index` directly, not through pointer locals; `push_literal_byte` adds `match_scan_index - 1` without the `uint16_t` wrap, the same value mod 2^16 |
| Against the original (`run.sh`) | 1,600 of 1,600 the same at 400 rounds, 8,000 of 8,000 at 2,000 |
