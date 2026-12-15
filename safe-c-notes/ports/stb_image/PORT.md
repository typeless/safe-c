# stb_image under Safe C

Source: [nothings/stb](https://github.com/nothings/stb) `6b5799b` (2026-11-19), `stb_image.h` v2.34, 7,812 lines. The pristine
copy is the first commit of this directory, and `orig/` keeps it for the tests. Ported by an agent.

Result: `stb_image.c` (the implementation, 11 lines of configuration around `stb_image.h`) compiles under `-fsafe-c`, with
`-include safe-c/stb_image.c.h` (its types file, which the build must pass), with
**ownership checking on** and no errors or warnings. There is one `__unsafe` function in the port. Every
pixel and every failure reason is the same as the original's on 109 valid images and 90,000 damaged ones. Speed is 0.85x the
original (0.79x the original with its NEON kernels), measured 2026-12-14 (Cost).

## Scope

| In | Out |
|---|---|
| Decoding from memory: `stbi_load_from_memory`, `stbi_load_16_from_memory`, `stbi_load_gif_from_memory` (every frame), `stbi_image_free` | `FILE *` and callback input (`STBI_NO_STDIO`; the callback API is removed) |
| PNG (every color type and bit depth, Adam7, tRNS, palettes), JPEG (baseline, progressive, every subsampling stb_image takes, restart markers, Adobe RGB, CMYK, YCCK), BMP (1 to 32 bits, bitfields, OS/2 and V3/V4/V5 headers), GIF (static and animated, every disposal mode) | HDR, PSD, PNM, TGA (`STBI_ONLY_*`), and float output (`STBI_NO_LINEAR`) |
| `stbi_info_from_memory`, `stbi_info2_from_memory`, `stbi_is_16_bit_from_memory`, `stbi_is_hdr_from_memory` (always 0), the flip, premultiply and iPhone flags | SIMD kernels (`STBI_NO_SIMD`): the scalar ones give the same pixels, which the bench checks |
| `stbi_zlib_decode_malloc`, `_guesssize`, `_guesssize_headerflag`, `_noheader_malloc` | `stbi_zlib_decode_buffer` and `_noheader_buffer` (they write into the caller's buffer, which the port's zlib output, an owned buffer, does not do) |

The code for what is out stays in `stb_image.h` as it was, under its `#ifndef`s; `stb_image.h` stops with `#error` if it is
configured to compile any of it.

## What changed

| Change | Why |
|---|---|
| `stbi__context` is a `_View`: the caller's buffer with its length, read by index (`pos`), not two pointers | every read is checked against the buffer's length; `stbi__skip` stops at the end instead of making a pointer past it |
| Decoders take the context as a parameter (`stbi__jpeg`, `stbi__png` held a pointer to it) | a struct that owns buffers cannot also hold a borrow |
| JPEG: the entropy decoder's state (bit buffer, marker, EOB run, spectral selection, DC predictions) is a sub-struct, `stbi__jpeg_scan`, passed beside the Huffman tables | the decoder writes that state and reads tables of the same `stbi__jpeg`; two arguments that reach one owner, one of them changeable, are rejected |
| JPEG planes, line buffers and coefficients are owned `__indexable` pointers in `img_comp[]`; no 16-byte alignment (`raw_data` and `raw_coeff` are gone) | the alignment was for the SIMD kernels, made by casting an address to an integer and back |
| JPEG resampling: offsets into the plane (`line0`, `line1`) instead of pointers; a resampler returns nothing, and a component that needs none has no resampler (its row is read from its plane) | `resample_row_1` returned its second argument, which a borrow rule does not allow |
| PNG: 16-bit images are bytes (native order) all the way to `stbi_load_16_from_memory`, which copies them into a `stbi__uint16` array; samples are read and written with `memcpy` (`stbi__get16n`, `stbi__put16n`) | casting `stbi_uc *` to `stbi__uint16 *` is rejected (alignment); the copy costs only the 16-bit API |
| PNG: the decompressed data is a local of `stbi__parse_png_file`, not a field | `stbi__create_png_image` reads it while it replaces `out` in the same struct |
| zlib: input (`stbi__zbuf`, a `_View`) and output (`stbi__zout`, an owned buffer with a write index) are two structs | the same borrow and owner split; a match is copied between two `_Slice`s, checked once |
| GIF: the frames go into one buffer that doubles (then is cut to size), and "restore previous" is an offset into it; the stb_image list of frames copied into one buffer at the end is gone | a frame list holds borrows into itself; cutting to size makes the buffer's bounds the image's |
| GIF: `color_table` is a copy of the palette in use, not a pointer into the same struct; `stbi__process_gif_raster` and `stbi__gif_load_next` return status codes, not `g->out` or the context's address as an end marker | a struct cannot point into itself; a pointer used as a flag |
| Loaders return `stbi_uc *_Owned __indexable`; `stbi__malloc` is `alloc_size`, and the `stbi__malloc_mad*` helpers return bytes | the bounds travel with every buffer; `void *` does not say what it holds |
| The failure reason is a `_Static` pointer in a `_Thread_local` struct; the three global flags are `_Atomic` | a global may not hold a pointer except as a field; any thread may set the flags |
| `stbi__errpuc` is a function returning a typed null | the macro made a pointer from an integer |
| `stbi__free_jpeg_components` frees all four components; `stbi__do_png` and it are `_Empties` | so the checker knows the struct is empty when it is freed |
| An empty IDAT chunk before any data reads nothing (`idata` stays null) | found by the fuzz test: the first version of the port rejected it |
| `stbi__convert_16_to_8` frees its input when the size check fails | the original leaks it there; the checker requires it |

## Trusted code

| Site | Why |
|---|---|
| `stbi_load_gif_from_memory` is `__unsafe` (12 lines) | it hands the delays array to a C caller through `int **delays`, which may be uninitialized on entry (stb_image's API), so it cannot be an owner out parameter; Safe C has no way to give an owner away through an `_Unchecked` slot. `stbi__load_gif_main`, which makes the array, is checked |

No `__unsafe`. The public functions return `__unsafe_indexable` pointers: the image's size is in `*x`, `*y` and the channel
count, which the pointer type cannot name, so a Safe C caller would need its own wrapper to index it. The `__counted_by(len)`
on the input buffer is believed for a plain C caller, as zlib's `avail_in` is. A negative `len`, which read nothing in the
original, now stops the program.

## Cost

`diff -u orig/stb_image.h stb_image.h`: 1,025 lines added, 1,015 removed (of 7,812). Of the added lines, 116 are comments,
72 differ from the line they replace only in annotations, and 837 are other changes (most of them annotated too).
Annotations in the added lines: 171 `_Nullable`, 137 `__indexable`, 101 `_Owned`, 41 `__counted_by(_or_null)`, 32 `_Take`,
17 `__unsafe_indexable`, 9 `_Slice`, 5 `_Static`, 4 `_View`, 3 `_Unchecked`, 2 `_Empties`, 1 `__unsafe` function.

Speed, `test/run.sh bench` (the 109 valid images, 20 decodes each, best of 7, all at -O2, on this Mac, arm64):

| Images | Port vs original (no SIMD) |
|---|---|
| PNG | 0.65x |
| JPEG | 0.65x |
| BMP | 0.52x |
| GIF | 0.53x |
| all | 0.66x |
| all, against the original with its NEON kernels | 0.62x |
| the port's sources built without Safe C (`CONFIG=system`) | 0.97x |

The Static bounds edits (2026-12-14) change no speed: the same bench gives 0.85x for all images against the original without SIMD both at 7e72ccc, before them, and after them (0.80x and 0.79x against NEON). After the fifth edit (551 to 452) it is 0.85x again (0.81x against NEON). The table above is older than both.

Hot functions without run-time checks (`__unsafe _No_bounds_checks`, the escape Safe C has for an audited hot loop,
like Rust's `get_unchecked`), same bench, output still identical on all 109 images. Not applied in the port; measured on
a copy:

| Functions unchecked | Speed |
|---|---|
| none (the port) | 0.67x |
| 3: `idct_block`, `YCbCr_to_RGB_row`, `resample_row_hv_2` | 0.77x |
| 7: also `jpeg_decode_block`, `jpeg_huff_decode`, `zhuffman_decode`, `create_png_image_raw` | 0.81x |
| 13: also `get8`, `grow_buffer_unsafe`, `extend_receive`, `zget8`, `fill_bits`, `parse_huffman_block` | 0.85x |

So the restructuring costs about 3% and the checks the rest. Constant offsets (`o[0]` to `o[7]`) carry `nuw` since
6cc0ad01, which folds the checks they imply (the IDCT went from 102 to 57 branches), but the time is in loops with
variable indices, so the bench barely moved (0.66x to 0.67x). In JPEG the checks are spread over the Huffman decoder, the
IDCT and the color conversion; checking the color conversion's rows and the 2x2 resampler's rows once (`_Slice`) instead of
per byte took JPEG from 0.61x to 0.65x. BMP and GIF spend their time in byte-at-a-time reads (`stbi__get8`), each checked.
The images are small (up to 320x240), so per-image costs (the zeroed allocations) count too.

## Tests

`test/run.sh` (in `../test-ports.sh` with 3,000 cases, once per configuration: `safec`, `system`, `asan`):

| Test | Result |
|---|---|
| 109 valid images (`test/images`, made by `test/gen.sh`: libpng, libjpeg-turbo's `cjpeg` and libjpeg, giflib, BMPs by hand), every API, every requested channel count 0 to 4, 8- and 16-bit, GIF with and without delays, flipped and not | the same result, size, channels, pixels (17.3 MB compared) and delays as the original, which is built with plain clang; also against the original with NEON |
| 90,000 damaged images (seeds 1 to 3, 30,000 each: bytes changed, cut short, or both, from the valid ones) | every one the same as the original, failure reasons included. None stopped the port: stb_image 2.34 has had its fuzzing bugs fixed, and the port kept the fixes |
| The fuzz gate, with `stbi__get8` reading one byte past the end (a planted bug) | fails at case 0: "the port stopped, and ASan finds nothing in the original" |
| The fuzz gate, with the CVE-2021-28021 fix taken out of both and its reproducer added to the images | the port traps where ASan reports the original's overflow, and the gate accepts those; it also caught one case where the port trapped on an over-wide shift (a Safe C check) where ASan saw no memory error, and failed |
| The same sources with ASan (`CONFIG=asan`) and plain clang (`CONFIG=system`) | identical; under UBSan the original and the port both overflow signed ints in the IDCT on damaged input, which is not a memory error, so the `asan` configuration is ASan alone |

Found on the way, in stb_image 2.34 itself: top-down BMPs (negative height) are rejected as "bad size". The height check
compares the unsigned `img_y` with `STBI_MAX_DIMENSIONS` before taking its absolute value. The port keeps the behavior
(three of the valid BMPs test it).

## CVEs

`test/cve.sh` (run by `run.sh`). The reproducers are the ones attached to the reports (`test/cve/`). Each is first run as its
report calls the library; then the bug is put back into a copy of the original 2.34 and a copy of the port, the same way
in both, and run again. The first column below was measured once, on the releases from the stb repository's history, built
with ASan (not part of the gate: they are not vendored).

| CVE | Bug | Reproducer on the release it was found in (ASan) | Pinned original and port | Bug put back: original (ASan) / port |
|---|---|---|---|---|
| CVE-2021-28021 | `stbi__extend_receive`: a DC code over 15 indexes `stbi__jbias[16]` | 2.26: global-buffer-overflow | both reject ("bad huffman code") | global-buffer-overflow / **Safe C trap** in `stbi__extend_receive` |
| CVE-2022-28042 | `stbi__build_huffman`: a size list past 257 entries overwrites the struct; reported as a heap use after free | 2.26, 2.27: heap-use-after-free | both reject ("bad DHT header") | ASan sees nothing (the writes stay inside `stbi__jpeg`) / **Safe C trap** in `stbi__build_huffman` |
| CVE-2022-28041 | signed integer overflow of the DC prediction | no memory error on 2.26 to 2.34 (UBSan only, per the report) | both reject ("can't merge dc and ac") | not a memory error; with the overflow tests taken out the reproducers are still rejected by other tests. Not reproduced |
| CVE-2023-45661 | GIF: the "two back" frame pointer before the output buffer | 2.28: decodes; ASan sees nothing on this machine | both reject ("bad code size") | written in as the frame to restore taken two frames back: heap-buffer-overflow / **Safe C trap** in `stbi__load_gif_main` |
| CVE-2023-45662 | GIF: frames flipped with the wrong bytes per pixel | 2.26 to 2.28: heap error in `memmove` | both reject ("bad code size") | heap-buffer-overflow in `stbi__vertical_flip` / **Safe C trap** there (after cutting the frame buffer to size: before, the over-read stayed inside its spare room) |
| CVE-2023-45664 | GIF: double free on the out-of-memory path | 2.27, 2.28: double free | both reject ("zero pixels") | the decode buffer freed twice: attempting double-free / **does not compile** ("freed: this is a borrow, not an owner; move a field out with '_Take(...)'") |
| CVE-2023-45666 | GIF: `*delays` freed or not depending on the path (double free or leak) | 2.26 to 2.28: ASan stops on the allocation size (it needs `allocator_may_return_null=1`) | both reject ("bad code size") | the same double-free pattern as 45664: rejected at compile time. In the port the delays array has one owner until it is handed to the caller |
| CVE-2023-45667 | GIF: uninitialized `z` used after a failed load (MSan) | not reproduced: no MSan on macOS | both reject ("not GIF") | not put back: the port's GIF loader flips only on success, and Safe C rejects a local read before it is set |
| CVE-2023-45663 | TGA, HDR: uninitialized memory disclosed | out of scope (TGA and HDR are not ported) | | |
| CVE-2021-42715, CVE-2021-42716 | HDR, PNM: denial of service | out of scope (HDR and PNM are not ported) | | |

`cve.sh` fails if a reproducer behaves differently in the original and the port or shows a memory error, if a planted bug
no longer applies, if ASan finds nothing in the original (except for CVE-2022-28042, marked as ASan-blind), or if the port
is not stopped.

## Compiler gap found

The ownership checker loses the `_Take` of one `__indexable` owner field when another `__indexable` owner field of the same
struct is taken (a false positive; it rejects correct code):

```c
typedef struct { unsigned char *_Owned _Nullable __indexable a, *_Owned _Nullable __indexable b; } two;
int t(two *_Empties p) { free(_Take(p->a)); free(_Take(p->b)); return 0; }
// error: 'p->b' may still own memory when the function returns
```

Seen: two `__indexable` owner fields, taken in either order: rejected. An `__indexable` field then a plain one, taken in that order: rejected. A plain field then an `__indexable` one, taken in that order: accepted, and so is a struct with one `__indexable` owner. The port works
around it: `stbi__png.idata` carries a count instead of bounds. Not fixed here (the task did not include compiler changes).

## Files

| File | What |
|---|---|
| `stb_image.h`, `stb_image.c` | the port, and its one implementation file with the configuration |
| `orig/stb_image.h` | the pristine copy |
| `safec.h` | the vendored marks, for other compilers |
| `test/run.sh` | the tests above; `run.sh bench` for speed |
| `test/diff.c`, `test/orig.c` | the differential driver, and the original behind `orig_*` names |
| `test/cve.sh`, `test/cve.c`, `test/impl.c`, `test/cve/` | the CVE checks and reproducers |
| `test/gen.sh`, `test/gen.c`, `test/images/` | the valid images and how they were made |

## Static bounds (2026-12-14)

stb_image still builds with runtime bounds: 418 sites are unproven (`../census.sh`), 582 before. The edits and the sites they
leave follow port-specification.md; the contracts are in `stb_image.h`, since the types-file form fails for this port (port-specification.md, Prerequisites by port).

| | |
|---|---|
| Edit | the resample kernel type `stbi__resample_kernel` and its four kernels (`v_2`, `h_2`, `hv_2`, `generic`) take `in_near` and `in_far` as `__counted_by(w)` instead of `__indexable`. One change: a kernel left `__indexable` no longer converts to the type (2 other errors) |
| Cause | the kernels read the input rows with bounds the prover did not know (`skip bounds`) |
| Closes | 15: 3464:29, 3464:42, 3476:25, 3483:17, 3484:33, 3485:33, 3650:24 (input reads); 3504, 3505, 3507 (2), 3515 (2) (`hv_2`'s input slices); 3957, 3958 (the call's rows of `plane` moved below their start) |
| Opens | 2: the call at 3956, where the two rows of `plane` must hold `w_lores` bytes (they do: `w_lores` is the component's `x`, and a row is `w2 >= x` bytes) |
| Tried, not made | `out` as `__counted_by(w * hs)`: with the inputs counted, it closes one site at the call and opens one, so the count stays 569. The 10 writes to `out` (3464, 3476 (2), 3480, 3481, 3484, 3485, 3487, 3488, 3650) say the prover does not know `out`'s bounds; with the count they would need `i < w * hs`, a product the prover does not keep. The call's `linebuf` (3956:28, moved below its start) stays unproven with `out` |
| Left, a local alias | 6 reads through `h_2`'s `input = in_near` (3480, 3481 (2), 3487 (2), 3488) now say the prover does not know where `input` points in its bounds; the third edit closes them |
| Not examined | 9 other errors in `hv_2`'s slices (`out_n`, `in_near_n`, `in_far_n`) were there before and the edit does not touch them; the third edit closes 3511 (2), and 7 remain (3503, 3507 (2), 3512, 3516, 3517, 3519) |

Second edit, 569 to 560: contracts in `stb_image.h`. Without any one of them the count is higher: without `extend_receive`'s 563, `get_bits`'s 562, `out_row`'s 562, `decode_block`'s 561, `prog_dc`'s 561.

| | |
|---|---|
| Edit | `_Pre(0 <= n && n < 16)` on `stbi__extend_receive`, `_Pre(0 <= n && n < 17)` on `stbi__jpeg_get_bits`, `_Pre(0 <= k && k < 4)` on `stbi__jpeg_out_row`, `_Pre(0 <= b && b < 4)` on `stbi__jpeg_decode_block` and `stbi__jpeg_decode_block_prog_dc` |
| Cause | each indexes a table (`stbi__bmask`, `stbi__jbias`, `img_comp`, `dc_pred`) with a parameter its callers bound |
| Closes | 2147, 2148, 2150 (`extend_receive`); 2160, 2161 (`get_bits`); 3875 (2) (`out_row`); 2208, 2209, 2210 (`decode_block`); 2264, 2265, 2266 (`prog_dc`) |
| Opens | 4: the calls at 2955 and 2986 (`decode_block`) and 3024 and 3058 (`prog_dc`), whose `n` is a component index read from `z->order[]`, an array element the prover does not track. Gap row: untracked memory (closing-fact-gaps.md, facts on array contents); left unproven for Phase 2 |
| Tried, not made | `_Post(return >= 0)` on `stbi__bit_reverse` (for `z->fast[j]` at 4192): its return, a shift of `stbi__bitreverse16(v)`, is not proven non-negative; 569 to 570 |

Third edit, 560 to 553: the resampler pointer promises its width.

| | |
|---|---|
| Edit | `resample_row_func` is declared at the kernel type (1941) as a pointer to a function with `_Pre(0 < w)`, the `resample_row_hv_2_kernel` field takes that type, and each of the four kernels has `_Pre(0 < w)` in `safe-c/stb_image.c.h`, the port's types file, which restates `stbi_uc`. One change: a kernel without the `_Pre` does not convert to the pointer (`a call through the converted pointer would not prove` it), and `_Pre` cannot go on the function type itself (`_Pre and _Post apply to a function or a pointer to a function`) |
| Cause | `h_2` and `hv_2` read their first one or two inputs before any test of `w`; `w` is `w_lores`, at least 1 |
| Closes | 8: the 6 `input` reads in `h_2` (3480, 3481 (2), 3487 (2), 3488); 3511 (2), `hv_2`'s first input reads |
| Opens | 1: the call at 3956, `0 < r->w_lores`; `w_lores` is `(img_x + hs - 1) / hs` (3928) with `img_x >= 1`, a quotient the prover does not bound below. Gap row: transfer (division); the source has the fact, so the site stays unproven for Phase 2 (port-specification.md) |

Fourth edit, 553 to 551, and the other contracts the errors suggest (each tried over the 553 of the third edit).

| | |
|---|---|
| Edit | `_Invariant(bgindex < 256)` on `stbi__gif` |
| Cause | `bgindex` is `stbi__get8`'s result or -1, and the two `pal[g->bgindex]` reads follow `bgindex >= 0` |
| Closes | 6631, 6692 |
| Opens | none |
| Tried, not made | `_Pre(depth >= 0)` on `stbi__create_png_image_raw`: closes 4833 and opens its two calls (4911, 4928), 554 |
| Tried, not made | `_Post(return <= 255)` on `stbi__get8`, for `pal[v]` at 5712-5714: closes nothing, 553; the cause is not traced (the error asks `0 <= v` too, and `v` is an `int`) |
| Tried, not made | `_Invariant(0 <= tq && tq < 4)` on `struct stbi__jpeg_comp`, for `dequant[tq]` at 2955, 2986, 3098: closes nothing and opens the write at 3288, which stores `stbi__get8(s)` before testing it, 554 |
| Not made | `_Invariant(0 <= depth && depth < 9)` on `stbi__png`, for 5221: false, since `depth` is 16 for a 16-bit PNG; 5221 is on the path where `depth` is not 16, a fact on a field tested at 5163 before calls |
| Tried, not made | `__counted_by_or_null(img_n * x * y)` on `stbi__convert_format`'s `data`, for the `src` reads: 551 to 554. 26 `src` reads (1739-1750) no longer say the bounds of `src` are unknown and say instead the prover does not know where `src` points: its offset is `j * x * img_n`, a product; the four callers open |

Fifth edit, 551 to 452: bounds the decoder's component counts. Without the `img_n` invariant the count is 548, without the `scan_n` invariant 454, without the `_Pre` 453.

| | |
|---|---|
| Edit | `_Invariant(0 <= img_n && img_n <= 4)` on `stbi__context`; `_Invariant(0 <= scan_n && scan_n <= 4)` on `stbi__jpeg`; `_Pre(num_entries <= 256)` on `stbi__gif_parse_colortable` |
| Cause | loops over the components (`k < decode_n`, `i < s->img_n`, `k < z->scan_n`) index 4-element arrays with no bound on the count; the census files most of them as `carried` (closing-fact-gaps.md, Phase 2 step 1) |
| Closes | 106: 100 census lines from the drop points 3089, 3280, 3295, 3302, 3316, 3914, 3947 and 3220 (`img_n`); 2977, 3047, 3226 (`scan_n`); 6394, 6395, 6396 (`num_entries`) |
| Opens | 7. 5234 and 5292 write `pal_img_n`, which the chunk loop sets to 0, 3 or 4, and the prover loses at the loop head; 5215 needs `img_n <= 3` from `img_n & 1`; 5301 needs `has_trans` to carry `img_n <= 3` across the loop head; 3214 writes `stbi__get8(s)` to `scan_n` before testing it (on failure the field keeps the bad value, and no reader runs after: the decoders run only after `stbi__process_scan_header` succeeds, 3424); 6428 and 6680 pass `2 << (flags & 7)`. Each holds in the source. Gap rows: widening at a loop head, bit-field transfers, shifts (closing-fact-gaps.md) |

Sixth edit, 452 to 418: bounds each element of the scan's component order, with the element bound Phase 2 added (static-bounds.md, Conditions). The speed is not measured after it.

| | |
|---|---|
| Edit | `0 <= order[] && order[] < 4` added to `stbi__jpeg`'s `_Invariant` |
| Cause | `n = z->order[k]` indexes `img_comp[n]` and is passed to `stbi__jpeg_decode_block` and `stbi__jpeg_decode_block_prog_dc`, whose `_Pre` needs it below 4; no annotation could bound an array's elements |
| Closes | 35: 31 `img_comp[n]` subscripts in the four block decoders (2949 to 3058) and the 4 calls at 2955, 2986, 3024, 3058 |
| Opens | 1. 3226 stores `which` to `z->order[i]`; `which < 4` holds after the search loop at 3220 (`which <= s->img_n` from the loop, `which != s->img_n` from the test at 3223, and `img_n <= 4`), but the field's invariant is not in the state before the loop, whose first read of `s->img_n` is its own test (array-contents-element.md) |
| Not reached | 12 errors on lines 2955 to 3058 need bounds on `ha`, `hd` and `tq`, fields of an `img_comp[]` element, stored before they are tested (3224, 3225, 3288) |

Seventh edit, 412 to 409: a loop invariant (static-bounds.md, Loop invariants).

| | |
|---|---|
| Edit | `_Invariant(pal_len <= 256 && pal_img_n <= 4);` at the top of the PNG chunk loop (5148) |
| Cause | the PLTE chunk sets `pal_len = c.length / 3` after `c.length > 256*3` returns, and the tRNS chunk of a later pass indexes `palette[i*4+3]` for `i < c.length <= pal_len`; the IHDR and tRNS chunks set `pal_img_n` to 3 or 4, and a later pass stores it to `s->img_n`, whose invariant needs at most 4. The loop head's join dropped both bounds |
| Closes | 3: 5210 (`palette[i*4+3]`); 5235 and 5293 (`s->img_n = pal_img_n`, two of the sites the fifth edit opened) |
| Opens | none |
