# stb_image under Safe C

Source: [nothings/stb](https://github.com/nothings/stb) `6b5799b` (2026-11-19), `stb_image.h` v2.34, 7,812 lines. The pristine
copy is the first commit of this directory, and `orig/` keeps it for the tests. Ported by an agent.

Result: `stb_image.c` (the implementation, 11 lines of configuration around `stb_image.h`) compiles under `-fsafe-c` with
**ownership checking on** and no errors or warnings. There is one `__unsafe` function in the port. Every
pixel and every failure reason is the same as the original's on 109 valid images and 90,000 damaged ones. Speed is 0.66x the
original (0.62x the original with its NEON kernels).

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
| zlib: `stbi__zexpand` promises the room it makes, `_Post(return == 0 \|\| z->zout + n <= z->zout_len)`; the output buffer's bounds are its length field, and an `_Invariant` keeps that length and the write index at 0 or more. It refuses a negative `n`, which no caller asks for, and a negative first size is refused before `malloc` would | the writes of a literal and of a match, and the first byte of a run, need no check at run time. No test is added inside the loop |
| GIF: the frames go into one buffer that doubles (then is cut to size), and "restore previous" is an offset into it; the stb_image list of frames copied into one buffer at the end is gone | a frame list holds borrows into itself; cutting to size makes the buffer's bounds the image's |
| GIF: `color_table` is a copy of the palette in use, not a pointer into the same struct; `stbi__process_gif_raster` and `stbi__gif_load_next` return status codes, not `g->out` or the context's address as an end marker | a struct cannot point into itself; a pointer used as a flag |
| Loaders return `stbi_uc *_Owned __indexable`; `stbi__malloc` is `alloc_size`, and the `stbi__malloc_mad*` helpers return bytes | the bounds travel with every buffer; `void *` does not say what it holds |
| The failure reason is a `_Static` pointer in a `_Thread_local` struct; the three global flags are `_Atomic` | a global may not hold a pointer except as a field; any thread may set the flags |
| PNG: `_Invariant`s say that the size of `idata` is not negative and, in the chunk loop, that `idata_limit` is that size; a `_Pre` says that it starts at 0. The functions that read the input, and `stbi__err()`, say what they write (`_Writes`). JPEG: the frame header's loop counts to its local copy of `img_n` | 73 accesses stay unproven instead of 75. `stbi__png` is set to zero first, as its `_Invariant` needs a value |
| JPEG: `_Invariant`s on the context and on a component say that `img_n` is 0 to 4 and that `tq`, `hd` and `ha` are 0 to 3; `_Pre` bounds the bit counts. Each value is tested before it is stored | 99 of 460 checks at run time go away |
| Element ranges, `field[]` in an `_Invariant`: the JPEG scan order is 0 to 3 and a Huffman table's code sizes are at most 16; zlib's code lengths, now a struct (`stbi__zlengths`), are at most 15; the GIF code table's `prefix` is at most 4096. `stbi__zbuild_huffman` takes that struct and `from`, `end`, not a pointer into it; two `memset`s of code lengths became an initializer and a loop; `stbi__zreceive`'s results are masked to their width | 17 more checks go away, among them every one on the index that walks the GIF prefix chain. A pointer into the array, or `memset`, could store any value, so the invariant allows neither. The masks change nothing |
| Sizes: `stbi__malloc_mad*` return `__sized_by_or_null(a*b*c + add)`, with the overflow tests written in them, and `stbi__convert_format` takes `data` with its size. `_Invariant`s bound the image's width and height in the context and the GIF state; each is tested before it is stored, and a BMP's height, which may be negative, stays in `stbi__bmp_data` | 42 of the 344 accesses that `-fsafe-c-bounds=proven` refused are proven, 44 of them in `stbi__convert_format` against 2 more elsewhere. No test was added inside a loop |
| `stbi__convert_format` tests that both channel counts are 1 to 4, where the original has an assert | the switch tells the counts apart only in that range, and the prover needs it. The public functions already reject other counts ("bad req_comp"), so no result changes |
| PNG: the size of a row in the data is computed for each kind of bit depth (`x * filter_bytes` from 8 bits up), and where a row starts from its number, not by a pointer stepped from row to row. Its loops run over that size. Tests made once for an image, or for an interlaced pass, bound the channels, the depth, the width and the height, and compare the row sizes | the prover relates `(width + 1) * j` to the length of the data, and so 53 of the 56 accesses it refused in `stbi__create_png_image_raw` are proven with images of at most 4096 pixels a side. The tests refuse only sizes the original does too |
| JPEG: the resamplers and the color converter take rows with their sizes (`w` samples in, `w*hs` out), and an `_Invariant` keeps each component's row offsets at or before its plane's last row. The sizes are tested once per component and image; for each row of the image, a few comparisons per component tie them to the plane and the line buffer. A row past `decode_n` is the first component's, where the port had one spare byte | all 62 accesses that `-fsafe-c-bounds=proven` refused in `load_jpeg_image`, `stbi__jpeg_out_row`, the four resamplers and `stbi__YCbCr_to_RGB_row` are proven. No test is added per pixel, and JPEG decoding is as fast as before |
| BMP: where a pixel goes is computed from its row and column (`target*w*j + i*target`), not counted up byte by byte, and `_Pre` says that `req_comp` is 0 to 4, which `stbi__load_main` tests | all 22 accesses that `-fsafe-c-bounds=proven` refused in `stbi__bmp_load` are proven. No test is added, and BMP decoding is at least as fast as before at every depth |
| PNG: `stbi__create_png_alpha_expand8` takes the elements it reads and writes as sizes, and `_Pre` says that `x` is at most `STBI_MAX_DIMENSIONS` and `img_n` 0 to 3 | the accesses in its loops are proven. The call that expands from the row buffer is not: the buffer's size depends on `depth` in an earlier branch |
| `stbi__vertical_flip`, `stbi__convert_16_to_8`, `stbi__convert_8_to_16` and `stbi__bytes_to_16` take the image with its size, `w * h * channels` samples, and `_Pre` bounds each factor. `STBI__CHECK_IMAGE` tests a loader's result against that size once for an image | a condition cannot state a product of variables, so a loader cannot declare it. The test never fails. All 12 accesses that `-fsafe-c-bounds=proven` refused in these functions are proven |
| The 8-bit path flips the image before it converts 16-bit samples, as the 16-bit path did before it converts 8-bit ones | the image then has one size at the flip. The pixels are the same |
| PNG: with a palette, `img_out_n` is 3 or 4 also when 1 or 2 channels are asked for | `stbi__expand_png_palette` writes 3 or 4 bytes for a pixel, which its `_Pre` now says; the conversion to the count asked for comes after, as before |
| `stbi__zlib_decode_owned` returns `__sized_by_or_null(*outlen)` | its callers know what the data holds |
| `_Invariant`s keep the read position of the context and of the zlib input within their buffers, a scan's `spec_start` and `spec_end` at 63 or less (stored once checked) and a component's `w2` at `STBI_MAX_DIMENSIONS` plus 32 or less. The IDCT kernel takes the `7 * out_stride + 8` bytes it writes; the bit reversal and the Huffman decoder state the range of their results | 19 accesses that `-fsafe-c-bounds=proven` could not prove are proven. `stbi__parse_uncompressed_block` moves the read position before it copies. The one new test, of `w2`, runs once per component and never fails: `w2` is the width rounded up by at most 31 |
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

`diff -u orig/stb_image.h stb_image.h`: 1,268 lines added, 1,156 removed (of 7,812).
Annotations in the added lines: 175 `_Nullable`, 109 `__indexable`, 101 `_Owned`, 69 `__counted_by(_or_null)`, 33 `_Take`,
4 `__sized_by_or_null`, 17 `__unsafe_indexable`, 4 `_Slice`, 5 `_Static`, 4 `_View`, 3 `_Unchecked`, 2 `_Empties`, 1 `__unsafe` function.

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
IDCT and the color conversion; checking the color conversion's rows and the 2x2 resampler's rows once instead of per byte
(by `_Slice`; the input rows' sizes are now in the parameters) took JPEG from 0.61x to 0.65x. BMP and GIF spend their time in byte-at-a-time reads (`stbi__get8`), each checked.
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
| CVE-2021-28021 | `stbi__extend_receive`: a DC code over 15 indexes `stbi__jbias[16]` | 2.26: global-buffer-overflow | both reject ("bad huffman code") | global-buffer-overflow / **does not compile** ("cannot prove 't <= 15', which 'stbi__extend_receive' requires of every caller") |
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
