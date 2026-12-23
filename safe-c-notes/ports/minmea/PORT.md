# minmea in Safe C

[minmea](https://github.com/kosma/minmea) (c43c9e7, MIT/WTFPL) parses NMEA 0183 sentences from GPS receivers: bytes from a serial line,
often on a microcontroller. `original/` is the code as it was.

| | |
|---|---|
| Unchanged code under `-fsafe-c` | 32 errors in 681 lines |
| Port | no `__unsafe`; every parser keeps its signature |
| Bounds | static mode: every access is proved at compile time, no checks at run time |
| Against the original (`run.sh`) | 50,000 generated and damaged sentences: the same output, except where the original overflows (below) |
| Original under ASan and UBSan, same input | no memory errors; two cases of undefined behaviour |

**What changed.** `minmea_scan` is gone. It was a `scanf` of its own: a format string chose which `...` pointer to write and as what
type, which nothing can check, and its `s` format copied a field into the caller's buffer with no size (none of minmea's parsers use
it, but code calling `minmea_scan` directly can overflow). In its place each field type has a function that reads the sentence by index
(`scan_f`, `scan_T`, ...), and each parser calls them in the order its format string listed. `strtol` with an end pointer became a
function that does the same on the sentence's bytes.

**Bugs in the original**, which comparing the two turned up. All three were already reported upstream, and are open at c43c9e7:

| Input | What happens | Upstream |
|---|---|---|
| a number with ten or more decimals, `4807.0000000001` | the scale overflows `int` (undefined behaviour); in practice the value's scale becomes garbage, so a position is wrong with no error. The port drops the extra digits, as minmea already does when the value itself is too long | #56, #104, #106 |
| ZDA hour offset `2147483648` | it becomes `INT_MIN` and `abs(INT_MIN)` is undefined: whether the sentence is accepted depends on the compiler. The port refuses it | #106 |
| a field read with `minmea_scan`'s `s` format | copied into the caller's buffer with no size: a stack overflow | #102, PR #98 |

**What Safe C stopped at while porting:** `*sentence++ != '$'` on an empty string steps a string pointer past its terminator, which C
allows and Safe C does not; it is tested first now. `memset` over a `struct tm` (it holds a pointer) became `*tm = (struct tm){0}`.
`timegm` had no rule in the compiler, like `mktime`; it has now.

**For static bounds** three lines changed. The checksum's two hex digits are each tested for the terminator as well as with
`hex2int`: `hex2int('\0')` is -1, but no contract can say that a result other than -1 means a non-zero argument (a condition has
no `||`), so the step past the digit is not proved without the test. `minmea_sentence_id` reads the table's string into a local before
`strlen` and `memcmp`, so the length it checks is the one the `memcmp` buffer has.

minmea's own tests are not run: most of them test `minmea_scan` itself, and they need the `check` library.

## Compile-time bounds (2026-12-17)

The port builds with `-fsafe-c-bounds=proven`: every index and pointer step is proven at compile time, with no
run-time bounds check left. It took three edits: a terminator test next to each checksum digit's `hex2int` check,
and a local `name` so `strlen(name)` bounds the `memcmp`. The `\r`/`\n` skip loop needed a prover fix, not an edit.

Parsing 2,000,000 generated sentences, `-O2`, Apple M-series, best of runs:

| Build | Time |
|---|---|
| upstream minmea | 1.98 s |
| this port, no Safe C checks (`-include safec.h`, no `-fsafe-c`) | 2.36 s |
| this port, `-fsafe-c` (run-time bounds) | 2.61 s |
| this port, `-fsafe-c -fsafe-c-bounds=proven` | 2.48 s |

The proven build costs about what the unchecked port does. The gap to upstream is the port's own code (the scan
rewrite), not checks.
