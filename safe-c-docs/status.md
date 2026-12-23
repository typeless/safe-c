# Status

[Back to the README](../README.md)

## Where each part stands

| Part | Status | Get it |
|---|---|---|
| Safe C (`safecc`, `-fsafe-c`) | ready to try, not yet used in production: the language is kept to the minimum set, every gate runs on each change, release packages for macOS arm64 and Linux x86_64 | release package or Homebrew ([building](building.md)) |
| Safe C++ (`safec++`, `-fsafe-cxx`) | ready to try, not yet used in production: every hole found so far is closed and kept as a test, and the test rounds continue | release package or Homebrew, with Safe C ([building](building.md)) |
| Annotations header (`safec.h`) | stable: one file, no dependencies, works with any C compiler | ships with Safe C, or copy [`safec.h`](../clang/lib/Headers/safec.h) |

## Known holes

Two in Safe C are open. Both need a check when the program starts, which is not written yet:

- **A function and its marker from different libraries.** The link check compares markers, not the libraries they come
  from. If one shared library defines a function and another defines a marker with the same name, the program links.
- **A libc function defined again without its header.** A file that defines its own `getenv`, say, and does not include
  `<stdlib.h>` is accepted, and other files then call that one.

## We need people to use it

Nobody outside this project ships Safe C or Safe C++ code yet. The checks have been attacked hard, but only on
programs written to attack them and on a handful of ports. What we do not know yet is what real projects hit:
rules that reject correct code too often, error messages that do not say what to write instead, annotations that
take too long to add, builds that get slower. Only use finds those.

If you have C or C++ that parses untrusted input, try one file:

1. Run `safecc -fsyntax-only -fsafe-c-bounds=runtime` (or `safec++` with the same flags) on it. Nothing else in your
   build changes. If you will keep building with another compiler, use `-fsafe-c-bounds=proven`: it covers indexes too.
2. Fix or annotate what it reports, or annotate the parts you cannot change `__unsafe`.
3. Tell us how it went: what was hard, what was wrong, how many lines changed.
   [Open an issue](https://github.com/safe-c-project/safe-c/issues/new). A program it accepts that still breaks
   memory is a hole: [report it with the hole template](https://github.com/safe-c-project/safe-c/issues/new?template=hole.md).

A rejected correct program is a bug to report too: it is how the rules get easier to live with.

## You do not have to build with it

Safe C works as a checker. Run it in CI and keep building and shipping with the compiler you use today:

```sh
safecc -fsyntax-only -fsafe-c-bounds=proven src/*.c        # Safe C: check only, no object files
safec++ -fsyntax-only -fsafe-c-bounds=proven src/*.cpp     # Safe C++: the same, on any platform
```

Everything decided at compile time is enforced this way: ownership, borrows, use after free, use after move,
nullability, data races, the refused functions and patterns. What a checker-only setup gives up is the run-time
part: the bounds checks that stop an out-of-range index which could not be proven in range, and the null and
integer traps. Those exist only in code that Safe C itself compiled. A common path is checker first, then
build the files that parse untrusted input with Safe C as well.

With GCC, MSVC or a stock Clang, `safec.h` turns every annotation into nothing or into the plain attribute it stands
for, so the annotated source still builds ([adoption](adoption.md#same-code-any-compiler)). `_Take` needs GNU C, so
it does not build on MSVC.

## Which annotations mean something without Safe C

Some annotations are other compilers' own, and keep working without this project. The rest only mean something to
the Safe C checker; elsewhere they compile to nothing and serve as documentation.

| Annotation | From | Without Safe C |
|---|---|---|
| `_Nullable`, `_Nonnull` | Clang | Clang's nullability: `-Wnullability` warnings and the static analyzer's nullability checks, in any Clang including Xcode's |
| `_Guarded_by`, `_Requires`, `_Acquires`, `_Releases`, `_Capability` | Clang's thread-safety attributes | Clang's `-Wthread-safety` checks locking in any Clang. Safe C adds the rule that shared data must be guarded at all |
| `_Noescape` | Clang's `noescape` | the attribute is kept; Clang uses it for blocks and optimization, but does not check it |
| `__counted_by`, `__sized_by`, `__ended_by`, `__null_terminated` | Apple's `-fbounds-safety` | the same spelling Apple uses, so code annotated for one is annotated for the other. If Apple's `<ptrcheck.h>` is present, `safec.h` uses its definitions. Elsewhere they compile to nothing |
| `_Owned`, `_Owned_by`, `_Take`, `_Static`, `_Unchecked`, `_Empties`, `struct _View`, `struct _Private`, `_Tagged_by`, `_When`, `_Send`, `_Until_next_call`, `_Thread_variable`, `_Slice`, `__unsafe`, `_No_bounds_checks` | Safe C | nothing: only the Safe C checker reads them. `_Take` still moves the value and leaves null, and `_Slice` still declares its pointer and count |

Safe C++ uses standard C++ (`std::unique_ptr`, references, `std::span`) plus two
Clang attributes, `[[gsl::Owner]]` and `[[clang::lifetimebound]]`, which stock Clang also reads for its lifetime
warnings, and `__unsafe`.

Every annotation, with examples: [Safe C](annotations.md), [Safe C++](annotations-cxx.md).
