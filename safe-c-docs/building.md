# Building Safe C and Safe C++

[Back to the README](../README.md)

## Install

`brew install safe-c-project/tap/safe-c` (macOS arm64, Linux x86_64), or unpack a
[release package](https://github.com/safe-c-project/safe-c/releases). Either gives two commands:

| Command | Language | What it runs |
|---|---|---|
| `safecc file.c` | Safe C | `clang -fsafe-c` with the safe-c-std headers and, on macOS, the SDK |
| `safec++ file.cpp` | Safe C++ | `clang++ -fsafe-cxx -std=c++20` with, on macOS, the SDK and its libc++ |

Checking (`-fsyntax-only`) works on both platforms. Building Safe C++ needs libc++ (the macOS default; on Linux
pass `-stdlib=libc++`), since its bounds checks are libc++'s.

## How it is built

- **Base:** Apple's [swiftlang/llvm-project](https://github.com/swiftlang/llvm-project)
  `next` branch, which is LLVM `main` plus Apple's patches, including `-fbounds-safety`.
- **Null safety:** the [nullability-safety](https://github.com/cs01/llvm-project/tree/nullability-safety)
  fork, applied on top. Its own docs are in [NULLSAFE.md](../NULLSAFE.md).
- **Safe C:** the `-fsafe-c` flag and the rules above.
- **Safe C++:** the `-fsafe-cxx` flag: an allowlist, Clang's lifetime analysis in a strict mode, and hardened libc++
  ([Safe C++](safe-cxx.md)).

```sh
cmake -G Ninja -S llvm -B build -DCMAKE_BUILD_TYPE=Release -DLLVM_ENABLE_ASSERTIONS=ON \
  -DLLVM_ENABLE_PROJECTS=clang -DCLANG_ENABLE_CIR=ON -DLLVM_TARGETS_TO_BUILD=AArch64
ninja -C build clang
build/bin/clang -fsafe-c -isysroot $(xcrun --show-sdk-path) example.c
build/bin/clang++ -fsafe-cxx -std=c++20 -isysroot $(xcrun --show-sdk-path) example.cpp
```

## What `-fsafe-c` turns on

One flag; no other flags are needed:

- `-fbounds-safety` (Apple's bounds checks).
- Pointers are non-null unless marked `_Nullable`, checked by flow analysis.
- Safe C's ownership rules, checked on ClangIR.
- Clang's thread-safety analysis (`-Wthread-safety`), for `_Guarded_by`,
  `_Requires`, `_Acquires` and `_Releases`.
- `_FORTIFY_SOURCE` off: its checks are replaced by the bounds checks.
- Every memory-safety finding is an error, not a warning, and `-w` or
  `-Wno-...` cannot turn it off. Code inside `__unsafe { }` is exempt.

## What `-fsafe-cxx` turns on

- The Safe C++ allowlist and borrow rules, and Clang's lifetime analysis as errors.
- Traps on integer divide by zero and `INT_MIN / -1`, bad shifts, null, VLA bounds, bad `enum` and `bool` values;
  signed overflow wraps (`-fwrapv`).
- Locals start zeroed, and stack-clash protection.
- Bounds checks come from libc++'s hardening.

## Prior work

Cyclone and Checked C made C dialects; Fil-C makes C safe at run time with a garbage
collector. Safe C stays plain C, checked inside Clang: at compile time where it can be
proven, with a trap where it cannot.
