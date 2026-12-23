// -fsafe-c expands to bounds safety, nullability safety with a nonnull
// default, and nullability errors. Flags that weaken it are rejected: the only
// escape from Safe C is an __unsafe region in the source.

// RUN: %clang -### -fsafe-c -c %s 2>&1 | FileCheck %s --check-prefix=ON
// ON: "-include" "{{[^"]*}}include{{/|\\\\}}safec.h"
// ON-SAME: "-fbounds-safety"
// ON-SAME: "-fsafe-c" "-U_FORTIFY_SOURCE" "-D_FORTIFY_SOURCE=0" "-ftrivial-auto-var-init=zero" "-fwrapv"
// ON-SAME: "-fstack-clash-protection"
// ON: "-fnullability-safety"
// ON: "-fnullability-default=nonnull"
// ON: "-Werror=nullability-safety"

// RUN: %clang -### -c %s 2>&1 | FileCheck %s --check-prefix=OFF
// OFF-NOT: "-fsafe-c"
// OFF-NOT: "-fbounds-safety"
// OFF-NOT: "-fnullability-safety"

// RUN: not %clang -### -fsafe-c -fno-bounds-safety -fno-nullability-safety \
// RUN:   -fnullability-default=nullable -c %s 2>&1 | FileCheck %s --check-prefix=WEAKEN
// WEAKEN-DAG: error: invalid argument '-fno-bounds-safety' not allowed with '-fsafe-c'
// WEAKEN-DAG: error: invalid argument '-fno-nullability-safety' not allowed with '-fsafe-c'
// WEAKEN-DAG: error: invalid argument '-fnullability-default=nullable' not allowed with '-fsafe-c'

// Restating what -fsafe-c already implies is fine.
// RUN: %clang -### -fsafe-c -fbounds-safety -fnullability-default=nonnull -c %s 2>&1 \
// RUN:   | FileCheck %s --check-prefix=ON



// Flags found by the 2026-11-23 review that turn checks off are rejected too,
// including through -Xclang, and -fno-safe-c cannot follow -fsafe-c.
// RUN: not %clang -### -fsafe-c -ftrap-function=f -fbounds-safety-soft-traps=call-minimal \
// RUN:   -fno-nullability-libc-nullable-returns -ftrivial-auto-var-init=pattern \
// RUN:   -Xclang -ftrivial-auto-var-init=uninitialized -c %s 2>&1 | FileCheck %s --check-prefix=MORE
// MORE-DAG: error: invalid argument '-ftrap-function=f' not allowed with '-fsafe-c'
// MORE-DAG: error: invalid argument '-fbounds-safety-soft-traps=call-minimal' not allowed with '-fsafe-c'
// MORE-DAG: error: invalid argument '-fno-nullability-libc-nullable-returns' not allowed with '-fsafe-c'
// MORE-DAG: error: invalid argument '-ftrivial-auto-var-init=pattern' not allowed with '-fsafe-c'
// MORE-DAG: error: invalid argument '-Xclang -ftrivial-auto-var-init=uninitialized' not allowed with '-fsafe-c'
// RUN: not %clang -### -fsafe-c -fno-safe-c -c %s 2>&1 | FileCheck %s --check-prefix=NOSAFE
// NOSAFE: error: invalid argument '-fno-safe-c' not allowed with '-fsafe-c'
// The -safe-c-* developer switches may turn a rule on from the driver, never off.
// RUN: not %clang -### -fsafe-c \
// RUN:   -Xclang -mllvm -Xclang -safe-c-redeclared=false -c %s 2>&1 | FileCheck %s --check-prefix=MLLVM

// MLLVM-DAG: error: invalid argument '-Xclang -mllvm -Xclang -safe-c-redeclared=false' not allowed with '-fsafe-c'
// RUN: %clang -### -fsafe-c -c %s 2>&1 | FileCheck %s --check-prefix=MLLVM-ON
// MLLVM-ON-NOT: error:

// null and vla-bound traps, and const string literals.
// RUN: %clang -### -fsafe-c -c %s 2>&1 | FileCheck %s --check-prefix=TRAPS
// TRAPS: "-fsanitize=integer-divide-by-zero,signed-integer-overflow,shift-exponent,null,vla-bound"
// TRAPS: "-fconst-strings"

// Flags that change the code the checks were made for. One list, both languages.
// RUN: not %clang -### -fsafe-c -ffinite-loops -fcommon -ftrivial-auto-var-init-max-size=8 \
// RUN:   -ftrivial-auto-var-init-stop-after=1 -mstack-probe-size=65536 -Xclang -fno-wrapv \
// RUN:   -Xclang -fno-sanitize=null -c %s 2>&1 | FileCheck %s --check-prefix=CODEGEN -DMODE=-fsafe-c
// RUN: not %clangxx -### -x c++ -fsafe-cxx -ffinite-loops -fcommon -ftrivial-auto-var-init-max-size=8 \
// RUN:   -ftrivial-auto-var-init-stop-after=1 -mstack-probe-size=65536 -Xclang -fno-wrapv \
// RUN:   -Xclang -fno-sanitize=null -c %s 2>&1 | FileCheck %s --check-prefix=CODEGEN -DMODE=-fsafe-cxx
// CODEGEN-DAG: error: invalid argument '-ffinite-loops' not allowed with '[[MODE]]'
// CODEGEN-DAG: error: invalid argument '-fcommon' not allowed with '[[MODE]]'
// CODEGEN-DAG: error: invalid argument '-ftrivial-auto-var-init-max-size=8' not allowed with '[[MODE]]'
// CODEGEN-DAG: error: invalid argument '-ftrivial-auto-var-init-stop-after=1' not allowed with '[[MODE]]'
// CODEGEN-DAG: error: invalid argument '-mstack-probe-size=65536' not allowed with '[[MODE]]'
// CODEGEN-DAG: error: invalid argument '-Xclang -fno-wrapv' not allowed with '[[MODE]]'
// CODEGEN-DAG: error: invalid argument '-Xclang -fno-sanitize=null' not allowed with '[[MODE]]'
// RUN: not %clangxx -### -x c++ -fsafe-cxx -fno-safe-cxx -c %s 2>&1 | FileCheck %s --check-prefix=NOSAFECXX
// NOSAFECXX: error: invalid argument '-fno-safe-cxx' not allowed with '-fsafe-cxx'
// What builds do pass stays allowed.
// RUN: %clang -### -fsafe-c -fno-common -ftrivial-auto-var-init=zero -mstack-probe-size=4096 -c %s 2>&1 | FileCheck %s --check-prefix=CODEGEN-OK
// CODEGEN-OK-NOT: error:

// Flags that leave the division, shift and null checks out of some code.
// RUN: not %clang -### -fsafe-c -fsanitize=undefined -fsanitize-ignorelist=%s \
// RUN:   -fsanitize-system-ignorelist=%s -fsanitize-skip-hot-cutoff=null=0.5 \
// RUN:   -Xclang -fsanitize-ignorelist=%s -Xclang -fsanitize-blacklist=%s \
// RUN:   -Xclang -fsanitize-system-ignorelist=%s -Xclang -fsanitize-skip-hot-cutoff=null=0.5 \
// RUN:   -mllvm -ubsan-guard-checks -mllvm -lower-allow-check-random-rate=0 \
// RUN:   -Xclang -mllvm -Xclang -lower-allow-check-percentile-cutoff-hot=0 \
// RUN:   -c %s 2>&1 | FileCheck %s --check-prefix=SKIP -DMODE=-fsafe-c
// RUN: not %clangxx -### -x c++ -fsafe-cxx -fsanitize=undefined -fsanitize-ignorelist=%s \
// RUN:   -fsanitize-system-ignorelist=%s -fsanitize-skip-hot-cutoff=null=0.5 \
// RUN:   -Xclang -fsanitize-ignorelist=%s -Xclang -fsanitize-blacklist=%s \
// RUN:   -Xclang -fsanitize-system-ignorelist=%s -Xclang -fsanitize-skip-hot-cutoff=null=0.5 \
// RUN:   -mllvm -ubsan-guard-checks -mllvm -lower-allow-check-random-rate=0 \
// RUN:   -Xclang -mllvm -Xclang -lower-allow-check-percentile-cutoff-hot=0 \
// RUN:   -c %s 2>&1 | FileCheck %s --check-prefix=SKIP -DMODE=-fsafe-cxx
// SKIP-DAG: error: invalid argument '-fsanitize-ignorelist={{.*}}' not allowed with '[[MODE]]'
// SKIP-DAG: error: invalid argument '-fsanitize-system-ignorelist={{.*}}' not allowed with '[[MODE]]'
// SKIP-DAG: error: invalid argument '-fsanitize-skip-hot-cutoff=null=0.5' not allowed with '[[MODE]]'
// SKIP-DAG: error: invalid argument '-Xclang -fsanitize-ignorelist={{.*}}' not allowed with '[[MODE]]'
// SKIP-DAG: error: invalid argument '-Xclang -fsanitize-blacklist={{.*}}' not allowed with '[[MODE]]'
// SKIP-DAG: error: invalid argument '-Xclang -fsanitize-system-ignorelist={{.*}}' not allowed with '[[MODE]]'
// SKIP-DAG: error: invalid argument '-Xclang -fsanitize-skip-hot-cutoff=null=0.5' not allowed with '[[MODE]]'
// SKIP-DAG: error: invalid argument '-mllvm -ubsan-guard-checks' not allowed with '[[MODE]]'
// SKIP-DAG: error: invalid argument '-mllvm -lower-allow-check-random-rate=0' not allowed with '[[MODE]]'
// SKIP-DAG: error: invalid argument '-Xclang -lower-allow-check-percentile-cutoff-hot=0' not allowed with '[[MODE]]'
