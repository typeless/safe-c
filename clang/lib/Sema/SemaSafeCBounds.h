//===--- SemaSafeCBounds.h - Safe C static bounds ---------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// In a function whose bounds are proven (safec::boundsProven), every check
// CodeGen would emit is a proof obligation. This analysis proves each one from
// the source or reports it; CodeGen emits no check for a proven one. Other
// functions keep their run-time checks and are not analyzed.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_LIB_SEMA_SEMASAFECBOUNDS_H
#define LLVM_CLANG_LIB_SEMA_SEMASAFECBOUNDS_H

#include "clang/Basic/SourceLocation.h"
#include "llvm/Support/CommandLine.h"

namespace clang {
class AnalysisDeclContext;
class Decl;
class Expr;
class FunctionDecl;
class Sema;

/// Forces the CodeGen backstop in tests: proofs are made but not recorded.
extern llvm::cl::opt<bool> SafeCBoundsDropProofs;

/// Proves or reports every bounds obligation in one function body, and
/// records the verdicts in ASTContext::SafeCBoundsVerdicts.
void checkSafeCStaticBounds(Sema &S, const Decl *D, AnalysisDeclContext &AC);

/// Under -fsafe-c-bounds=proven, reports every access in E that would be checked
/// when the program runs. E is a default argument or default member
/// initializer: library code can run it (std::make_unique<S>()), so it is
/// checked where it is written.
void checkSafeCXXDefaultBounds(Sema &S, const Expr *E);

/// Report a _Pre on a C++ function.
void refuseSafeCXXPre(Sema &S, const FunctionDecl *FD, SourceLocation Loc);
} // namespace clang

#endif
