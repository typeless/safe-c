//===--- SemaSafeCBounds.h - Safe C static bounds ---------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// Under -fsafe-c-bounds=static (the default), every bounds check CodeGen would
// emit is a proof obligation. This analysis proves each one from the source or
// reports it; CodeGen emits no check for a proven one.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_LIB_SEMA_SEMASAFECBOUNDS_H
#define LLVM_CLANG_LIB_SEMA_SEMASAFECBOUNDS_H

#include "SemaSafeCContracts.h"
#include "SemaSafeCCore.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/STLFunctionalExtras.h"
#include <optional>
#include <string>
#include <variant>

namespace clang {
class AnalysisDeclContext;
class ASTContext;
class CallExpr;
class Decl;
class Expr;
class ParentMap;
class FieldDecl;
class FunctionDecl;
class QualType;
class RecordDecl;
class Sema;
class SourceLocation;
class Stmt;
class VarDecl;

/// Proves or reports every bounds obligation in one function or block body,
/// records the verdicts in ASTContext::SafeCBoundsVerdicts, and returns one
/// per obligation: a bounds kind's is the AND over every obligation on its
/// expression, a contract's its own over every visit.
std::vector<safec::core::Verdict>
checkSafeCStaticBounds(Sema &S, const Decl *D, AnalysisDeclContext &AC);

/// Records Verdicts, the core prover's on D's body, in
/// ASTContext::SafeCBoundsVerdicts, and reports each check not proven.
void reportSafeCVerdicts(Sema &S, const Decl *D, const ParentMap &Parents,
                         llvm::ArrayRef<safec::core::Verdict> Verdicts);

/// The core prover's verdicts are the ones reported and recorded (-mllvm
/// -safe-c-core-report), not the static bounds analysis's.
bool safeCCoreReports();

/// A global or static variable holding a struct with an _Invariant: its
/// initializer (or zero) must satisfy it. A file-scope variable without an
/// initializer is checked at the end of the file, where a later definition
/// may have given it one.
void checkSafeCInvariantGlobal(Sema &S, const VarDecl *VD, bool EndOfTU);
} // namespace clang

#endif
