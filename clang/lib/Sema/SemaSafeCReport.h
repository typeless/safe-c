//===--- SemaSafeCReport.h - Safe C static bounds ---------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// In a C function whose bounds are proven (safec::boundsProven), every bounds
// check CodeGen would emit is a proof obligation, which the core prover
// (SemaSafeCCore.h) proves or this reports; CodeGen emits no check for a proven
// one. In any other function only its contracts are proven and reported.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_LIB_SEMA_SEMASAFECREPORT_H
#define LLVM_CLANG_LIB_SEMA_SEMASAFECREPORT_H

#include "SemaSafeCContracts.h"
#include "SemaSafeCCore.h"

namespace clang {
class Decl;
class ParentMap;
class Sema;
class VarDecl;

/// Records Verdicts, the core prover's on D's body, in
/// ASTContext::SafeCBoundsVerdicts, and reports each check not proven.
void reportSafeCVerdicts(Sema &S, const Decl *D, const ParentMap &Parents,
                         llvm::ArrayRef<safec::core::Verdict> Verdicts);

/// A global or static variable holding a struct with an _Invariant: its
/// initializer (or zero) must satisfy it. A file-scope variable without an
/// initializer is checked at the end of the file, where a later definition
/// may have given it one.
void checkSafeCInvariantGlobal(Sema &S, const VarDecl *VD, bool EndOfTU);
} // namespace clang

#endif
