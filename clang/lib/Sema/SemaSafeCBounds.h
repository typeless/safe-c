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

namespace clang {
class AnalysisDeclContext;
class CallExpr;
class ASTContext;
class Decl;
class Expr;
class FieldDecl;
class FunctionDecl;
class QualType;
class RecordDecl;
class Sema;
class SourceLocation;
class ValueDecl;
class ParmVarDecl;
class VarDecl;

/// Proves or reports every bounds obligation in one function or block body,
/// and records the verdicts in ASTContext::SafeCBoundsVerdicts.
void checkSafeCStaticBounds(Sema &S, const Decl *D, AnalysisDeclContext &AC);

/// Contracts: _Pre and _Post on a function, _Invariant on a struct.
enum class SafeCContractKind { Pre, Post, Invariant };

/// Whether Cond is a condition the prover reads (comparisons joined by '&&' of
/// sums and differences of parameters, 'return' or fields, and constants);
/// reports it if not. D is the function or struct it is written on.
bool checkSafeCContractAttr(Sema &S, Decl *D, SafeCContractKind K, Expr *Cond);

/// The typedef in T whose _Pre and _Post a call through a value of type T
/// uses, or null.
const Decl *safeCTypeContract(QualType T);

/// The declaration whose _Pre and _Post a call through VD uses: VD, the same
/// parameter of another declaration of its function, or a typedef in its
/// type; null if none has one.
const Decl *safeCPointerContract(const ValueDecl *VD);

/// The type of E as its declarations write it: bounds safety rebuilds the
/// types of expressions without the typedefs that carry contracts.
QualType safeCWrittenType(const ASTContext &Ctx, const Expr *E);

/// The declaration whose _Pre and _Post bind the function pointer the
/// lvalue E designates, or that E's value is; or null.
const Decl *safeCValueContract(const ASTContext &Ctx, const Expr *E);

/// The declaration whose _Pre and _Post bind the function pointers that the
/// pointer (or array) E points to; or null.
const Decl *safeCPointeeContract(const ASTContext &Ctx, const Expr *E);

/// A and B are both null, or promise and require the same.
bool safeCSameOrNoContracts(Sema &S, const Decl *A, const Decl *B);

/// The parameter that receives argument I of CE, as its callee's type is
/// written; or null.
const ParmVarDecl *safeCArgParam(const CallExpr *CE, unsigned I);

/// The typedef in FD's result type, as written, whose _Pre and _Post a
/// returned function pointer must have; or null.
const Decl *safeCResultContract(const FunctionDecl *FD);

/// A and B (each a function or a declaration of a function pointer) promise
/// and require the same.
bool safeCSameContracts(Sema &S, const Decl *A, const Decl *B);

/// D (a function or a declaration of a function pointer) has a _Pre.
bool safeCHasPre(Sema &S, const Decl *D);

/// A redeclaration of a function repeats the contracts of its first
/// declaration exactly, or has none.
void checkSafeCContractRedecl(Sema &S, const FunctionDecl *FD);

/// The first struct with an _Invariant that a value of T holds (T itself, a
/// field, an element), or null.
const RecordDecl *safeCInvariantIn(const ASTContext &Ctx, QualType T);

/// A struct with an _Invariant in T that all-zero bytes would break, or null.
const RecordDecl *safeCInvariantZeroFails(const ASTContext &Ctx, QualType T);

/// Memory of type T starts as zero bytes at Loc: reports it and returns false
/// if that breaks an invariant in T.
bool checkSafeCInvariantZero(Sema &S, SourceLocation Loc, QualType T);

/// FD is a field an _Invariant of its struct names.
bool safeCIsInvariantField(const ASTContext &Ctx, const FieldDecl *FD);

/// After an error about T's bytes: a note if T holds a struct with an
/// invariant, whose bytes change only through checked writes.
void noteSafeCInvariantBytes(Sema &S, SourceLocation Loc, QualType T);

/// A global or static variable holding a struct with an _Invariant: its
/// initializer (or zero) must satisfy it. A file-scope variable without an
/// initializer is checked at the end of the file, where a later definition
/// may have given it one.
void checkSafeCInvariantGlobal(Sema &S, const VarDecl *VD, bool EndOfTU);
} // namespace clang

#endif
