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

/// Contracts: _Pre and _Post on a function, _Invariant on a struct or at the
/// top level of a loop body.
enum class SafeCContractKind { Pre, Post, Invariant, Loop };

/// Whether Cond is a condition the prover reads (comparisons joined by '&&' of
/// sums and differences of parameters, 'return' or fields, and constants);
/// reports it if not. D is the function or struct it is written on, null for
/// a loop's, whose condition names locals, parameters and their fields.
bool checkSafeCContractAttr(Sema &S, Decl *D, SafeCContractKind K, Expr *Cond);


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

/// The pointer as written under the implicit conversions and bounds
/// wrappers -fbounds-safety adds for a call argument: its pointee is the
/// type of the memory the callee writes ('char', not the parameter's
/// 'void').
const Expr *safeCAsWritten(const Expr *E);

/// A store of type T may write a struct RD: T is or holds RD, or says
/// nothing of what it writes (void, incomplete).
bool safeCMayHold(const ASTContext &Ctx, QualType T, const RecordDecl *RD);

/// FD is a field an _Invariant of its struct names as a value.
bool safeCIsInvariantValueField(const ASTContext &Ctx, const FieldDecl *FD);

/// FD is an array field an _Invariant of its struct names with 'each': the
/// condition holds of every element.
bool safeCIsInvariantEachField(const ASTContext &Ctx, const FieldDecl *FD);

/// CE calls a <ctype.h> function, whose argument must be EOF or an unsigned
/// char's value.
bool safeCIsCtypeCall(const CallExpr *CE);

/// Safe C's ownership rules run (-mllvm -safe-c-ownership).
bool safeCOwnershipChecked();

/// T is a pointer that carries its bounds (__bidi_indexable, __indexable).
bool safeCIsWidePointer(QualType T);

/// The accesses in a statement that C leaves unsequenced with a store to the
/// same place (static-bounds.md:91-95): an operand of an operator other than
/// ',' '&&' '||' '?:' accesses a place another operand stores to.
struct SafeCUnsequenced {
  /// Reads: lvalue-to-rvalue conversions, assignments, increments and
  /// decrements.
  llvm::DenseSet<const Expr *> Reads;
  /// Stores: assignments, increments and decrements.
  llvm::DenseSet<const Expr *> Stores;
};

/// The unsequenced accesses in S. Place names the place an lvalue (or null)
/// designates, and none when it tracks no place; Overlap holds when two named
/// places may share storage.
SafeCUnsequenced safeCUnsequenced(
    const Stmt *S,
    llvm::function_ref<std::optional<std::string>(const Expr *)> Place,
    llvm::function_ref<bool(const std::string &, const std::string &)> Overlap);

/// A byte read as unsigned char, or EOF: -1 <= return <= 255.
struct SafeCLibraryByte {};

/// return <= the argument at Count; with MinusOne, also return >= -1 (the
/// function returns -1 on error, never below).
struct SafeCLibraryCount {
  unsigned Count;
  bool MinusOne;
};

/// What Safe C knows of a C library function's result, as if declared with
/// _Post (static-bounds.md, "Library facts").
using SafeCLibraryPost = std::variant<SafeCLibraryByte, SafeCLibraryCount>;

/// What a C library function writes besides errno and its own state.
/// Nothing: it reads or allocates or frees (free ends the object's life,
/// so nothing reads it after). Args: only what its pointer arguments
/// point to. Each calls no code of the program's (not stdio: funopen
/// streams call the program back), on glibc, musl, picolibc and Apple's
/// libc. Unknown: any other function, or a declaration not the library's.
enum class SafeCWrites { Unknown, Nothing, Args };

/// What FD's _Writes, merged over its declarations, says a call writes: no
/// _Writes, one that names nothing (the call writes at most errno), or one that
/// names arguments.
SafeCWrites safeCWrites(const FunctionDecl *FD);

/// FD's library fact, if FD is a C library function Safe C knows the result
/// of; true for glibc, musl, picolibc and Apple's libc. The caller decides
/// whether FD's declaration is the library's.
std::optional<SafeCLibraryPost> safeCLibraryPost(const ASTContext &Ctx,
                                                 const FunctionDecl *FD);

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
