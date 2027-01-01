//===--- SemaSafeCContracts.h - Safe C contracts ----------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// Reads _Pre, _Post and _Invariant conditions, checks their form, and spells
// them for the errors about them.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_LIB_SEMA_SEMASAFECCONTRACTS_H
#define LLVM_CLANG_LIB_SEMA_SEMASAFECCONTRACTS_H

#include "clang/AST/Attr.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/SafeCTypes.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/PointerUnion.h"
#include "llvm/ADT/STLFunctionalExtras.h"
#include "llvm/ADT/SmallVector.h"
#include <optional>
#include <string>
#include <variant>

namespace clang {
class Sema;

/// Contracts: _Pre and _Post on a function, _Invariant on a struct or at the
/// top level of a loop body.
enum class SafeCContractKind { Pre, Post, Invariant, Loop };

/// Whether Cond is a condition the prover reads (comparisons joined by '&&' of
/// sums of parameters, what they point to, 'return' or fields, each times a
/// constant); reports it if not. D is the function or struct it is written on,
/// null for a loop's, whose condition names locals, parameters and their
/// fields.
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

/// The least and greatest value of each const table asked for, or none when a
/// value is unknown or too wide.
using SafeCTableRanges =
    llvm::DenseMap<const VarDecl *, std::optional<std::pair<int64_t, int64_t>>>;

/// The range an element read at L has from its table's initializer: L is a
/// subscript of a const, non-volatile, non-weak array of static storage, whose
/// integers no checked code can write.
std::optional<std::pair<int64_t, int64_t>>
safeCConstTableRange(const ASTContext &Ctx, const Expr *L,
                     SafeCTableRanges &Ranges);

/// The pointer as written under the implicit conversions and bounds
/// wrappers -fbounds-safety adds for a call argument: its pointee is the
/// type of the memory the callee writes ('char', not the parameter's
/// 'void').
const Expr *safeCAsWritten(const Expr *E);

/// The name in the lvalue L of a '_Thread_variable', or null: the variable's,
/// or that of the function whose result L dereferences.
const DeclRefExpr *safeCThreadVariable(const Expr *L);

/// The first place a body assigns, increments or takes the address of Param.
struct SafeCParamWrite {
  const ParmVarDecl *Param;
  SourceLocation At;
  bool TakesAddress;
};

/// The writes FD's body has of the parameters its _Post names.
llvm::SmallVector<SafeCParamWrite, 1>
safeCPostParamWrites(const ASTContext &Ctx, const FunctionDecl *FD);

/// Reports a store FD's _Writes does not list, and each of
/// safeCPostParamWrites.
void checkSafeCContractBody(Sema &S, const FunctionDecl *FD);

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

/// FD's library fact, if FD is a C library function Safe C knows the result
/// of; true for glibc, musl, picolibc and Apple's libc. The caller decides
/// whether FD's declaration is the library's.
std::optional<SafeCLibraryPost> safeCLibraryPost(const ASTContext &Ctx,
                                                 const FunctionDecl *FD);

/// After an error about T's bytes: a note if T holds a struct with an
/// invariant, whose bytes change only through checked writes.
void noteSafeCInvariantBytes(Sema &S, SourceLocation Loc, QualType T);

namespace safec {
/// The same local, or the same path of fields from one.
bool sameLValue(const Expr *A, const Expr *B);

/// E reads and writes no memory but the values of scalar variables.
bool readsNoMemory(const Expr *E);

/// The local structs, unions and arrays in Body, in order, that a 'goto' back
/// in the same block sets again while a pointer to the object may be live,
/// and whose initializer reads memory: it may read the object half set.
llvm::SmallVector<const VarDecl *, 2> setAgainByGoto(const Stmt *Body);

/// What an initializer list gives one array element: the value of Init, or
/// Byte where Init is an #embed, which covers more than one element.
struct ListedElement {
  const Expr *Init = nullptr;
  std::optional<unsigned> Byte;
};
/// The elements of the array that List writes out, in order.
llvm::SmallVector<ListedElement, 8> listedElements(const InitListExpr *List);

/// FD has a 'restrict' parameter, and Safe C sees every call of it.
bool hasCheckedRestrict(const FunctionDecl *FD);

struct CLeaf {
  /// Pointee is '*p' of the parameter p at Idx, or 'p->FD' where FD is set.
  enum Kind : uint8_t { Param, Field, Result, Each, Local, Pointee } K = Param;
  unsigned Idx = 0;
  const FieldDecl *FD = nullptr;
  /// A loop _Invariant's operand: a local, a parameter, or a field of one.
  const Expr *LV = nullptr;
  bool operator==(const CLeaf &O) const {
    return K == O.K && Idx == O.Idx && FD == O.FD && sameLValue(LV, O.LV);
  }
};

/// Times * Of.
struct CTerm {
  CLeaf Of;
  int64_t Times = 1;
};

/// The sum of Terms, one for each leaf, is <= C, or != C.
struct CAtom {
  llvm::SmallVector<CTerm, 2> Terms;
  int64_t C = 0;
  bool NE = false;
  bool uses(const CLeaf &L) const {
    return llvm::any_of(Terms, [&](const CTerm &T) { return T.Of == L; });
  }
};

/// One comparison as written (null for a library fact) and what it says.
struct CCmp {
  const BinaryOperator *Src = nullptr;
  llvm::SmallVector<CAtom, 2> Atoms;
  bool uses(const CLeaf &L) const {
    return llvm::any_of(Atoms, [&](const CAtom &A) { return A.uses(L); });
  }
};

using CCond = llvm::SmallVector<CCmp, 2>;

/// The comparison Src of the elements Of, on its left once Kind is read that
/// way, with the sum Bound.
struct CRange {
  const BinaryOperator *Src;
  ElementRange Of;
  BinaryOperatorKind Kind;
  const Expr *Bound;
};
/// E as a comparison of a range of elements, if it is one.
std::optional<CRange> comparedRange(const Expr *E);

/// The pointer a '_Terminated' names, with each integer added to it, or
/// subtracted where Added is false.
struct OffsetPointer {
  struct Offset {
    const Expr *By;
    bool Added;
  };
  const Expr *Pointer = nullptr;
  llvm::SmallVector<Offset, 2> Offsets;
};
OffsetPointer offsetPointer(const Expr *E);

/// Every comparison of C is true of the values ValueOf gives its operands; one
/// with an operand of no known value is not.
bool satisfies(
    const CCond &C,
    llvm::function_ref<std::optional<llvm::APInt>(const CLeaf &)> ValueOf);

/// Where a contract is written: a declaration, or a function type that holds
/// one.
using ContractOwner =
    llvm::PointerUnion<const Decl *, const FunctionProtoType *>;

/// What a store reaches, or a _Writes names: the variable Root, the object at
/// Path inside it, or, with Pointee, what the pointer Root points to. An
/// element of an array stands for the array, and a member of a union for the
/// union.
struct WrittenPlace {
  const VarDecl *Root;
  llvm::SmallVector<const FieldDecl *, 2> Path;
  bool Pointee;
  bool operator==(const WrittenPlace &O) const {
    return Root == O.Root && Path == O.Path && Pointee == O.Pointee;
  }
};

/// What a function promises and requires, from its first declaration (Safe C
/// requires later ones to repeat it or say nothing), or, for a C library
/// function, what Safe C knows of its result.
struct FnContracts {
  CCond Pre, Post, PostIfNonZero;
  llvm::SmallVector<CLeaf, 1> PreTerminated, PostTerminated,
      PostTerminatedIfNonZero;
  bool HasWrites = false;
  llvm::SmallVector<unsigned, 2> Writes, WritesZero;
  llvm::SmallVector<WrittenPlace, 1> WritesGlobals;
  /// The ranges of elements _Writes names.
  llvm::SmallVector<ElementRange, 1> WritesRanges;
  /// The operands of the comparisons of ranges in _Post, and of what its
  /// _Terminated add to a pointer.
  llvm::SmallVector<CLeaf, 2> PostSumUses;
  /// _Writes names elements of the array Of.
  bool writesElementsOf(const ParamField &Of) const {
    return llvm::any_of(WritesRanges, [&](const ElementRange &R) {
      return elementOfParam(R.At) == Of;
    });
  }
};

/// The _Pre and _Post written on Owner, read; the parts that do not read are
/// left empty (they were reported where they were written).
FnContracts readFnContracts(const ASTContext &Ctx, ContractOwner Owner);

/// What a call names as its callee: the function, or the variable, parameter
/// or field it calls through; null for any other callee expression.
const ValueDecl *calleeNamed(const CallExpr *CE);

/// The conjunction of a struct's _Invariant conditions.
CCond invariantOf(const ASTContext &Ctx, const RecordDecl *RD);

/// C names FD as a leaf of kind K.
bool invariantUses(const CCond &C, CLeaf::Kind K, const FieldDecl *FD);

/// The invariant holds for all-zero fields.
bool zeroSatisfies(const CCond &C);

const Expr *writtenLValue(const Expr *E);

const Expr *readLValue(const Expr *E);

/// Results of C library functions, as if declared with _Post (static-bounds.md,
/// "Library facts"); true for glibc, musl, picolibc and Apple's libc.
void libraryPost(const ASTContext &Ctx, const FunctionDecl *FD, FnContracts &C);

/// E as written, or printed where a macro or its length hides that.
std::string spelled(const ASTContext &Ctx, const Expr *E);

/// E as spelled, in parentheses if a comparison would take it apart.
std::string spelledOperand(const ASTContext &Ctx, const Expr *E);

/// A test of E also holds for E computed again after it: E has no effect, and
/// the prover gives both the same value.
bool isRepeatable(const ASTContext &Ctx, const Expr *E);

/// A condition as written, with each leaf spelled by Leaf (an argument, the
/// returned value, a field of an object), the outer comparison negated if
/// asked: the check to write.
std::string renderCond(const ASTContext &Ctx, const Expr *E,
                       ContractOwner Owner, SafeCContractKind K,
                       llvm::function_ref<std::string(const CLeaf &)> Leaf,
                       bool Negate);

/// The condition of an 'if' that rules out what a comparison needs. Without
/// arithmetic it is the comparison negated; with it, the atom that failed in
/// a form whose arithmetic cannot wrap ('off + 4 <= n' gives
/// 'n < 4 || off > n - 4').
std::string checkFor(const ASTContext &Ctx, const CCmp &Cmp, unsigned Atom,
                     ContractOwner Owner, SafeCContractKind K,
                     llvm::function_ref<std::string(const CLeaf &)> Leaf);

/// Where FD's own declarations wrote the condition of its function type that
/// Part belongs to; the type's condition, if no declaration of FD wrote it
/// (the type is shared with another declaration that wrote the same one).
template <typename A>
SourceLocation writtenAt(const SourceManager &SM, const FunctionDecl *FD,
                         ArrayRef<const Expr *> TypeConds, const Expr *Part) {
  SourceLocation Loc = Part->getExprLoc();
  for (unsigned J = 0; J < TypeConds.size(); ++J) {
    SourceRange R = TypeConds[J]->getSourceRange();
    if (SM.isBeforeInTranslationUnit(Loc, R.getBegin()) ||
        SM.isBeforeInTranslationUnit(R.getEnd(), Loc))
      continue;
    for (const FunctionDecl *Redecl : FD->redecls()) {
      auto Written = Redecl->specific_attrs<A>();
      if (static_cast<unsigned>(std::distance(
              Written.begin(), Written.end())) == TypeConds.size())
        return std::next(Written.begin(), J)->getCond()->getExprLoc();
    }
    break;
  }
  return Loc;
}
} // namespace safec
} // namespace clang

#endif
