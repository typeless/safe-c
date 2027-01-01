//===--- SemaSafeCCore.cpp - Safe C core language -------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// Lowers a body from the Clang CFG, and the AST under an element where the CFG
// leaves an evaluated expression out, to the core language of
// safe-c-notes/core-language.md; prints it, and proves its checks.
//
//===----------------------------------------------------------------------===//

#include "SemaSafeCCore.h"
#include "SemaSafeCReport.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Attr.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DynamicRecursiveASTVisitor.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ParentMap.h"
#include "clang/AST/RecordLayout.h"
#include "clang/AST/SafeCTypes.h"
#include "clang/AST/Stmt.h"
#include "clang/Analysis/Analyses/NullabilitySafety.h"
#include "clang/Analysis/Analyses/PostOrderCFGView.h"
#include "clang/Analysis/AnalysisDeclContext.h"
#include "clang/Analysis/CFG.h"
#include "clang/Basic/Builtins.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Lex/Lexer.h"
#include "clang/Sema/Sema.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/DynamicAPInt.h"
#include "llvm/ADT/SetOperations.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/SaveAndRestore.h"
#include "llvm/Support/raw_ostream.h"
#include <deque>
#include <functional>
#include <map>
#include <set>
#include <tuple>

using namespace clang;
using namespace clang::safec::core;

namespace {

/// What a contract condition's names stand for where it is lowered.
/// The value an _Invariant's 'field[]' stands for: one element of Field.
struct ElementValue {
  const FieldDecl *Field;
  Operand Value;
};

struct Names {
  llvm::ArrayRef<Operand> Params;
  std::optional<Operand> Result;
  std::optional<Operand> Object;
  bool Locals = false;
  std::optional<ElementValue> Element;
};

enum class Polarity { Check, Assume };

/// A scalar object inside a larger one, at its byte offset; Type keeps the
/// object's qualifiers. Of is the field whose address it is at, if any.
struct Leaf {
  QualType Type;
  uint64_t Offset;
  const FieldDecl *Of;
};

/// Whether a union's scalar objects are its first member's (as C zeroes it)
/// or none can be named (a copy or a havoc reaches every member's bytes).
enum class UnionLeaves { FirstMember, Refused };

/// The size of the largest array whose elements the lowering stores one by one.
constexpr uint64_t MaxSpelledArrayBytes = uint64_t(1) << 16;

/// T's size in bytes; 0 for a type with no size fixed before the run.
static uint64_t sizeOfFixed(const ASTContext &Ctx, QualType T) {
  if (T->isDependentType() || T->isUndeducedType() || T->isIncompleteType() ||
      T->isFunctionType() || Ctx.getAsVariableArrayType(T))
    return 0;
  return Ctx.getTypeSizeInChars(T).getQuantity();
}

/// How far past its end an __indexable pointer may be: each step of one and
/// each conversion to one is checked against it, so a parameter, a load and a
/// call's result rely on it. And how far past its end an address surely did not
/// wrap.
constexpr uint64_t IndexablePastBytes = SafeCLargestObjectBytes * 2;
constexpr uint64_t NearPastBytes = SafeCLargestObjectBytes * 64;

/// An object that is a variable, or that a pointer variable leads to, and
/// members of it: 's->a.b' is {s, true, {b, a}}.
struct MemberPath {
  const VarDecl *Root;
  bool Arrow;
  llvm::SmallVector<const FieldDecl *, 2> Members;
  bool operator==(const MemberPath &O) const {
    return Root == O.Root && Arrow == O.Arrow && Members == O.Members;
  }
};

/// Writes in a row to fields that the _Invariant of one struct names, with
/// nothing between them that could rely on it. It is checked after the last;
/// from the first to there nothing is known from the _Invariant of a Struct.
struct WriteRow {
  const RecordDecl *Struct;
  MemberPath Object;
  llvm::SmallVector<const Expr *, 4> Writes;
};

/// Elements of Array the function's _Writes lists as At, with what the operands
/// held at the call where that is known.
struct ListedElements {
  const Expr *At;
  safec::ParamField Array;
  std::optional<ElementSpan> Of;
};

class Lowering {
  Sema &S;
  ASTContext &Ctx;
  CFG &G;
  ParentMap &PM;
  Function F;
  llvm::SmallVector<ListedElements, 1> MayWrite;
  unsigned Cur = 0;
  std::optional<unsigned> Halt;
  std::optional<unsigned> Leave;
  std::optional<std::optional<Operand>> Returned;
  llvm::DenseSet<const Stmt *> Elements;
  llvm::DenseMap<const Stmt *, Operand> Values;
  llvm::DenseMap<const Decl *, unsigned> DeclSlots;
  llvm::DenseMap<const Stmt *, unsigned> ExprSlots;
  llvm::DenseMap<const Stmt *, unsigned> CopySlots;
  SafeCUnsequenced Unsequenced;
  llvm::DenseMap<const Expr *, const Expr *> JoinOfArm;
  llvm::DenseMap<const BinaryOperator *, const Expr *> JoinOfLogical;
  llvm::DenseMap<const CFGBlock *, unsigned> BlockOf;
  SafeCTableRanges TableRanges;
  std::optional<NullabilitySafetyOptions> Nullability;
  llvm::SmallDenseSet<unsigned, 4> ThreadVariables;
  /// For a statement, the locals whose initializers evaluate it and may read
  /// the local: codegen has filled the object with zero bytes by then.
  using BeingSetLocals = llvm::SmallVector<const VarDecl *, 1>;
  llvm::DenseMap<const Stmt *, BeingSetLocals> SetBy;
  std::deque<WriteRow> Rows;
  /// The row of each write of one.
  llvm::DenseMap<const Expr *, const WriteRow *> RowOf;
  /// The row whose first write is done and whose last is not.
  const WriteRow *OpenRow = nullptr;

public:
  Lowering(Sema &S, const Decl *D, CFG &G, ParentMap &PM)
      : S(S), Ctx(S.getASTContext()), G(G), PM(PM) {
    F.D = D;
    F.NumParams = 0;
    if (Ctx.getLangOpts().NullabilitySafety)
      Nullability =
          NullabilitySafetyOptions::fromLangOptions(Ctx.getLangOpts());
  }

  Function run(AnalysisDeclContext &AC) {
    llvm::ArrayRef<ParmVarDecl *> Params;
    if (const auto *FD = dyn_cast<FunctionDecl>(F.D))
      Params = FD->parameters();
    else if (const auto *BD = dyn_cast<BlockDecl>(F.D))
      Params = BD->parameters();
    F.NumParams = Params.size();
    for (const ParmVarDecl *P : Params)
      F.Regs.push_back(RegInfo{static_cast<const Decl *>(P)});
    llvm::DenseSet<const VarDecl *> AddressTaken;
    llvm::SmallSetVector<const VarDecl *, 2> ReadWhileSet;
    llvm::SmallVector<const Decl *, 2> BeingSet;
    bool HasGoto = false;
    std::function<void(const Stmt *)> FindAddressTaken = [&](const Stmt *S) {
      if (!S)
        return;
      HasGoto |= isa<GotoStmt>(S);
      if (const auto *DRE = dyn_cast<DeclRefExpr>(S);
          DRE && llvm::is_contained(BeingSet, DRE->getDecl()))
        ReadWhileSet.insert(cast<VarDecl>(DRE->getDecl()));
      if (const auto *DS = dyn_cast<DeclStmt>(S)) {
        const size_t Outer = BeingSet.size();
        for (const Decl *D : DS->decls())
          if (const auto *VD = dyn_cast<VarDecl>(D);
              VD && VD->hasLocalStorage() && VD->getInit())
            BeingSet.push_back(VD);
        for (const Stmt *C : S->children())
          FindAddressTaken(C);
        BeingSet.truncate(Outer);
        return;
      }
      if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(S)) {
        const Expr *Base = ASE->getBase()->IgnoreParens();
        if (const auto *ICE = dyn_cast<ImplicitCastExpr>(Base);
            ICE && ICE->getCastKind() == CK_ArrayToPointerDecay)
          Base = ICE->getSubExpr();
        FindAddressTaken(Base);
        FindAddressTaken(ASE->getIdx());
        return;
      }
      const auto *UO = dyn_cast<UnaryOperator>(S);
      const auto *ICE = dyn_cast<ImplicitCastExpr>(S);
      const Expr *Escaping =
          UO && UO->getOpcode() == UO_AddrOf ? UO->getSubExpr()
          : ICE && ICE->getCastKind() == CK_ArrayToPointerDecay
              ? ICE->getSubExpr()
              : nullptr;
      if (const VarDecl *VD = Escaping ? placeRoot(Escaping) : nullptr)
        AddressTaken.insert(VD);
      if (const auto *OVE = dyn_cast<OpaqueValueExpr>(S))
        FindAddressTaken(OVE->getSourceExpr());
      for (const Stmt *C : S->children())
        FindAddressTaken(C);
    };
    FindAddressTaken(F.D->getBody());
    if (HasGoto)
      ReadWhileSet.insert_range(safec::setAgainByGoto(F.D->getBody()));
    for (const VarDecl *VD : ReadWhileSet)
      setsWith(VD, VD->getInit());
    findRows(F.D->getBody(), AddressTaken);
    llvm::StringMap<const FieldDecl *> FieldOfPlace;
    llvm::StringMap<QualType> TypeOfPlace;
    Unsequenced = safeCUnsequenced(
        F.D->getBody(),
        [&](const Expr *L) -> std::optional<std::string> {
          if (!L)
            return std::nullopt;
          const VarDecl *VD = placeRoot(L);
          if (isLocalVar(VD) && !AddressTaken.count(VD))
            return llvm::utohexstr(uintptr_t(VD));
          const FieldDecl *FD = placeField(L);
          if (!FD && S.isInSafeCUnsafeRegion(L->getBeginLoc()))
            return std::string("memory");
          if (!FD) {
            std::string Key =
                "memory:" +
                llvm::utohexstr(uintptr_t(
                    L->getType().getCanonicalType().getAsOpaquePtr()));
            TypeOfPlace[Key] = L->getType();
            return Key;
          }
          std::string Key = "memory." + llvm::utohexstr(uintptr_t(FD));
          FieldOfPlace[Key] = FD;
          return Key;
        },
        [&](const std::string &A, const std::string &B) {
          if (A == B)
            return true;
          auto FA = FieldOfPlace.find(A), FB = FieldOfPlace.find(B);
          bool MemoryA =
              A == "memory" || FA != FieldOfPlace.end() || TypeOfPlace.count(A);
          bool MemoryB =
              B == "memory" || FB != FieldOfPlace.end() || TypeOfPlace.count(B);
          if (!MemoryA || !MemoryB)
            return false;
          if (FA == FieldOfPlace.end() && FB == FieldOfPlace.end())
            return true;
          if (FA == FieldOfPlace.end() || FB == FieldOfPlace.end()) {
            const FieldDecl *Field =
                (FA == FieldOfPlace.end() ? FB : FA)->second;
            auto T = TypeOfPlace.find(FA == FieldOfPlace.end() ? A : B);
            return T == TypeOfPlace.end() ||
                   !safeCIsInvariantField(Ctx, Field) ||
                   safec::mayHold(Ctx, T->second, Field->getParent());
          }
          return holds(FA->second->getType(), FB->second->getParent()) ||
                 holds(FB->second->getType(), FA->second->getParent());
        });
    unsigned Entry = newBlock();
    Cur = Entry;
    lowerEntry(Params);
    for (const CFGBlock *B : G)
      for (const CFGElement &El : *B)
        if (auto CS = El.getAs<CFGStmt>())
          Elements.insert(CS->getStmt());
    for (const CFGBlock *B : G)
      for (const CFGElement &El : *B)
        if (auto CS = El.getAs<CFGStmt>())
          addJoin(CS->getStmt());
    llvm::SmallVector<const CFGBlock *, 16> Order;
    if (const auto *RPO = AC.getAnalysis<PostOrderCFGView>())
      for (const CFGBlock *B : *RPO)
        if (B)
          Order.push_back(B);
    for (const CFGBlock *B : G)
      Order.push_back(B);
    for (const CFGBlock *B : Order)
      if (B != &G.getEntry() && B != &G.getExit() && !BlockOf.count(B))
        BlockOf[B] = newBlock();
    F.Blocks[Entry].Term = Br{target(*G.getEntry().succ_begin())};
    llvm::DenseSet<const CFGBlock *> Done;
    for (const CFGBlock *B : Order)
      if (BlockOf.count(B) && Done.insert(B).second)
        lowerBlock(*B);
    assert(
        llvm::all_of(JoinOfArm,
                     [&](const auto &Of) { return Values.count(Of.first); }) &&
        "an arm no block lowered leaves its join's slot unset");
    return std::move(F);
  }

private:
  unsigned newBlock() {
    unsigned Id = F.Blocks.size();
    F.Blocks.push_back(Block{{}, Br{Id}});
    return Id;
  }
  unsigned halt() {
    if (!Halt)
      Halt = newBlock();
    return *Halt;
  }
  unsigned target(const CFGBlock::AdjacentBlock &A) {
    const CFGBlock *B = A.getReachableBlock();
    if (!B)
      return halt();
    return B == &G.getExit() ? leave() : BlockOf.lookup(B);
  }
  /// The block that runs off the end of the body.
  unsigned leave() {
    if (!Leave) {
      Leave = newBlock();
      llvm::SaveAndRestore<unsigned> At(Cur, *Leave);
      runOff();
    }
    return *Leave;
  }
  void runOff() {
    std::optional<Operand> V = returnValue();
    checkPost(V, nullptr, F.D->getBody());
    F.Blocks[Cur].Term = Ret{V};
  }

  Reg newReg(Source Src) {
    F.Regs.push_back(RegInfo{Src});
    return Reg{static_cast<unsigned>(F.Regs.size() - 1)};
  }
  /// Emits I; a load, store or havoc of a value that is not a scalar is a
  /// call of unknown with its operands instead. So is a store to a
  /// '_Thread_variable': its row is empty, since no fact is kept about one
  /// (Lean's Triple.store_thread), and it keeps the value.
  void emit(Instruction I) {
    if (const auto *L = std::get_if<Load>(&I); L && !isScalar(L->Type))
      I = Call{L->Result, Unknown{F.Regs[L->Result.Id].Of}, {L->Address}};
    else if (const auto *H = std::get_if<Havoc>(&I); H && !isScalar(H->Type))
      I = Call{H->Result, Unknown{F.Regs[H->Result.Id].Of}, {}};
    else if (const auto *St = std::get_if<Store>(&I)) {
      const auto *V = std::get_if<Reg>(&St->Value);
      Source Of = V ? F.Regs[V->Id].Of : Source();
      if (inThreadVariable(St->Address))
        I = Call{newReg(Of),
                 Unknown{Of},
                 {St->Value},
                 OnlyEffects{{}, AssumeSource::LibraryFact}};
      else if (!isScalar(St->Type))
        I = Call{newReg(Of), Unknown{Of}, {St->Address, St->Value}};
    }
    F.Blocks[Cur].Insts.push_back(std::move(I));
  }

  static Source src(const Stmt *St) { return Source(St); }
  static Source src(const Decl *Dc) { return Source(Dc); }

  Operand constant(QualType T, int64_t V) {
    if (T->isIntegralOrEnumerationType() && !T->isAtomicType())
      return Ctx.MakeIntValue(V, T);
    return llvm::APSInt(llvm::APInt(64, V, true), false);
  }
  Operand sizeConstant(uint64_t V) {
    return Ctx.MakeIntValue(V, Ctx.getSizeType());
  }

  Operand op(std::variant<Arith, Cmp> K, QualType T, Operand A, Operand B,
             Source Src) {
    Reg R = newReg(Src);
    emit(Op{R, K, T, std::move(A), std::move(B)});
    return R;
  }
  /// The value of type T at A. A volatile or atomic object is not held in a
  /// cell, nor is a '_Thread_variable', so its value is one the function does
  /// not compute.
  Operand load(QualType T, Operand A, Source Src) {
    QualType UT = T.getUnqualifiedType();
    if (T.isVolatileQualified() || T->isAtomicType() || inThreadVariable(A))
      return uncomputed(UT, Src);
    Reg R = newReg(Src);
    emit(Load{R, UT, std::move(A)});
    assumeTypeRange(R, UT);
    return R;
  }
  Operand narrow(Operand P, Operand Size, Source Src) {
    Reg R = newReg(Src);
    emit(Narrow{R, std::move(P), std::move(Size)});
    return R;
  }
  /// '&' of Sub keeps the bounds of the pointer Sub is reached through, as
  /// AggExprEmitter::VisitUnaryAddrOf builds them: '&a[i]' has a's, and '&*p'
  /// has p's.
  static bool keepsOperandBounds(const Expr *Sub) {
    Sub = Sub->IgnoreParens();
    if (isa<ArraySubscriptExpr>(Sub))
      return true;
    int DerefLevel = 0;
    while (const auto *UO = dyn_cast<UnaryOperator>(Sub)) {
      if (UO->getOpcode() == UO_Deref)
        ++DerefLevel;
      else if (UO->getOpcode() == UO_AddrOf)
        --DerefLevel;
      else
        break;
      Sub = UO->getSubExpr()->IgnoreParens();
    }
    return DerefLevel == 1 && Sub->IgnoreImpCasts()->isLValue();
  }
  /// The value an unsequenced store of type T writes: unknown, since another
  /// write may land in either order. A pointer keeps V as its operand.
  Operand unsequencedValue(const Expr *Write, QualType T, Operand V) {
    if (!isPointerLike(T))
      return havoc(T.getUnqualifiedType(), src(Write));
    Reg R = newReg(src(Write));
    emit(Call{R, Unknown{src(Write)}, {std::move(V)}});
    return R;
  }
  /// A value of type T that the core does not track. A pointer the function
  /// computes is never one: it goes to an unknown call with its operands, so
  /// the slots it may point into escape.
  Operand havoc(QualType T, Source Src) {
    assert(!isPointerLike(T) && "a computed pointer must keep its operands");
    return uncomputed(T, Src);
  }
  /// A value of type T that no instruction of the function computes: one read
  /// from memory the core does not track, one from outside the function, or
  /// an indeterminate one.
  Operand uncomputed(QualType T, Source Src) {
    Reg R = newReg(Src);
    emit(Havoc{R, T});
    assumeTypeRange(R, T);
    assumeSingle(R, T.getAtomicUnqualifiedType(),
                 isNonnullType(T) ? Nullness::Nonnull : Nullness::MayBeNull);
    return R;
  }
  /// V, of type T, lies in T's range if T is an integer type.
  void assumeTypeRange(Operand V, QualType T) {
    if (!T->isIntegralOrEnumerationType() || T->isAtomicType())
      return;
    QualType UT = T.getUnqualifiedType();
    assumeWidth(V, UT, Ctx.getIntWidth(UT));
  }
  /// V, of integer type T, lies in the range of T's values of Bits bits.
  void assumeWidth(Operand V, QualType T, unsigned Bits) {
    const unsigned Width = Ctx.getIntWidth(T);
    const bool Unsigned = !T->isSignedIntegerOrEnumerationType();
    emit(Assume{
        Compare{Cmp::Ge, T, V,
                llvm::APSInt::getMinValue(Bits, Unsigned).extend(Width)},
        AssumeSource::TypeRange});
    emit(Assume{
        Compare{Cmp::Le, T, V,
                llvm::APSInt::getMaxValue(Bits, Unsigned).extend(Width)},
        AssumeSource::TypeRange});
  }
  Operand slotAddr(unsigned Slot, Source Src) {
    Reg R = newReg(Src);
    emit(SlotAddr{R, Slot});
    return R;
  }
  Operand global(Source Of) {
    Reg R = newReg(Of);
    emit(GlobalAddr{R, Of});
    return R;
  }
  Operand convert(Operand V, QualType From, QualType To, Source Src) {
    if (Ctx.hasSameUnqualifiedType(From, To) ||
        !From->isIntegralOrEnumerationType() ||
        !To->isIntegralOrEnumerationType())
      return V;
    if (Ctx.getIntWidth(From) == Ctx.getIntWidth(To) &&
        From->isSignedIntegerOrEnumerationType() ==
            To->isSignedIntegerOrEnumerationType())
      return V;
    if (const auto *K = std::get_if<llvm::APSInt>(&V)) {
      llvm::APSInt C = K->extOrTrunc(Ctx.getIntWidth(To));
      C.setIsSigned(To->isSignedIntegerOrEnumerationType());
      return C;
    }
    return op(Arith::Add, To, std::move(V), constant(To, 0), Src);
  }
  Operand truth(Operand V, QualType T, Source Src) {
    return op(Cmp::Ne, T, std::move(V), constant(T, 0), Src);
  }
  void check(Cond C, CheckKind K, const Expr *E, const Expr *Atom = nullptr,
             const Expr *Element = nullptr, const Stmt *Exit = nullptr) {
    emit(Check{std::move(C), K, E, Atom, Element, Exit});
  }
  void checkTrue(Operand V, CheckKind K, const Expr *E) {
    check(Compare{Cmp::Ne, Ctx.IntTy, std::move(V), constant(Ctx.IntTy, 0)}, K,
          E);
  }
  void checkUnexpressed(CheckKind K, const Expr *E) {
    checkTrue(havoc(Ctx.IntTy, src(E)), K, E);
  }

  Operand unknown(const Stmt *Construct, llvm::ArrayRef<const Expr *> Ops) {
    llvm::SmallVector<Operand, 4> Args;
    for (const Expr *O : Ops)
      if (O && !O->getType()->isVoidType())
        Args.push_back(lower(O));
      else if (O)
        lower(O);
    Reg R = newReg(src(Construct));
    emit(Call{R, Unknown{Construct}, std::move(Args)});
    const auto *E = dyn_cast<Expr>(Construct);
    if (!E || !E->isPRValue())
      return R;
    if (isRecord(E->getType()))
      return unknownRecord(E);
    assumeTypeRange(R, E->getType());
    return R;
  }
  static bool isRecord(QualType T) {
    return T.getAtomicUnqualifiedType()->isRecordType();
  }
  static bool isScalar(QualType T) {
    return T.getAtomicUnqualifiedType()->isScalarType();
  }
  static bool isPointerLike(QualType T) {
    QualType VT = T.getAtomicUnqualifiedType();
    return VT->isScalarType() && !VT->isArithmeticType();
  }
  /// The address of a fresh slot that At owns, holding a copy of the object of
  /// type T at Src: C passes and returns a struct by value.
  Operand copyOut(const Stmt *At, QualType T, Operand Src) {
    auto [It, New] = CopySlots.try_emplace(At, F.Slots.size());
    if (New)
      F.Slots.push_back(Slot{src(At), T, FixedSize{sizeOfFixed(Ctx, T)}});
    Operand A = slotAddr(It->second, src(At));
    copyLeaves(A, Src, T, At, Ctx.VoidTy);
    return A;
  }
  /// The address of a slot holding E's struct or union value, whose scalar
  /// objects hold unknown values.
  Operand unknownRecord(const Expr *E) {
    Operand A = slotAddr(slotFor(E, E->getType()), src(E));
    storeHavoc(A, E->getType(), E);
    return A;
  }
  Operand unknownChildren(const Stmt *Construct) {
    llvm::SmallVector<const Expr *, 4> Ops;
    for (const Stmt *C : Construct->children())
      if (const auto *E = dyn_cast_or_null<Expr>(C))
        Ops.push_back(E);
    return unknown(Construct, Ops);
  }

  unsigned slotFor(const Decl *Dc, QualType T) {
    auto [It, New] = DeclSlots.try_emplace(Dc, F.Slots.size());
    if (New)
      F.Slots.push_back(Slot{src(Dc), T, FixedSize{sizeOfFixed(Ctx, T)}});
    return It->second;
  }
  unsigned slotFor(const Stmt *St, QualType T) {
    auto [It, New] = ExprSlots.try_emplace(St, F.Slots.size());
    if (New)
      F.Slots.push_back(Slot{src(St), T, FixedSize{sizeOfFixed(Ctx, T)}});
    return It->second;
  }
  /// The size of T in bytes; a variable length array's from the sizes C
  /// evaluated for it, and of an unknown count where its type names no size
  /// ('[*]').
  Operand byteSize(QualType T, Source Src) {
    if (const VariableArrayType *VAT = Ctx.getAsVariableArrayType(T)) {
      const Expr *Size = VAT->getSizeExpr();
      Operand N =
          Size ? convert(lower(Size), Size->getType(), Ctx.getSizeType(), Src)
               : havoc(Ctx.getSizeType(), Src);
      return op(Arith::Mul, Ctx.getSizeType(), std::move(N),
                byteSize(VAT->getElementType(), Src), Src);
    }
    if (T->isVoidType() || T->isFunctionType())
      return sizeConstant(1);
    return sizeConstant(sizeOfFixed(Ctx, T));
  }

  /// The sizes CodeGen evaluates for a variably modified type
  /// (CodeGenFunction::EmitVariablyModifiedType).
  void lowerVariablyModified(QualType T) {
    while (!T.isNull() && T->isVariablyModifiedType()) {
      const Type *Ty = T.getTypePtr();
      switch (Ty->getTypeClass()) {
      case Type::Pointer:
        T = cast<PointerType>(Ty)->getPointeeType();
        break;
      case Type::BlockPointer:
        T = cast<BlockPointerType>(Ty)->getPointeeType();
        break;
      case Type::Adjusted:
        T = cast<AdjustedType>(Ty)->getAdjustedType();
        break;
      case Type::Decayed:
        T = cast<DecayedType>(Ty)->getPointeeType();
        break;
      case Type::ConstantArray:
      case Type::IncompleteArray:
      case Type::ArrayParameter:
        T = cast<ArrayType>(Ty)->getElementType();
        break;
      case Type::VariableArray: {
        const auto *VAT = cast<VariableArrayType>(Ty);
        if (const Expr *Size = VAT->getSizeExpr()) {
          QualType ST = Size->getType().getUnqualifiedType();
          Operand N = lower(Size);
          emit(Assume{Compare{Cmp::Ge, ST, N, constant(ST, 1)},
                      AssumeSource::ArraySize});
          for (const Compare &Within :
               countRange(N, ST, byteSize(VAT->getElementType(), src(Size))))
            emit(Assume{Within, AssumeSource::ArraySize});
        }
        T = VAT->getElementType();
        break;
      }
      case Type::FunctionProto:
      case Type::FunctionNoProto:
        T = cast<FunctionType>(Ty)->getReturnType();
        break;
      case Type::Typedef:
      case Type::Decltype:
      case Type::Auto:
        return;
      case Type::TypeOfExpr:
        lower(cast<TypeOfExprType>(Ty)->getUnderlyingExpr());
        return;
      case Type::Atomic:
        T = cast<AtomicType>(Ty)->getValueType();
        break;
      default: {
        QualType Next = T.getSingleStepDesugaredType(Ctx);
        if (Next == T)
          return;
        T = Next;
        break;
      }
      }
    }
  }

  void lowerEntry(llvm::ArrayRef<ParmVarDecl *> Params) {
    llvm::SmallVector<Operand, 4> Args;
    for (unsigned I = 0; I < Params.size(); ++I) {
      const ParmVarDecl *P = Params[I];
      Args.push_back(Reg{I});
      Operand A = slotAddr(slotFor(P, P->getType()), src(P));
      if (isRecord(P->getType()))
        storeHavoc(A, P->getType(), src(P));
      else
        emit(Store{P->getType(), A, Reg{I}, Ctx.VoidTy});
    }
    for (unsigned I = 0; I < Params.size(); ++I)
      assumeTypeRange(Reg{I}, Params[I]->getType());
    for (const ParmVarDecl *P : Params)
      if (P->getOriginalType()->isVariablyModifiedType())
        lowerVariablyModified(P->getOriginalType());
    const auto *FD = dyn_cast<FunctionDecl>(F.D);
    for (unsigned I = 0; I < Params.size(); ++I)
      assumeCount(Params[I]->getType(), Reg{I}, Args);
    if (const FunctionProtoType *FPT = FD ? safec::contractType(FD) : nullptr)
      for (Conjunct &C : conjuncts(
               FPT->getExtraAttributeInfo().SafeCPre,
               Names{Args, std::nullopt, std::nullopt, false, std::nullopt},
               Polarity::Assume))
        emit(Assume{std::move(C.Fact), AssumeSource::PreAtEntry});
    if (const FunctionProtoType *FPT = FD ? safec::contractType(FD) : nullptr)
      for (const safec::ElementRange &R :
           safec::readFnContracts(Ctx, FPT).WritesRanges)
        MayWrite.push_back(
            {R.At, *safec::elementOfParam(R.At),
             lowerElements(R, Names{Args, std::nullopt, std::nullopt, false,
                                    std::nullopt})});
    if (FD && Nullability)
      for (unsigned I = 0; I < Params.size(); ++I)
        assumeSingle(Reg{I}, Params[I]->getType(),
                     isNonnullType(Params[I]->getType()) ||
                             paramNonnullByDefault(FD, I, *Nullability, nullptr)
                         ? Nullness::Nonnull
                         : Nullness::MayBeNull);
  }

  /// A pointer of type T counted by its annotation: [P, P + count) lies in
  /// its bounds, or, for an or-null count, P is null or it does; a null P
  /// leaves the count unconstrained, so it gets no count range.
  void assumeCount(QualType T, Operand P, llvm::ArrayRef<Operand> Params) {
    const auto *CAT = T->getAs<CountAttributedType>();
    if (!CAT || !CAT->getCountExpr())
      return;
    const Names Of{Params, std::nullopt, std::nullopt, false, std::nullopt};
    assumeCountArithmetic(CAT->getCountExpr(), CAT->getCountExpr(), P,
                          CAT->isOrNull(),
                          [&](const Expr *E) { return lowerPure(E, Of); });
    std::optional<Operand> N = lowerPure(CAT->getCountExpr(), Of);
    if (!N)
      return;
    QualType CT = CAT->getCountExpr()->getType();
    Operand ElementBytes =
        CAT->isCountInBytes()
            ? sizeConstant(1)
            : byteSize(T->getPointeeType(), src(CAT->getCountExpr()));
    if (exceedsLargestObject(CAT->getCountExpr(), ElementBytes))
      return;
    if (!CAT->isOrNull())
      for (Compare &C : countRange(*N, CT, ElementBytes))
        emit(Assume{std::move(C), AssumeSource::CountAnnotation});
    Operand Bytes =
        convert(*N, CT, Ctx.getSizeType(), src(CAT->getCountExpr()));
    if (!CAT->isCountInBytes())
      Bytes = op(Arith::Mul, Ctx.getSizeType(), Bytes, ElementBytes,
                 src(CAT->getCountExpr()));
    if (CAT->isOrNull())
      emit(Assume{When{NonNull{P}, InBounds{P, Bytes}},
                  AssumeSource::CountAnnotation});
    else
      emit(Assume{InBounds{P, Bytes}, AssumeSource::CountAnnotation});
  }

  static bool isGlobal(const Expr *E) {
    const auto *DRE = dyn_cast<DeclRefExpr>(E);
    const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
    return VD && VD->hasGlobalStorage();
  }

  /// Whether the nullability analysis holds a pointer non-null by its
  /// declaration.
  enum class Nullness { Nonnull, MayBeNull };

  /// A field's pointer value, loaded by a read or by a _Take: P3's whole
  /// pointee when the field's declaration makes it non-null, c9's null or
  /// whole pointee otherwise.
  void assumeFieldPointer(const Operand &V, QualType T, const MemberExpr *ME) {
    const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
    if (!FD || !Nullability || !std::holds_alternative<Reg>(V))
      return;
    assumeSingle(
        V, T,
        isNonnullType(FD->getType()) ||
                unannotatedMeansNonnull(FD->getType(), FD, *Nullability)
            ? Nullness::Nonnull
            : Nullness::MayBeNull);
  }

  /// Increment 3's P3: a __single pointer the nullability analysis holds
  /// non-null by its declaration points at a whole object of its pointee;
  /// c9: any other __single pointer is null or does.
  void assumeSingle(Operand V, QualType T, Nullness N) {
    if (!T->isSinglePointerType() || T->isBoundsAttributedType())
      return;
    uint64_t Bytes = sizeOfFixed(Ctx, T->getPointeeType());
    if (!Bytes)
      return;
    if (N == Nullness::Nonnull)
      emit(Assume{InBounds{std::move(V), sizeConstant(Bytes)},
                  AssumeSource::Single});
    else
      emit(Assume{When{NonNull{V}, InBounds{V, sizeConstant(Bytes)}},
                  AssumeSource::Single});
  }

  /// A count N of elements of ElementBytes bytes each is at least 0 and
  /// covers at most SafeCLargestObjectBytes bytes.
  /// Whether a constant count names more bytes than any object holds,
  /// so that no run reaches a non-null pointer with that count.
  bool exceedsLargestObject(const Expr *N, const Operand &ElementBytes) {
    Expr::EvalResult R;
    const auto *K = std::get_if<llvm::APSInt>(&ElementBytes);
    if (!K || N->isValueDependent() || !N->EvaluateAsInt(R, Ctx))
      return false;
    const llvm::APSInt &C = R.Val.getInt();
    if (C.isNegative())
      return true;
    unsigned Width = C.getBitWidth() + K->getBitWidth();
    llvm::APInt Bytes = C.zext(Width) * K->zext(Width);
    return Bytes.ugt(SafeCLargestObjectBytes);
  }

  /// The length of the string P points to, which is less than the bytes of
  /// the largest object, after P is assumed non-null: a nullability error
  /// keeps null out of a strlen argument and of a conversion's operand.
  Reg length(Operand P, const Expr *E) {
    emit(Assume{InBounds{P, constant(Ctx.getSizeType(), 0)},
                AssumeSource::StringLength});
    Reg L = newReg(src(E));
    emit(Length{L, std::move(P)});
    QualType T = Ctx.getSizeType();
    assumeTypeRange(L, T);
    emit(Assume{
        Compare{Cmp::Lt, T, L, constant(T, int64_t(SafeCLargestObjectBytes))},
        AssumeSource::StringLength});
    return L;
  }

  llvm::SmallVector<Compare, 2> countRange(const Operand &N, QualType CT,
                                           const Operand &ElementBytes) {
    if (std::holds_alternative<llvm::APSInt>(N) ||
        !CT->isIntegralOrEnumerationType() || CT->isAtomicType())
      return {};
    QualType UT = CT.getUnqualifiedType();
    llvm::SmallVector<Compare, 2> Range{
        Compare{Cmp::Le, UT, constant(UT, 0), N}};
    const auto *K = std::get_if<llvm::APSInt>(&ElementBytes);
    if (!K || K->isNegative() || K->isZero())
      return Range;
    uint64_t Most = SafeCLargestObjectBytes / K->getZExtValue();
    llvm::APSInt TypeMost = llvm::APSInt::getMaxValue(
        Ctx.getIntWidth(UT), !UT->isSignedIntegerOrEnumerationType());
    if (TypeMost.getActiveBits() <= 64 && TypeMost.getZExtValue() <= Most)
      return Range;
    Range.push_back(Compare{Cmp::Le, UT, N, constant(UT, int64_t(Most))});
    return Range;
  }

  /// The value of the condition of 'x ?: y' where the operator's own value is
  /// that one unconverted: no block of the CFG computes it.
  static const OpaqueValueExpr *conditionKept(const Stmt *St) {
    const auto *BCO = dyn_cast_or_null<BinaryConditionalOperator>(St);
    return BCO && BCO->getTrueExpr() == BCO->getOpaqueValue()
               ? BCO->getOpaqueValue()
               : nullptr;
  }
  /// The expression of an arm that a CFG element lowers.
  static const Expr *armElement(const Expr *Arm) {
    Arm = Arm->IgnoreParens();
    while (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(Arm))
      Arm = MSE->getWrappedExpr()->IgnoreParens();
    return Arm;
  }
  void addJoin(const Stmt *St) {
    const auto *E = dyn_cast<Expr>(St);
    if (!E || E->getType()->isVoidType())
      return;
    if (const auto *BO = dyn_cast<BinaryOperator>(E); BO && BO->isLogicalOp()) {
      slotFor(E, Ctx.IntTy);
      llvm::SmallVector<const Expr *, 4> Operands{BO->getLHS(), BO->getRHS()};
      while (!Operands.empty()) {
        const auto *Inner =
            dyn_cast<BinaryOperator>(Operands.pop_back_val()->IgnoreParens());
        if (Inner && Inner->isLogicalOp()) {
          JoinOfLogical[Inner] = E;
          Operands.push_back(Inner->getLHS());
          Operands.push_back(Inner->getRHS());
        }
      }
      const Expr *Last = armElement(BO->getRHS());
      for (const auto *Inner = dyn_cast<BinaryOperator>(Last);
           Inner && Inner->isLogicalOp();
           Inner = dyn_cast<BinaryOperator>(Last))
        Last = armElement(Inner->getRHS());
      JoinOfArm[Last] = E;
    } else if (const auto *CO = dyn_cast<AbstractConditionalOperator>(E)) {
      slotFor(E, E->getType());
      for (const Expr *Arm : {CO->getTrueExpr(), CO->getFalseExpr()}) {
        if (Arm == conditionKept(CO))
          continue;
        JoinOfArm[armElement(Arm)] = E;
      }
    }
  }
  void storeArm(const Expr *Arm, Operand V) {
    const Expr *J = JoinOfArm.lookup(Arm);
    if (!J)
      return;
    if (isa<BinaryOperator>(J))
      emit(Store{
          Ctx.IntTy, slotAddr(ExprSlots.lookup(J), src(J)),
          op(Cmp::Ne, Arm->getType(), V, constant(Arm->getType(), 0), src(J)),
          Ctx.VoidTy});
    else
      storeJoined(J, V);
  }
  void storeJoined(const Expr *J, Operand V) {
    Operand A = slotAddr(ExprSlots.lookup(J), src(J));
    if (isRecord(J->getType()))
      copyLeaves(A, V, J->getType(), J, Ctx.VoidTy);
    else
      emit(Store{J->getType(), A, V, Ctx.VoidTy});
  }

  /// The variable that Path, a member of an object, starts from.
  static std::optional<MemberPath> memberPath(const MemberExpr *ME) {
    MemberPath Path{nullptr, false, {}};
    while (true) {
      Path.Arrow = ME->isArrow();
      const Expr *Base = Path.Arrow ? ME->getBase()->IgnoreParenImpCasts()
                                    : ME->getBase()->IgnoreParens();
      if (const auto *DRE = dyn_cast<DeclRefExpr>(Base)) {
        Path.Root = dyn_cast<VarDecl>(DRE->getDecl());
        return Path.Root ? std::optional(std::move(Path)) : std::nullopt;
      }
      ME = Path.Arrow ? nullptr : dyn_cast<MemberExpr>(Base);
      const auto *FD = ME ? dyn_cast<FieldDecl>(ME->getMemberDecl()) : nullptr;
      if (!FD)
        return std::nullopt;
      Path.Members.push_back(FD);
    }
  }

  /// What E assigns, increments or decrements, or null.
  static const Expr *written(const Expr *E) {
    if (const auto *BO = dyn_cast<BinaryOperator>(E))
      return BO->isAssignmentOp() ? BO->getLHS()->IgnoreParens() : nullptr;
    const auto *UO = dyn_cast<UnaryOperator>(E);
    return UO && UO->isIncrementDecrementOp() ? UO->getSubExpr()->IgnoreParens()
                                              : nullptr;
  }

  /// The field E writes that an _Invariant names as a value, or null.
  const MemberExpr *namedWrite(const Expr *E) const {
    const Expr *L = written(E);
    const auto *ME = L ? dyn_cast<MemberExpr>(L) : nullptr;
    const auto *FD = ME ? dyn_cast<FieldDecl>(ME->getMemberDecl()) : nullptr;
    return FD && safeCIsInvariantValueField(Ctx, FD) ? ME : nullptr;
  }

  /// Whether an object of type RD has one of type Of inside it.
  static bool contains(const RecordDecl *RD, const RecordDecl *Of) {
    RD = RD ? RD->getDefinition() : nullptr;
    return RD && llvm::any_of(RD->fields(), [&](const FieldDecl *FD) {
             const RecordDecl *In =
                 FD->getType()->getBaseElementTypeUnsafe()->getAsRecordDecl();
             return In && (In->getDefinition() == Of || contains(In, Of));
           });
  }

  /// Whether L is in a struct that may be the one Row's object is inside of,
  /// by another path. After a store to L nothing could be shown of the fields
  /// that Row has not written.
  static bool mayBeAround(const WriteRow &Row, const Expr *L) {
    const auto *ME = dyn_cast<MemberExpr>(L);
    const std::optional<MemberPath> Path =
        ME ? memberPath(ME) : std::optional<MemberPath>();
    if (Path && Path->Root == Row.Object.Root)
      return false;
    for (; ME; ME = dyn_cast<MemberExpr>(ME->getBase()->IgnoreParens()))
      if (const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
          FD && contains(FD->getParent(), Row.Struct))
        return true;
    return false;
  }

  /// Whether E, a statement whose own expression is Whole or part of one, may
  /// stand in Row: it calls nothing, has no control flow, copies no struct,
  /// touches nothing volatile or atomic, reaches a Struct only as Row's object,
  /// leaves Row's variable alone, and writes no struct that may be around it.
  /// Only Whole may write a field an _Invariant names.
  bool fitsRow(const WriteRow &Row, const Expr *E, const Expr *Whole) const {
    const QualType T = E->getType();
    if (E->containsErrors() || T.isVolatileQualified() || T->isAtomicType() ||
        T->isVariablyModifiedType() || (E->isPRValue() && T->isRecordType()))
      return false;
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E))
      return OVE->getSourceExpr() && fitsRow(Row, OVE->getSourceExpr(), Whole);
    if (const auto *Size = dyn_cast<UnaryExprOrTypeTraitExpr>(E))
      return !Size->getTypeOfArgument()->isVariablyModifiedType();
    if (const auto *BO = dyn_cast<BinaryOperator>(E); BO && BO->isLogicalOp())
      return false;
    auto Fits = [&](const Stmt *St) {
      const auto *Sub = dyn_cast_or_null<Expr>(St);
      return !St || (Sub && fitsRow(Row, Sub, Whole));
    };
    if (const auto *BCE = dyn_cast<BoundsCheckExpr>(E))
      return Fits(BCE->getGuardedExpr()) &&
             llvm::all_of(BCE->opaquevalues(), Fits);
    if (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(E))
      return Fits(MSE->getWrappedExpr()) &&
             llvm::all_of(MSE->opaquevalues(), Fits);
    if (!isa<ParenExpr, CastExpr, ConstantExpr, DeclRefExpr, MemberExpr,
             ArraySubscriptExpr, IntegerLiteral, CharacterLiteral,
             FloatingLiteral, UnaryOperator, BinaryOperator, GetBoundExpr,
             PredefinedBoundsCheckExpr, AssumptionExpr,
             BoundsSafetyPointerPromotionExpr>(E))
      return false;
    if (const Expr *L = written(E)) {
      const auto *DRE = dyn_cast<DeclRefExpr>(L);
      if ((DRE && DRE->getDecl() == Row.Object.Root) || mayBeAround(Row, L) ||
          (E != Whole && namedWrite(E)))
        return false;
    }
    if (const auto *ME = dyn_cast<MemberExpr>(E)) {
      const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
      if (!FD || (FD->getParent()->getDefinition() == Row.Struct &&
                  !(memberPath(ME) == Row.Object)))
        return false;
    }
    return llvm::all_of(E->children(), Fits);
  }

  /// Finds the rows in St. One is made of statements that follow each other
  /// in a block, or of the operands of commas, and is in no expression.
  void findRows(const Stmt *St,
                const llvm::DenseSet<const VarDecl *> &AddressTaken) {
    std::optional<WriteRow> Row;
    auto End = [&] {
      if (Row && Row->Writes.size() > 1) {
        Rows.push_back(std::move(*Row));
        for (const Expr *Write : Rows.back().Writes)
          RowOf[Write] = &Rows.back();
      }
      Row.reset();
    };
    std::function<void(const Stmt *)> Next = [&](const Stmt *At) {
      if (!At || isa<NullStmt>(At))
        return;
      const auto *E = dyn_cast<Expr>(At);
      if (!E) {
        End();
        if (const auto *Label = dyn_cast<LabelStmt>(At))
          Next(Label->getSubStmt());
        else if (const auto *Case = dyn_cast<SwitchCase>(At))
          Next(Case->getSubStmt());
        else
          findRows(At, AddressTaken);
        return;
      }
      E = E->IgnoreParens();
      if (const auto *BO = dyn_cast<BinaryOperator>(E);
          BO && BO->getOpcode() == BO_Comma) {
        Next(BO->getLHS());
        Next(BO->getRHS());
        return;
      }
      const Expr *Whole = E;
      while (true) {
        if (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(Whole))
          Whole = MSE->getWrappedExpr()->IgnoreParens();
        else if (const auto *BCE = dyn_cast<BoundsCheckExpr>(Whole))
          Whole = BCE->getGuardedExpr()->IgnoreParens();
        else
          break;
      }
      const MemberExpr *ME = namedWrite(Whole);
      if (Row && fitsRow(*Row, E, Whole)) {
        if (!ME)
          return;
        if (cast<FieldDecl>(ME->getMemberDecl())
                ->getParent()
                ->getDefinition() == Row->Struct) {
          Row->Writes.push_back(Whole);
          return;
        }
      }
      End();
      std::optional<MemberPath> Object = ME ? memberPath(ME) : std::nullopt;
      if (Object && (!Object->Arrow || (isLocalVar(Object->Root) &&
                                        !AddressTaken.count(Object->Root))))
        Row = WriteRow{
            cast<FieldDecl>(ME->getMemberDecl())->getParent()->getDefinition(),
            std::move(*Object),
            {Whole}};
    };
    if (!St || isa<DeclStmt>(St))
      return;
    for (const Stmt *C : St->children()) {
      Next(C);
      if (!isa<CompoundStmt>(St))
        End();
    }
    End();
  }

  void lowerBlock(const CFGBlock &B) {
    assert(!OpenRow && "a row of writes is in one block");
    Cur = BlockOf.lookup(&B);
    Returned.reset();
    const BinaryOperator *Branch = branchComparison(B);
    const UnaryOperator *Not = branchNot(B);
    BeingSetLocals Setting = beingSetBefore(B);
    for (const CFGElement &El : B) {
      auto CS = El.getAs<CFGStmt>();
      BeingSetLocals Now = beingSetAt(El);
      for (const VarDecl *VD : Now)
        if (!llvm::is_contained(Setting, VD))
          emit(Call{newReg(src(VD)),
                    Unknown{src(VD)},
                    {},
                    writesObject(slotAddr(slotFor(VD, VD->getType()), src(VD)),
                                 ObjectWrite::Always)});
      Setting = std::move(Now);
      if (!CS || (CS->getStmt() != Branch && CS->getStmt() != Not))
        lowerElement(El);
    }
    terminate(B);
  }
  /// The locals in SetBy whose initializers evaluate El.
  BeingSetLocals beingSetAt(const CFGElement &El) const {
    auto CS = El.getAs<CFGStmt>();
    return CS ? SetBy.lookup(CS->getStmt()) : BeingSetLocals();
  }
  /// Those whose initializers evaluate the last element before B on every way
  /// into B, so that their writes are done. A jump can leave an initializer
  /// and enter it again.
  BeingSetLocals beingSetBefore(const CFGBlock &B) const {
    if (SetBy.empty() || B.getLabel() || B.pred_empty())
      return {};
    std::optional<BeingSetLocals> Out;
    for (const CFGBlock *Pred : B.preds()) {
      if (!Pred || Pred->empty() ||
          isa_and_nonnull<GotoStmt, IndirectGotoStmt, BreakStmt, ContinueStmt>(
              Pred->getTerminatorStmt()))
        return {};
      BeingSetLocals Last = beingSetAt(Pred->back());
      if (!Out)
        Out = std::move(Last);
      else
        llvm::erase_if(*Out, [&](const VarDecl *VD) {
          return !llvm::is_contained(Last, VD);
        });
    }
    return *Out;
  }
  void setsWith(const VarDecl *VD, const Stmt *St) {
    if (!St)
      return;
    SetBy[St].push_back(VD);
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(St))
      setsWith(VD, OVE->getSourceExpr());
    for (const Stmt *C : St->children())
      setsWith(VD, C);
  }

  /// The comparison of two integers or pointers that B's condition is, not
  /// lowered as a value elsewhere: B branches on it as a comparison.
  const BinaryOperator *branchComparison(const CFGBlock &B) {
    const Expr *C = condition(B);
    const auto *BO = C ? dyn_cast<BinaryOperator>(C->IgnoreParens()) : nullptr;
    if (!BO || !BO->isComparisonOp() || Values.count(BO) ||
        JoinOfArm.count(BO) || !opKind(BO->getOpcode()))
      return nullptr;
    for (const Expr *Side : {BO->getLHS(), BO->getRHS()})
      if (!Side->getType()->isIntegralOrEnumerationType() &&
          !Side->getType()->isPointerType())
        return nullptr;
    return BO;
  }

  /// The `!e` of an integer or a pointer that B's condition is, not lowered
  /// as a value elsewhere: B branches on e compared with 0.
  const UnaryOperator *branchNot(const CFGBlock &B) {
    const Expr *C = condition(B);
    const auto *UO = C ? dyn_cast<UnaryOperator>(C->IgnoreParens()) : nullptr;
    if (!UO || UO->getOpcode() != UO_LNot || Values.count(UO) ||
        JoinOfArm.count(UO))
      return nullptr;
    QualType T = UO->getSubExpr()->getType();
    if (!T->isIntegralOrEnumerationType() && !T->isPointerType())
      return nullptr;
    return UO;
  }

  void lowerElement(const CFGElement &El) {
    if (auto CS = El.getAs<CFGStmt>()) {
      const Stmt *St = CS->getStmt();
      if (const auto *E = dyn_cast<Expr>(St))
        lower(outermostCheckGuarding(E));
      else
        lowerStmt(St);
      return;
    }
    Reg R = newReg(Source());
    llvm::SmallVector<Operand, 1> Args;
    if (auto D = El.getAs<CFGAutomaticObjDtor>())
      Args.push_back(addressOfDecl(D->getVarDecl()));
    emit(Call{R, Unknown{Source()}, std::move(Args)});
  }

  /// The CFG lists a bounds check's guarded expression but not the check, so
  /// the check is lowered where its guarded expression is, before it.
  const Expr *outermostCheckGuarding(const Expr *E) {
    for (const Stmt *P = PM.getParent(E); P; P = PM.getParent(P)) {
      if (const auto *BCE = dyn_cast<BoundsCheckExpr>(P);
          BCE && BCE->getGuardedExpr() == E)
        E = BCE;
      else if (const auto *PBCE = dyn_cast<PredefinedBoundsCheckExpr>(P);
               PBCE && PBCE->getGuardedExpr() == E)
        E = PBCE;
      else
        break;
    }
    return E;
  }

  bool inThreadVariable(const Operand &A) const {
    const auto *R = std::get_if<Reg>(&A);
    return R && ThreadVariables.contains(R->Id);
  }
  /// Base stepped by Off bytes to a part of the object it points to.
  Operand partAddress(Operand Base, uint64_t Off, QualType T, Source Src) {
    if (!Off)
      return Base;
    const bool InThread = inThreadVariable(Base);
    Operand A = op(Arith::Add, Ctx.getPointerType(T), std::move(Base),
                   sizeConstant(Off), Src);
    if (InThread)
      ThreadVariables.insert(std::get<Reg>(A).Id);
    return A;
  }
  Operand threadVariable(const VarDecl *VD) {
    Operand A = global(src(VD));
    ThreadVariables.insert(std::get<Reg>(A).Id);
    return A;
  }
  Operand addressOfDecl(const VarDecl *VD) {
    if (VD->hasGlobalStorage())
      return safec::threadVariable(VD) ? threadVariable(VD) : global(src(VD));
    Operand A = slotAddr(slotFor(VD, VD->getType()), src(VD));
    if (Ctx.getAsVariableArrayType(VD->getType()))
      emit(Assume{InBounds{A, byteSize(VD->getType(), src(VD))},
                  AssumeSource::ArraySize});
    return A;
  }

  void lowerStmt(const Stmt *St) {
    if (const auto *DS = dyn_cast<DeclStmt>(St)) {
      for (const Decl *Dc : DS->decls())
        lowerDecl(Dc, DS);
      return;
    }
    if (const auto *RS = dyn_cast<ReturnStmt>(St)) {
      lowerReturn(RS);
      return;
    }
    if (const auto *AS = dyn_cast<AttributedStmt>(St)) {
      for (const Attr *A : AS->getAttrs())
        if (const auto *IA = dyn_cast<SafeCInvariantAttr>(A))
          lowerLoopInvariant(IA->getCond());
      return;
    }
    if (isa<NullStmt, LabelStmt, CompoundStmt>(St))
      return;
    llvm::SmallVector<const Expr *, 4> Ops;
    if (const auto *GA = dyn_cast<GCCAsmStmt>(St)) {
      for (const Expr *O : GA->outputs())
        Ops.push_back(O);
      for (const Expr *I : GA->inputs())
        Ops.push_back(I);
      unknown(St, Ops);
      return;
    }
    unknownChildren(St);
  }

  /// A statement under an expression the CFG leaves out (a statement
  /// expression in a 'sizeof' operand); control flow in it is not followed,
  /// so each branch is lowered.
  void lowerOutsideCFG(const Stmt *St) {
    if (!St || Elements.count(St))
      return;
    if (const auto *E = dyn_cast<Expr>(St)) {
      lower(E);
      return;
    }
    if (isa<CompoundStmt, AttributedStmt, LabelStmt, NullStmt>(St)) {
      for (const Stmt *C : St->children())
        lowerOutsideCFG(C);
      return;
    }
    if (isa<DeclStmt, ReturnStmt, GCCAsmStmt>(St)) {
      lowerStmt(St);
      return;
    }
    llvm::SmallVector<const Expr *, 4> Ops;
    for (const Stmt *C : St->children())
      if (const auto *E = dyn_cast_or_null<Expr>(C))
        Ops.push_back(E);
      else
        lowerOutsideCFG(C);
    unknown(St, Ops);
  }

  void lowerLoopInvariant(const Expr *Cond) {
    Names N{{}, std::nullopt, std::nullopt, true, std::nullopt};
    for (Conjunct &V : conjuncts({Cond}, N, Polarity::Check))
      check(std::move(V.Fact), CheckKind::LoopInv, Cond, V.Atom);
    for (Conjunct &V : conjuncts({Cond}, N, Polarity::Assume))
      emit(Assume{std::move(V.Fact), AssumeSource::LoopInvariant});
  }

  void lowerDecl(const Decl *Dc, const DeclStmt *DS) {
    if (const auto *TD = dyn_cast<TypedefNameDecl>(Dc)) {
      lowerVariablyModified(TD->getUnderlyingType());
      return;
    }
    const auto *VD = dyn_cast<VarDecl>(Dc);
    if (!VD)
      return;
    if (VD->hasGlobalStorage() || VD->hasExternalStorage()) {
      if (VD->getType()->isVariablyModifiedType())
        lowerVariablyModified(VD->getType());
      return;
    }
    QualType T = VD->getType();
    lowerVariablyModified(T);
    unsigned Slot = slotFor(VD, T);
    if (Ctx.getAsVariableArrayType(T))
      if (auto Bytes = byteSize(T, src(VD)); std::holds_alternative<Reg>(Bytes))
        F.Slots[Slot].Size = ComputedSize{std::get<Reg>(Bytes)};
    Operand A = slotAddr(Slot, src(VD));
    if (const Expr *Init = VD->getInit())
      lowerInto(A, T, Init, false);
    else if (!Ctx.getAsVariableArrayType(T))
      storeHavoc(A, T, DS);
  }

  /// The scalar objects of an object of type T at byte Offset, in order;
  /// false if T holds a bit-field, a variable length array, a union that
  /// Unions refuses, or an array over MaxSpelledArrayBytes.
  bool leaves(QualType T, uint64_t Offset, UnionLeaves Unions,
              llvm::SmallVectorImpl<Leaf> &Out, const FieldDecl *Of = nullptr) {
    if (const ConstantArrayType *CAT = Ctx.getAsConstantArrayType(T)) {
      QualType ET = CAT->getElementType();
      uint64_t Size = sizeOfFixed(Ctx, ET);
      if (sizeOfFixed(Ctx, T) > MaxSpelledArrayBytes)
        return false;
      for (uint64_t K = 0; Size && K < CAT->getZExtSize(); ++K)
        if (!leaves(ET, Offset + K * Size, Unions, Out))
          return false;
      return true;
    }
    if (T->isArrayType())
      return !Ctx.getAsVariableArrayType(T);
    const RecordDecl *RD = T->getAsRecordDecl();
    if (!RD) {
      Out.push_back(Leaf{T, Offset, Of});
      return true;
    }
    RD = RD->getDefinition();
    if (!RD || (RD->isUnion() && Unions == UnionLeaves::Refused))
      return false;
    const ASTRecordLayout &Layout = Ctx.getASTRecordLayout(RD);
    for (const FieldDecl *FD : RD->fields()) {
      if (FD->isUnnamedBitField())
        continue;
      if (FD->isBitField())
        return false;
      uint64_t At = Offset + Layout.getFieldOffset(FD->getFieldIndex()) /
                                 Ctx.getCharWidth();
      if (!leaves(FD->getType(), At, Unions, Out, FD))
        return false;
      if (RD->isUnion())
        break;
    }
    return true;
  }
  Operand leafAddress(Operand Base, const Leaf &L, Source Src) {
    return atField(partAddress(std::move(Base), L.Offset,
                               L.Type.getUnqualifiedType(), Src),
                   L.Of);
  }
  /// The row of a construct that only writes the object at A.
  static EffectRow writesObject(Operand A, ObjectWrite When) {
    return OnlyEffects{{WritesObject{std::move(A), When}},
                       AssumeSource::LibraryFact};
  }
  /// The object of type T at Dst gets the scalar objects of the one at Src.
  void copyLeaves(Operand Dst, Operand Src, QualType T, const Stmt *Construct,
                  QualType Within) {
    llvm::SmallVector<Leaf, 8> Ls;
    if (!leaves(T, 0, UnionLeaves::Refused, Ls)) {
      EffectRow Row = AnyEffect{};
      if (!S.isInSafeCUnsafeRegion(Construct->getBeginLoc()))
        Row = OnlyEffects{{WritesTarget{Dst, T, /*Zeros=*/false}},
                          AssumeSource::LibraryFact};
      emit(Call{newReg(src(Construct)),
                Unknown{Construct},
                {Dst, Src},
                std::move(Row)});
      return;
    }
    for (const Leaf &L : Ls) {
      QualType LT = L.Type.getUnqualifiedType();
      Operand From = leafAddress(Src, L, src(Construct));
      Operand V = load(L.Type, From, src(Construct));
      emit(Store{LT, leafAddress(Dst, L, src(Construct)), V, Within});
    }
  }
  void storeZero(Operand A, QualType T, const Stmt *Construct) {
    llvm::SmallVector<Leaf, 8> Ls;
    if (!leaves(T, 0, UnionLeaves::FirstMember, Ls)) {
      emit(Call{newReg(src(Construct)),
                Unknown{Construct},
                {},
                writesObject(A, ObjectWrite::Always)});
      return;
    }
    for (const Leaf &L : Ls) {
      QualType LT = L.Type.getUnqualifiedType();
      emit(Store{LT, leafAddress(A, L, src(Construct)), constant(LT, 0),
                 Ctx.VoidTy});
    }
  }
  void storeHavoc(Operand A, QualType T, Source Src) {
    llvm::SmallVector<Leaf, 8> Ls;
    if (!leaves(T, 0, UnionLeaves::Refused, Ls)) {
      emit(Call{
          newReg(Src), Unknown{Src}, {}, writesObject(A, ObjectWrite::Always)});
      return;
    }
    for (const Leaf &L : Ls) {
      QualType LT = L.Type.getUnqualifiedType();
      Operand V = uncomputed(LT, Src);
      emit(Store{LT, leafAddress(A, L, Src), V, Ctx.VoidTy});
    }
  }

  /// Lowers the opaque values MSE binds, if it binds them; returns the
  /// expression it wraps.
  const Expr *lowerBindings(const MaterializeSequenceExpr *MSE) {
    if (MSE->isBinding())
      for (auto It = MSE->opaquevalues_begin(); It != MSE->opaquevalues_end();
           ++It)
        lower(*It);
    return MSE->getWrappedExpr();
  }

  /// Stores Init's value at A, an object of type T, as C initializes it.
  void lowerInto(Operand A, QualType T, const Expr *Init, bool Static) {
    const Expr *E = Init;
    while (true) {
      if (const auto *PE = dyn_cast<ParenExpr>(E))
        E = PE->getSubExpr();
      else if (const auto *FE = dyn_cast<FullExpr>(E))
        E = FE->getSubExpr();
      else if (const auto *BCE = dyn_cast<BoundsCheckExpr>(E))
        E = BCE->getGuardedExpr();
      else if (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(E))
        E = lowerBindings(MSE);
      else
        break;
    }
    if (const auto *ILE = dyn_cast<InitListExpr>(E)) {
      if (ILE->isSyntacticForm() && ILE->getSemanticForm())
        ILE = ILE->getSemanticForm();
      if (!ILE->isStringLiteralInit()) {
        lowerInitList(A, T, ILE, Static);
        return;
      }
      E = ILE->getInit(0)->IgnoreParens();
    }
    if (isa<ImplicitValueInitExpr>(E)) {
      storeZero(A, T, E);
      return;
    }
    if (const auto *SL = dyn_cast<StringLiteral>(E); SL && T->isArrayType()) {
      QualType ET =
          Ctx.getAsArrayType(T)->getElementType().getUnqualifiedType();
      uint64_t N =
          sizeOfFixed(Ctx, T) / std::max<uint64_t>(1, sizeOfFixed(Ctx, ET));
      uint64_t Units = SL->getLength();
      for (uint64_t K = 0; K < N; ++K)
        emit(Store{ET, elementAddress(A, ET, K, src(SL)),
                   constant(ET, K < Units ? SL->getCodeUnit(K) : 0),
                   Ctx.VoidTy});
      return;
    }
    if (isRecord(T)) {
      copyLeaves(A, lower(Init), T, E, Ctx.VoidTy);
      return;
    }
    emit(Store{T, A, lower(Init), Ctx.VoidTy});
  }

  /// The type of the object a store to LV writes within: void in an __unsafe
  /// region, the struct whose field LV names, else LV's type.
  QualType writtenWithin(const Expr *LV) const {
    if (S.isInSafeCUnsafeRegion(LV->getBeginLoc()))
      return Ctx.VoidTy;
    if (const auto *ME = dyn_cast<MemberExpr>(LV->IgnoreParens())) {
      const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
      return FD ? QualType(Ctx.getCanonicalTagType(FD->getParent()))
                : Ctx.VoidTy;
    }
    return LV->getType();
  }
  Operand elementAddress(Operand Base, QualType ET, uint64_t K, Source Src) {
    return partAddress(std::move(Base), K * sizeOfFixed(Ctx, ET), ET, Src);
  }
  Operand fieldAddress(Operand Base, const ValueDecl *FD, Source Src) {
    uint64_t Off = Ctx.getFieldOffset(FD) / Ctx.getCharWidth();
    return atField(partAddress(std::move(Base), Off, FD->getType(), Src),
                   dyn_cast<FieldDecl>(FD));
  }
  /// A, the address of Field where there is one.
  Operand atField(Operand A, const FieldDecl *Field) {
    if (const auto *R = Field ? std::get_if<Reg>(&A) : nullptr) {
      F.Regs[R->Id].Parent = Field->getParent();
      F.Regs[R->Id].Field = Field->getCanonicalDecl();
      F.Regs[R->Id].Invariant = safeCIsInvariantField(Ctx, Field);
    }
    return A;
  }

  /// An initializer of a struct with an _Invariant of its own, whose values
  /// are constants and the values of variables of scalar type, is lowered
  /// into a staging slot, checked there, and copied to A: the check reads
  /// cells the prover keeps even where A's object escapes, and with no
  /// memory read or written inside the list the staged order and C's
  /// in-place order give the same values.
  void lowerInitList(Operand A, QualType T, const InitListExpr *ILE,
                     bool Static) {
    const RecordDecl *RD = ILE->getType()->getAsRecordDecl();
    llvm::SmallVector<Leaf, 8> Ls;
    if (Static || !RD || safeCInvariantIn(Ctx, ILE->getType()) != RD ||
        !safec::readsNoMemory(ILE) || !leaves(T, 0, UnionLeaves::Refused, Ls)) {
      storeInitList(A, T, ILE, Static);
      return;
    }
    Operand Stage = slotAddr(slotFor(ILE, T), src(ILE));
    storeInitList(Stage, T, ILE, Static);
    copyLeaves(A, Stage, T, ILE, Ctx.VoidTy);
  }

  void storeInitList(Operand A, QualType T, const InitListExpr *ILE,
                     bool Static) {
    if (!T->isAggregateType() && !T->isUnionType() && ILE->getNumInits() == 1) {
      emit(Store{T, A, lower(ILE->getInit(0)), Ctx.VoidTy});
    } else if (!T->isAggregateType() && !T->isUnionType() &&
               ILE->getNumInits() == 0) {
      emit(Store{T, A, constant(T, 0), Ctx.VoidTy});
    } else {
      lower(ILE);
      if (const auto *RD = T->getAsRecordDecl()) {
        if (RD->isUnion()) {
          if (const FieldDecl *FD = ILE->getInitializedFieldInUnion();
              FD && ILE->getNumInits() == 1)
            lowerField(A, FD, ILE->getInit(0), Static);
          else
            storeZero(A, T, ILE);
        } else {
          unsigned I = 0;
          for (const FieldDecl *FD : RD->fields()) {
            if (FD->isUnnamedBitField())
              continue;
            if (I < ILE->getNumInits())
              lowerField(A, FD, ILE->getInit(I++), Static);
            else
              storeZero(fieldAddress(A, FD, src(ILE)), FD->getType(), ILE);
          }
        }
      } else if (const ConstantArrayType *CAT = Ctx.getAsConstantArrayType(T)) {
        QualType ET = CAT->getElementType();
        const auto Listed = safec::listedElements(ILE);
        uint64_t Spelled = CAT->getZExtSize();
        if (Spelled > Listed.size() &&
            sizeOfFixed(Ctx, T) > MaxSpelledArrayBytes) {
          storeZero(A, T, ILE);
          Spelled = Listed.size();
        }
        for (uint64_t I = 0; I < Spelled; ++I) {
          Operand EA = elementAddress(A, ET, I, src(ILE));
          const safec::ListedElement Element =
              I < Listed.size()
                  ? Listed[I]
                  : safec::ListedElement{ILE->getArrayFiller(), std::nullopt};
          const Expr *Init = Element.Init;
          if (Element.Byte && ET->isIntegralOrEnumerationType() &&
              !ET->isAtomicType())
            emit(Store{ET.getUnqualifiedType(), EA,
                       constant(ET, ET->isBooleanType() ? *Element.Byte != 0
                                                        : *Element.Byte),
                       Ctx.VoidTy});
          else if (Element.Byte)
            storeHavoc(EA, ET, src(Init));
          else if (Init)
            lowerInto(EA, ET, Init, Static);
          else
            storeZero(EA, ET, ILE);
        }
      } else if (T->isArrayType()) {
        storeZero(A, T, ILE);
      } else {
        for (const Expr *I : ILE->inits())
          unknown(I, {I});
      }
    }
    if (!Static && !safec::readsNoMemory(ILE))
      emit(Call{newReg(src(ILE)),
                Unknown{ILE},
                {},
                writesObject(A, ObjectWrite::IfEscaped)});
    if (Static || !safeCInvariantIn(Ctx, ILE->getType()))
      return;
    auto ZeroBreaks = [&](QualType ET) {
      return safeCInvariantZeroFails(Ctx, ET) != nullptr;
    };
    bool LeftZeroBreaks =
        llvm::any_of(ILE->inits(),
                     [&](const Expr *I) {
                       return isa<ImplicitValueInitExpr>(I) &&
                              ZeroBreaks(I->getType());
                     }) ||
        (ILE->hasArrayFiller() && ZeroBreaks(ILE->getArrayFiller()->getType()));
    const RecordDecl *RD = ILE->getType()->getAsRecordDecl();
    RD = RD ? RD->getDefinition() : nullptr;
    if (RD && !RD->isUnion()) {
      unsigned I = 0;
      for (const FieldDecl *FD : RD->fields())
        if (!FD->isUnnamedBitField() && I++ >= ILE->getNumInits())
          LeftZeroBreaks = LeftZeroBreaks || ZeroBreaks(FD->getType());
    }
    if (LeftZeroBreaks)
      checkUnexpressed(CheckKind::InvInit, ILE);
    else if (RD && RD->hasAttr<SafeCInvariantAttr>())
      checkInvariantOf(A, ILE->getType(), CheckKind::InvInit, ILE);
    else
      checkTrue(constant(Ctx.IntTy, 1), CheckKind::InvInit, ILE);
  }

  void lowerField(Operand Base, const FieldDecl *FD, const Expr *Init,
                  bool Static) {
    if (FD->isBitField()) {
      Reg R = newReg(src(Init));
      Operand V = lower(Init);
      emit(Call{R,
                Unknown{Init},
                {std::move(V)},
                writesObject(Base, ObjectWrite::Always)});
      return;
    }
    lowerInto(fieldAddress(Base, FD, src(Init)), FD->getType(), Init, Static);
  }

  void lowerReturn(const ReturnStmt *RS) {
    const Expr *RV = RS->getRetValue();
    if (RV && !RV->getType()->isVoidType()) {
      Operand V = lower(RV);
      if (isRecord(RV->getType()))
        V = copyOut(RS, RV->getType(), V);
      checkPost(V, RV, nullptr);
      Returned = std::optional<Operand>(V);
      return;
    }
    if (RV)
      lower(RV);
    checkPost(std::nullopt, nullptr, RS);
    Returned = std::optional<Operand>();
  }

  /// Checks the function's _Post where it leaves with V: the value of RV, or
  /// at Exit with none the source gives.
  void checkPost(const std::optional<Operand> &V, const Expr *RV,
                 const Stmt *Exit) {
    const auto *FD = dyn_cast<FunctionDecl>(F.D);
    const FunctionProtoType *FPT = FD ? safec::contractType(FD) : nullptr;
    if (!FPT || FPT->getExtraAttributeInfo().SafeCPost.empty())
      return;
    llvm::SmallVector<Operand, 4> Params;
    for (unsigned I = 0; I < F.NumParams; ++I)
      Params.push_back(Reg{I});
    for (Conjunct &C :
         conjuncts(FPT->getExtraAttributeInfo().SafeCPost,
                   Names{Params, V, std::nullopt, false, std::nullopt},
                   Polarity::Check))
      check(std::move(C.Fact), CheckKind::Post, RV ? RV : C.Atom, C.Atom,
            nullptr, Exit);
  }

  void terminate(const CFGBlock &B) {
    if (B.hasNoReturnElement()) {
      F.Blocks[Cur].Term = Br{halt()};
      return;
    }
    llvm::SmallVector<const CFGBlock::AdjacentBlock *, 2> Succs;
    for (const CFGBlock::AdjacentBlock &A : B.succs())
      Succs.push_back(&A);
    if (Succs.size() == 1 && Succs[0]->getReachableBlock() == &G.getExit()) {
      if (Returned)
        F.Blocks[Cur].Term = Ret{*Returned};
      else
        runOff();
      return;
    }
    const Stmt *T = B.getTerminatorStmt();
    if (const auto *BO = dyn_cast_or_null<BinaryOperator>(T);
        BO && BO->isLogicalOp()) {
      const Expr *Join = ExprSlots.count(BO) ? BO : JoinOfLogical.lookup(BO);
      if (Join) {
        Operand A = slotAddr(ExprSlots.lookup(Join), src(Join));
        emit(Store{Ctx.IntTy, A,
                   constant(Ctx.IntTy, BO->getOpcode() == BO_LOr ? 1 : 0),
                   Ctx.VoidTy});
      }
    }
    if (const OpaqueValueExpr *Kept = conditionKept(T);
        Kept && ExprSlots.count(T))
      storeJoined(cast<Expr>(T), lower(Kept));
    if (const auto *SS = dyn_cast_or_null<SwitchStmt>(T)) {
      lowerSwitch(SS, Succs);
      return;
    }
    if (isa_and_nonnull<IndirectGotoStmt>(T)) {
      chooseAny(T, Succs);
      return;
    }
    llvm::SmallVector<const CFGBlock::AdjacentBlock *, 2> Live;
    for (const auto *A : Succs)
      if (A->getReachableBlock())
        Live.push_back(A);
    if (Live.empty()) {
      F.Blocks[Cur].Term = Br{halt()};
      return;
    }
    if (Succs.size() != 2 || Live.size() == 1) {
      if (Live.size() == 1) {
        F.Blocks[Cur].Term = Br{target(*Live[0])};
        return;
      }
      chooseAny(T, Live);
      return;
    }
    const Expr *C = condition(B);
    if (!C) {
      chooseAny(T, Live);
      return;
    }
    if (const BinaryOperator *BO = branchComparison(B)) {
      Operand LV = lower(BO->getLHS()), RV = lower(BO->getRHS());
      F.Blocks[Cur].Term =
          CondBr{Compare{std::get<Cmp>(*opKind(BO->getOpcode())),
                         BO->getLHS()->getType(), LV, RV},
                 target(*Succs[0]), target(*Succs[1])};
      return;
    }
    if (const UnaryOperator *Not = branchNot(B)) {
      const Expr *Sub = Not->getSubExpr();
      F.Blocks[Cur].Term = CondBr{Compare{Cmp::Eq, Sub->getType(), lower(Sub),
                                          constant(Sub->getType(), 0)},
                                  target(*Succs[0]), target(*Succs[1])};
      return;
    }
    Operand V = lower(C);
    F.Blocks[Cur].Term =
        CondBr{Compare{Cmp::Ne, C->getType(), V, constant(C->getType(), 0)},
               target(*Succs[0]), target(*Succs[1])};
  }

  std::optional<Operand> returnValue() {
    const auto *FD = dyn_cast<FunctionDecl>(F.D);
    if (!FD || FD->getReturnType()->isVoidType())
      return std::nullopt;
    if (FD->isMain())
      return constant(FD->getReturnType(), 0);
    return uncomputed(FD->getReturnType(), src(F.D));
  }

  const Expr *condition(const CFGBlock &B) {
    const auto *E = dyn_cast_or_null<Expr>(B.getTerminatorCondition(true));
    while (E) {
      const auto *BO = dyn_cast<BinaryOperator>(E);
      if (!BO || !BO->isLogicalOp() || Values.count(BO) || ExprSlots.count(BO))
        break;
      if (BO == B.getTerminatorStmt())
        break;
      E = BO->getRHS()->IgnoreParens();
    }
    return E;
  }

  void lowerSwitch(const SwitchStmt *SS,
                   llvm::ArrayRef<const CFGBlock::AdjacentBlock *> Succs) {
    const Expr *C = SS->getCond();
    Operand V = lower(C);
    QualType CT = C->getType();
    unsigned Default = Succs.empty() ? halt() : target(*Succs.back());
    for (unsigned I = 0; I + 1 < Succs.size(); ++I) {
      const CFGBlock *B = Succs[I]->getReachableBlock();
      const auto *CS = B ? dyn_cast_or_null<CaseStmt>(B->getLabel()) : nullptr;
      if (!CS)
        continue;
      auto Value = [&](const Expr *E) -> Operand {
        llvm::APSInt K = E->EvaluateKnownConstInt(Ctx);
        K = K.extOrTrunc(Ctx.getIntWidth(CT));
        K.setIsSigned(CT->isSignedIntegerOrEnumerationType());
        return K;
      };
      unsigned Next = newBlock();
      if (const Expr *RHS = CS->getRHS()) {
        unsigned Upper = newBlock();
        F.Blocks[Cur].Term =
            CondBr{Compare{Cmp::Ge, CT, V, Value(CS->getLHS())}, Upper, Next};
        F.Blocks[Upper].Term = CondBr{Compare{Cmp::Le, CT, V, Value(RHS)},
                                      target(*Succs[I]), Next};
      } else {
        F.Blocks[Cur].Term =
            CondBr{Compare{Cmp::Eq, CT, V, Value(CS->getLHS())},
                   target(*Succs[I]), Next};
      }
      Cur = Next;
    }
    F.Blocks[Cur].Term = Br{Default};
  }

  /// Branches to any of Succs: a choice the analysis may not know.
  void chooseAny(const Stmt *T,
                 llvm::ArrayRef<const CFGBlock::AdjacentBlock *> Succs) {
    if (T)
      if (const auto *IG = dyn_cast<IndirectGotoStmt>(T))
        lower(IG->getTarget());
    llvm::SmallVector<const CFGBlock::AdjacentBlock *, 4> Live;
    for (const auto *A : Succs)
      if (A->getReachableBlock())
        Live.push_back(A);
    if (Live.empty()) {
      F.Blocks[Cur].Term = Br{halt()};
      return;
    }
    Operand H = havoc(Ctx.IntTy, src(T));
    for (unsigned I = 0; I + 1 < Live.size(); ++I) {
      unsigned Next = newBlock();
      F.Blocks[Cur].Term =
          CondBr{Compare{Cmp::Eq, Ctx.IntTy, H, constant(Ctx.IntTy, I)},
                 target(*Live[I]), Next};
      Cur = Next;
    }
    F.Blocks[Cur].Term = Br{target(*Live.back())};
  }

  /// E's value, or its address if it is a glvalue; lowered once, where C
  /// evaluates it.
  Operand lower(const Expr *E) {
    if (auto It = Values.find(E); It != Values.end())
      return It->second;
    Operand V = classify(E);
    if (Unsequenced.Reads.count(E) && isPointerLike(E->getType())) {
      Reg R = newReg(src(E));
      emit(Call{R, Unknown{E}, {V}});
      V = R;
    } else if (Unsequenced.Reads.count(E) && isScalar(E->getType()))
      V = havoc(E->getType().getUnqualifiedType(), src(E));
    else if (Unsequenced.Reads.count(E) && isRecord(E->getType()))
      V = unknownRecord(E);
    Values.insert_or_assign(E, V);
    storeArm(E->IgnoreParens() == E ? E : E->IgnoreParens(), V);
    return V;
  }

  Operand classify(const Expr *E) {
    if (E->isPRValue() && E->getType()->isIntegralOrEnumerationType() &&
        !E->HasSideEffects(Ctx) && E->isIntegerConstantExpr(Ctx)) {
      Expr::EvalResult R;
      if (E->EvaluateAsInt(R, Ctx))
        return R.Val.getInt();
    }
    if (const auto *PE = dyn_cast<ParenExpr>(E))
      return lower(PE->getSubExpr());
    if (const auto *CE = dyn_cast<ConstantExpr>(E)) {
      if (CE->hasAPValueResult() && CE->getAPValueResult().isInt())
        return CE->getAPValueResult().getInt();
      return lower(CE->getSubExpr());
    }
    if (const auto *FE = dyn_cast<FullExpr>(E))
      return lower(FE->getSubExpr());
    if (const auto *IL = dyn_cast<IntegerLiteral>(E))
      return llvm::APSInt(IL->getValue(),
                          !E->getType()->isSignedIntegerOrEnumerationType());
    if (const auto *CL = dyn_cast<CharacterLiteral>(E))
      return constant(E->getType(), CL->getValue());
    if (const auto *DRE = dyn_cast<DeclRefExpr>(E))
      return lowerDeclRef(DRE);
    if (const auto *SL = dyn_cast<StringLiteral>(E)) {
      Operand G = global(src(E));
      const auto *AT = Ctx.getAsConstantArrayType(SL->getType());
      if (SL->getCharByteWidth() == 1 && AT &&
          AT->getZExtSize() > SL->getLength())
        emit(Assume{Terminated{G}, AssumeSource::StringLiteral});
      return G;
    }
    if (isa<PredefinedExpr>(E))
      return global(src(E));
    if (isa<FloatingLiteral>(E))
      return havoc(E->getType(), src(E));
    if (const auto *CLE = dyn_cast<CompoundLiteralExpr>(E))
      return lowerCompoundLiteral(CLE);
    if (const auto *CE = dyn_cast<CastExpr>(E)) {
      Operand V = lowerCast(CE);
      if (const auto *To = dyn_cast<ExplicitCastExpr>(CE);
          To && Nullability && To->getTypeAsWritten()->isPointerType() &&
          isNonnullType(To->getTypeAsWritten()) &&
          std::holds_alternative<Reg>(V))
        emit(Assume{
            Compare{Cmp::Ne, CE->getType(), V, constant(CE->getType(), 0)},
            AssumeSource::Single});
      return V;
    }
    if (const auto *UO = dyn_cast<UnaryOperator>(E))
      return lowerUnary(UO);
    if (const auto *BO = dyn_cast<BinaryOperator>(E))
      return lowerBinary(BO);
    if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(E))
      return lowerSubscript(ASE);
    if (const auto *ME = dyn_cast<MemberExpr>(E))
      return lowerMember(ME);
    if (const auto *CE = dyn_cast<CallExpr>(E))
      return lowerCall(CE);
    if (const auto *MTE = dyn_cast<MaterializeTemporaryExpr>(E);
        MTE && isRecord(E->getType()) &&
        isa<CallExpr>(MTE->getSubExpr()->IgnoreParens()))
      return lower(MTE->getSubExpr());
    if (const auto *CO = dyn_cast<AbstractConditionalOperator>(E)) {
      if (!ExprSlots.count(CO))
        return unknownChildren(E);
      if (E->getType()->isVoidType())
        return constant(Ctx.IntTy, 0);
      Operand A = slotAddr(ExprSlots.lookup(CO), src(E));
      if (isRecord(E->getType()))
        return A;
      return load(E->getType(), A, src(E));
    }
    if (const auto *ILE = dyn_cast<InitListExpr>(E)) {
      if (E->getType()->isScalarType() && ILE->getNumInits() == 1)
        return lower(ILE->getInit(0));
      return constant(Ctx.IntTy, 0);
    }
    if (isa<ImplicitValueInitExpr>(E))
      return constant(E->getType(), 0);
    if (const auto *UE = dyn_cast<UnaryExprOrTypeTraitExpr>(E))
      return lowerTrait(UE);
    if (const auto *GSE = dyn_cast<GenericSelectionExpr>(E)) {
      if (GSE->isResultDependent())
        return unknown(E, {});
      return lower(GSE->getResultExpr());
    }
    if (const auto *CE = dyn_cast<ChooseExpr>(E))
      return lower(CE->getChosenSubExpr());
    if (const auto *SE = dyn_cast<StmtExpr>(E)) {
      const CompoundStmt *CS = SE->getSubStmt();
      if (!Elements.count(SE))
        for (const Stmt *St : CS->body())
          lowerOutsideCFG(St);
      if (!CS->body_empty())
        if (const auto *Last = dyn_cast<Expr>(CS->body_back()))
          return lower(Last);
      return constant(Ctx.IntTy, 0);
    }
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E)) {
      if (const Expr *Src = OVE->getSourceExpr())
        return lower(Src);
      return unknown(E, {});
    }
    if (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(E))
      return lower(lowerBindings(MSE));
    if (const auto *BCE = dyn_cast<BoundsCheckExpr>(E)) {
      for (const OpaqueValueExpr *OVE : BCE->opaquevalues())
        lower(OVE);
      checkCountArithmetic(BCE->getCond(), E);
      checkBoundsCondition(BCE->getCond(), E);
      return lower(BCE->getGuardedExpr());
    }
    if (const auto *PBCE = dyn_cast<PredefinedBoundsCheckExpr>(E)) {
      for (const Stmt *C : PBCE->children())
        if (const auto *CE = dyn_cast_or_null<Expr>(C);
            CE && CE != PBCE->getGuardedExpr())
          lower(CE);
      checkUnexpressed(CheckKind::FlexCount, E);
      return lower(PBCE->getGuardedExpr());
    }
    if (const auto *AE = dyn_cast<AssumptionExpr>(E))
      return lower(AE->getWrappedExpr());
    if (const auto *GB = dyn_cast<GetBoundExpr>(E)) {
      Operand P = lower(GB->getSubExpr());
      if (GB->getSubExpr()->getType()->isIndexablePointerType() &&
          GB->getBoundKind() == GetBoundExpr::BK_Lower)
        return P;
      Reg R = newReg(src(E));
      if (GB->getSubExpr()->getType()->isPointerTypeWithBounds())
        emit(Bound{R,
                   GB->getBoundKind() == GetBoundExpr::BK_Upper
                       ? BoundOf::Upper
                       : BoundOf::Lower,
                   std::move(P)});
      else
        emit(Call{R, Unknown{E}, {std::move(P)}});
      return R;
    }
    if (const auto *PPE = dyn_cast<BoundsSafetyPointerPromotionExpr>(E))
      return lowerPromotion(PPE);
    if (const auto *FPE = dyn_cast<ForgePtrExpr>(E)) {
      Operand P = lower(FPE->getAddr());
      std::optional<Operand> N;
      if (const Expr *Size = FPE->getSize())
        N = convert(lower(Size), Size->getType(), Ctx.getSizeType(), src(E));
      else if (uint64_t Bytes =
                   sizeOfFixed(Ctx, E->getType()->getPointeeType());
               Bytes && E->getType()->isSinglePointerType())
        N = sizeConstant(Bytes);
      Reg R = newReg(src(E));
      emit(Call{R,
                Unknown{E},
                {std::move(P)},
                OnlyEffects{{}, AssumeSource::Unsafe}});
      if (N)
        emit(Assume{InBounds{R, std::move(*N)}, AssumeSource::Unsafe});
      return R;
    }
    if (const auto *TIE = dyn_cast<TerminatedByToIndexableExpr>(E)) {
      QualType PT = TIE->getPointer()->getType();
      const auto *VTT = PT->getAs<ValueTerminatedType>();
      if (Nullability && VTT && VTT->getTerminatorValue(Ctx) == 0 &&
          Ctx.getTypeSize(PT->getPointeeType()) == Ctx.getCharWidth()) {
        Operand P = lower(TIE->getPointer());
        Reg L = length(P, E);
        Operand Bytes = L;
        if (TIE->includesTerminator())
          Bytes = op(Arith::Add, Ctx.getSizeType(), L,
                     constant(Ctx.getSizeType(), 1), src(E));
        Operand Q = op(Arith::Add, E->getType(), P,
                       constant(Ctx.getPointerDiffType(), 0), src(E));
        emit(Assume{InBounds{Q, Bytes}, AssumeSource::StringLength});
        if (!TIE->includesTerminator())
          return Q;
        Operand Whole = narrow(std::move(Q), std::move(Bytes), src(E));
        emit(Assume{Terminated{Whole}, AssumeSource::StringLength});
        return Whole;
      }
    }
    if (const auto *TFI = dyn_cast<TerminatedByFromIndexableExpr>(E)) {
      llvm::SmallVector<Operand, 2> Args{lower(TFI->getPointer())};
      if (const Expr *T = TFI->getPointerToTerminator())
        Args.push_back(lower(T));
      const auto *VTT = E->getType()->getAs<ValueTerminatedType>();
      if (!TFI->getPointerToTerminator() && VTT &&
          VTT->getTerminatorValue(Ctx) == 0 &&
          Ctx.getTypeSize(E->getType()->getPointeeType()) == Ctx.getCharWidth())
        check(Terminated{Args.front()}, CheckKind::TermFromIndexable, E);
      else
        checkUnexpressed(CheckKind::TermFromIndexable, E);
      Reg R = newReg(src(E));
      emit(Call{R,
                Unknown{E},
                std::move(Args),
                OnlyEffects{{}, AssumeSource::StringLength},
                {ArgAddress::Returned}});
      return R;
    }
    if (const auto *BE = dyn_cast<BlockExpr>(E)) {
      llvm::SmallVector<Operand, 4> Args;
      for (const BlockDecl::Capture &C : BE->getBlockDecl()->captures())
        if (C.isByRef())
          Args.push_back(addressOfDecl(C.getVariable()));
      Reg R = newReg(src(E));
      emit(Call{R, Unknown{E}, std::move(Args)});
      return R;
    }
    if (const auto *AE = dyn_cast<AtomicExpr>(E)) {
      llvm::SmallVector<const Expr *, 4> Ops(
          AE->getSubExprs(), AE->getSubExprs() + AE->getNumSubExprs());
      if (AE->getOp() == AtomicExpr::AO__c11_atomic_load ||
          AE->getOp() == AtomicExpr::AO__atomic_load_n) {
        for (const Expr *O : Ops)
          lower(O);
        return uncomputed(E->getType(), src(E));
      }
      return unknown(E, Ops);
    }
    if (const auto *OOE = dyn_cast<OffsetOfExpr>(E)) {
      Expr::EvalResult R;
      if (OOE->EvaluateAsInt(R, Ctx))
        return R.Val.getInt();
      return unknownChildren(E);
    }
    return unknownChildren(E);
  }

  Operand lowerDeclRef(const DeclRefExpr *DRE) {
    const ValueDecl *VD = DRE->getDecl();
    if (const auto *ECD = dyn_cast<EnumConstantDecl>(VD))
      return llvm::APSInt(ECD->getInitVal());
    if (isa<FunctionDecl>(VD))
      return global(src(VD));
    if (const auto *V = dyn_cast<VarDecl>(VD);
        V &&
        (!isa<BlockDecl>(F.D) || V->getDeclContext() == cast<BlockDecl>(F.D) ||
         V->hasGlobalStorage()))
      return addressOfDecl(V);
    return unknown(DRE, {});
  }

  Operand lowerCompoundLiteral(const CompoundLiteralExpr *CLE) {
    if (CLE->isFileScope())
      return global(src(CLE));
    QualType T = CLE->getType();
    lowerVariablyModified(T);
    Operand A = slotAddr(slotFor(CLE, T), src(CLE));
    lowerInto(A, T, CLE->getInitializer(), false);
    return A;
  }

  Operand lowerCast(const CastExpr *CE) {
    const Expr *Sub = CE->getSubExpr();
    QualType T = CE->getType();
    if (const auto *ECE = dyn_cast<ExplicitCastExpr>(CE))
      lowerVariablyModified(ECE->getType());
    switch (CE->getCastKind()) {
    case CK_LValueToRValue: {
      if (const auto *DRE = dyn_cast<DeclRefExpr>(Sub->IgnoreParens());
          DRE && isa<VarDecl>(DRE->getDecl()) &&
          Sub->getType().isConstQualified() &&
          !Sub->getType().isVolatileQualified() &&
          T->isIntegralOrEnumerationType()) {
        Expr::EvalResult R;
        if (CE->EvaluateAsInt(R, Ctx))
          return R.Val.getInt();
      }
      Operand A = lower(Sub);
      QualType ST = Sub->getType();
      if (isRecord(T))
        return ST.isVolatileQualified() || ST->isAtomicType()
                   ? unknownRecord(CE)
                   : A;
      if (const auto *ME = dyn_cast<MemberExpr>(Sub->IgnoreParens());
          ME && T->isIntegralOrEnumerationType() && satisfiesInvariant(ME))
        assumeInvariantAt(lower(ME->getBase()),
                          cast<FieldDecl>(ME->getMemberDecl()));
      Operand V = Sub->refersToBitField() ? havoc(T, src(CE))
                  : ST.isVolatileQualified() || ST->isAtomicType()
                      ? uncomputed(T, src(CE))
                      : load(T, A, src(CE));
      if (const FieldDecl *FD = Sub->getSourceBitField();
          FD && T->isIntegralOrEnumerationType() &&
          FD->getBitWidthValue() < Ctx.getIntWidth(T))
        assumeWidth(V, T.getUnqualifiedType(), FD->getBitWidthValue());
      const Expr *Place = Sub->IgnoreParens();
      if (const auto *ME = dyn_cast<MemberExpr>(Place))
        assumeFieldPointer(V, T, ME);
      else if (const auto *UO = dyn_cast<UnaryOperator>(Place);
               Nullability && std::holds_alternative<Reg>(V) &&
               (isa<ArraySubscriptExpr>(Place) || isGlobal(Place) ||
                (UO && UO->getOpcode() == UO_Deref)))
        assumeSingle(
            V, T, isNonnullType(ST) ? Nullness::Nonnull : Nullness::MayBeNull);
      if (const MemberExpr *AME = invariantArray(Sub);
          AME && satisfiesInvariant(AME))
        assumeElementInvariant(cast<FieldDecl>(AME->getMemberDecl()), V);
      if (auto Range = safeCConstTableRange(Ctx, Sub, TableRanges)) {
        emit(Assume{Compare{Cmp::Ge, T, V, constant(T, Range->first)},
                    AssumeSource::ConstTable});
        emit(Assume{Compare{Cmp::Le, T, V, constant(T, Range->second)},
                    AssumeSource::ConstTable});
      }
      return V;
    }
    case CK_ArrayToPointerDecay: {
      Operand P = lower(Sub);
      if (!T->isPointerTypeWithBounds())
        return P;
      return narrow(P, byteSize(Sub->getType(), src(CE)), src(CE));
    }
    case CK_BitCast: {
      Operand P = lower(Sub);
      if (isa<ForgePtrExpr>(Sub->IgnoreParens()) && T->isSinglePointerType())
        if (uint64_t Bytes = sizeOfFixed(Ctx, T->getPointeeType()))
          emit(Assume{InBounds{P, sizeConstant(Bytes)}, AssumeSource::Unsafe});
      return P;
    }
    case CK_NoOp:
    case CK_FunctionToPointerDecay:
    case CK_BuiltinFnToFnPtr:
    case CK_LValueBitCast:
    case CK_AtomicToNonAtomic:
    case CK_NonAtomicToAtomic:
    case CK_AddressSpaceConversion:
      return lower(Sub);
    case CK_BoundsSafetyPointerCast: {
      Operand P = lower(Sub);
      QualType Src = Sub->getType();
      if (Src->isPointerTypeWithBounds()) {
        F.RaisesLower |=
            Src->isIndexablePointerType() && T->isBidiIndexablePointerType();
        if (T->isSinglePointerType() && !T->isBoundsAttributedType())
          checkUnlessNull(P, Src, checkedPointeeSize(Src), CheckKind::ToSingle,
                          CE);
        else if (T->isIndexablePointerType() &&
                 Src->isBidiIndexablePointerType()) {
          check(NotBelow{P}, CheckKind::ToIndexable, CE);
        }
        return P;
      }
      if (!Src->isSinglePointerType() || !T->isPointerTypeWithBounds())
        return P;
      QualType Pointee = Src->getPointeeType();
      if (Pointee->isIncompleteOrSizelessType())
        return narrow(std::move(P), sizeConstant(0), src(CE));
      if (uint64_t Bytes = sizeOfFixed(Ctx, Pointee))
        return narrow(std::move(P), sizeConstant(Bytes), src(CE));
      Reg R = newReg(src(CE));
      emit(Call{R, Unknown{CE}, {std::move(P)}});
      return R;
    }
    case CK_IntegralCast:
      return convert(lower(Sub), Sub->getType(), T, src(CE));
    case CK_IntegralToFloating:
    case CK_FloatingToIntegral:
    case CK_FloatingCast:
    case CK_FloatingToBoolean:
      lower(Sub);
      return havoc(T, src(CE));
    case CK_IntegralToBoolean:
    case CK_PointerToBoolean:
      return truth(lower(Sub), Sub->getType(), src(CE));
    case CK_NullToPointer:
      return constant(T, 0);
    case CK_ToVoid:
      lower(Sub);
      return constant(Ctx.IntTy, 0);
    case CK_IntegralToPointer: {
      Expr::EvalResult R;
      if (Sub->EvaluateAsInt(R, Ctx) && R.Val.getInt() == 0) {
        lower(Sub);
        return constant(T, 0);
      }
      return unknown(CE, {Sub});
    }
    default:
      return unknown(CE, {Sub});
    }
  }

  Operand pointeeSize(QualType PtrT, Source Src) {
    QualType P = PtrT->getPointeeType();
    if (P.isNull())
      return sizeConstant(0);
    if (P->isVoidType() || P->isFunctionType())
      return sizeConstant(1);
    return P->isIncompleteType() ? sizeConstant(0) : byteSize(P, Src);
  }

  /// Each integer '*' and '+' of a count, an operand before what it is an
  /// operand of; not those of a call's arguments, which are opaque in it.
  void countArithmetic(const Expr *C,
                       llvm::SetVector<const BinaryOperator *> &Out) const {
    C = C->IgnoreParens();
    for (const Stmt *Child : C->children())
      if (const auto *CE = dyn_cast_or_null<Expr>(Child))
        countArithmetic(CE, Out);
    if (const auto *BO = dyn_cast<BinaryOperator>(C);
        BO && (BO->getOpcode() == BO_Mul || BO->getOpcode() == BO_Add) &&
        BO->getType()->isIntegerType() && !BO->isIntegerConstantExpr(Ctx))
      Out.insert(BO);
  }
  /// The arithmetic of the count N of a pointer, where Declared is that count
  /// as its type writes it: N has a call's arguments in place of the
  /// parameters, whose own arithmetic may wrap.
  void countArithmetic(const Expr *Declared, const Expr *N,
                       llvm::SetVector<const BinaryOperator *> &Out) const {
    Declared = Declared->IgnoreParenCasts();
    const auto *Written = dyn_cast<BinaryOperator>(Declared);
    if (!Written)
      return;
    N = N->IgnoreParenCasts();
    while (const auto *OVE = dyn_cast<OpaqueValueExpr>(N)) {
      if (!OVE->getSourceExpr())
        return;
      N = OVE->getSourceExpr()->IgnoreParenCasts();
    }
    const auto *BO = dyn_cast<BinaryOperator>(N);
    if (!BO || BO->getOpcode() != Written->getOpcode())
      return;
    countArithmetic(Written->getLHS(), BO->getLHS(), Out);
    countArithmetic(Written->getRHS(), BO->getRHS(), Out);
    if ((BO->getOpcode() == BO_Mul || BO->getOpcode() == BO_Add) &&
        BO->getType()->isIntegerType() && !BO->isIntegerConstantExpr(Ctx))
      Out.insert(BO);
  }
  static NoWrap noWrap(const BinaryOperator *BO, Operand LHS, Operand RHS) {
    return {BO->getOpcode() == BO_Mul ? Arith::Mul : Arith::Add, BO->getType(),
            std::move(LHS), std::move(RHS)};
  }
  /// No integer '*' or '+' in a bounds check's condition wraps, as its
  /// run-time check asks (EmitSafeCCountOverflowChecks).
  void checkCountArithmetic(const Expr *C, const Expr *E) {
    llvm::SetVector<const BinaryOperator *> Of;
    countArithmetic(C, Of);
    for (const BinaryOperator *BO : Of)
      check(noWrap(BO, lower(BO->getLHS()), lower(BO->getRHS())),
            CheckKind::BoundsCheck, E, BO);
  }
  /// Every return of F was checked, by a proof or at run time: F is defined
  /// here, and none is __unsafe or in a system header.
  bool returnsChecked(const FunctionDecl *F) const {
    const FunctionDecl *Def = nullptr;
    if (!F || !F->isDefined(Def) || !Def->getBody())
      return false;
    llvm::SmallVector<const Stmt *, 16> Work{Def->getBody()};
    while (!Work.empty()) {
      const Stmt *St = Work.pop_back_val();
      if (isa<ReturnStmt>(St) &&
          (S.isInSafeCUnsafeRegion(St->getBeginLoc()) ||
           S.getSourceManager().isInSystemHeader(St->getBeginLoc())))
        return false;
      for (const Stmt *Child : St->children())
        if (Child)
          Work.push_back(Child);
    }
    return true;
  }
  /// PPE gives bounds to what a function returns whose returns were not all
  /// checked: its count is a declaration's word, and nothing need have checked
  /// the count's arithmetic.
  bool returnedUnchecked(const BoundsSafetyPointerPromotionExpr *PPE) const {
    const Expr *P = PPE->getPointer()->IgnoreParenCasts();
    while (const auto *OVE = dyn_cast<OpaqueValueExpr>(P)) {
      if (!OVE->getSourceExpr())
        return true;
      P = OVE->getSourceExpr()->IgnoreParenCasts();
    }
    if (const auto *Call = dyn_cast<CallExpr>(P))
      return !returnsChecked(Call->getDirectCallee());
    return !isa<DeclRefExpr, MemberExpr, ArraySubscriptExpr, UnaryOperator>(P);
  }
  /// The arithmetic of the count N of P does not wrap, which whoever gave P its
  /// count has checked; of a null P only where the count is not an or-null one.
  void assumeCountArithmetic(
      const Expr *Declared, const Expr *N, const Operand &P, bool OrNull,
      llvm::function_ref<std::optional<Operand>(const Expr *)> Lower) {
    llvm::SetVector<const BinaryOperator *> Of;
    countArithmetic(Declared, N, Of);
    for (const BinaryOperator *BO : Of) {
      std::optional<Operand> L = Lower(BO->getLHS());
      std::optional<Operand> R = L ? Lower(BO->getRHS()) : std::nullopt;
      if (!R)
        return;
      NoWrap Fact = noWrap(BO, *L, *R);
      if (OrNull)
        emit(Assume{When{NonNull{P}, std::move(Fact)},
                    AssumeSource::CountAnnotation});
      else
        emit(Assume{std::move(Fact), AssumeSource::CountAnnotation});
    }
  }
  /// N elements of ElementSize bytes, in bytes, which do not wrap.
  Operand checkedBytes(Operand N, Operand ElementSize, const Expr *E) {
    const auto *Count = std::get_if<llvm::APSInt>(&N);
    const auto *Size = std::get_if<llvm::APSInt>(&ElementSize);
    bool Wraps = !Size || !Size->isOne();
    if (Count && Size)
      (void)Count->umul_ov(*Size, Wraps);
    if (Wraps)
      check(NoWrap{Arith::Mul, Ctx.getSizeType(), N, ElementSize},
            CheckKind::BoundsCheck, E);
    return op(Arith::Mul, Ctx.getSizeType(), std::move(N),
              std::move(ElementSize), src(E));
  }

  /// A bounds check's condition, one conjunct at a time: `P <= upper(P)` and
  /// `lower(P) <= P` check that P is null or the window [P, P) lies in its
  /// bounds (a null pointer's bounds are null), `N <= upper(P) - P` the window
  /// of N elements of the subtraction's pointee, `P == 0 || C` checks C where
  /// P is not null, an integer comparison checks itself, and any other
  /// conjunct checks its truth; a count wider than size_t is compared in its
  /// own type, so its conjunct checks its truth. Each check implies its
  /// conjunct, so the checks together imply the condition.
  void checkBoundsCondition(const Expr *C, const Expr *E) {
    const Expr *Bare = C->IgnoreParenImpCasts();
    const auto *BO = dyn_cast<BinaryOperator>(Bare);
    auto BoundOf = [](const Expr *X,
                      GetBoundExpr::BoundKind K) -> const Expr * {
      const auto *GB = dyn_cast<GetBoundExpr>(X->IgnoreParenCasts());
      return GB && GB->getBoundKind() == K
                 ? GB->getSubExpr()->IgnoreParenCasts()
                 : nullptr;
    };
    if (BO && BO->getOpcode() == BO_LAnd) {
      checkBoundsCondition(BO->getLHS(), E);
      checkBoundsCondition(BO->getRHS(), E);
      return;
    }
    if (BO && BO->getOpcode() == BO_LOr) {
      const Expr *Test = BO->getLHS()->IgnoreParenImpCasts();
      const Expr *P = nullptr;
      if (const auto *Not = dyn_cast<UnaryOperator>(Test);
          Not && Not->getOpcode() == UO_LNot)
        P = Not->getSubExpr();
      else if (const auto *Eq = dyn_cast<BinaryOperator>(Test);
               Eq && Eq->getOpcode() == BO_EQ &&
               Eq->getRHS()->IgnoreParenCasts()->isNullPointerConstant(
                   Ctx, Expr::NPC_ValueDependentIsNotNull))
        P = Eq->getLHS();
      if (P && P->getType()->isPointerType()) {
        Operand V = lower(P);
        unsigned Checked = newBlock(), Join = newBlock();
        F.Blocks[Cur].Term =
            CondBr{Compare{Cmp::Eq, P->getType(), V, constant(P->getType(), 0)},
                   Join, Checked};
        Cur = Checked;
        checkBoundsCondition(BO->getRHS(), E);
        F.Blocks[Cur].Term = Br{Join};
        Cur = Join;
        return;
      }
    }
    if (BO && BO->getOpcode() == BO_LE) {
      const Expr *L = BO->getLHS()->IgnoreParenCasts();
      const Expr *R = BO->getRHS()->IgnoreParenCasts();
      if (const Expr *P = BoundOf(R, GetBoundExpr::BK_Upper); P && P == L) {
        const Operand At = lower(P);
        check(When{NonNull{At}, InBounds{At, sizeConstant(0)}},
              CheckKind::BoundsCheck, E);
        return;
      }
      if (const Expr *P = BoundOf(L, GetBoundExpr::BK_Lower); P && P == R) {
        const Operand At = lower(P);
        check(When{NonNull{At}, InBounds{At, sizeConstant(0)}},
              CheckKind::BoundsCheck, E);
        return;
      }
      auto Step = [&](const Expr *X, const Expr *P) -> const Expr * {
        const auto *Add = dyn_cast<BinaryOperator>(safeCAsWritten(X));
        return Add && Add->getOpcode() == BO_Add &&
                       Add->getLHS()->getType()->isPointerType() &&
                       Ctx.getTypeSize(Add->getRHS()->getType()) <=
                           Ctx.getTypeSize(Ctx.getSizeType()) &&
                       sameAddress(Add->getLHS(), P)
                   ? Add->getRHS()
                   : nullptr;
      };
      if (const Expr *P = BoundOf(R, GetBoundExpr::BK_Upper)) {
        if (const Expr *K = Step(L, P)) {
          Source Src = src(E);
          Operand Bytes = checkedBytes(
              convert(lower(K), K->getType(), Ctx.getSizeType(), Src),
              byteSize(L->getType()->getPointeeType(), Src), E);
          check(HasRoom{lower(P), std::move(Bytes)}, CheckKind::BoundsCheck, E);
          return;
        }
      }
      if (const Expr *K = Step(R, L)) {
        check(
            Compare{Cmp::Le, K->getType(), constant(K->getType(), 0), lower(K)},
            CheckKind::BoundsCheck, E);
        return;
      }
      const auto *Room = dyn_cast<BinaryOperator>(R);
      if (Room && Room->getOpcode() == BO_Sub &&
          Room->getRHS()->getType()->isPointerType() &&
          Ctx.getTypeSize(BO->getLHS()->getType()) <=
              Ctx.getTypeSize(Ctx.getSizeType())) {
        const Expr *P = BoundOf(Room->getLHS(), GetBoundExpr::BK_Upper);
        if (P && P == Room->getRHS()->IgnoreParenCasts()) {
          Source Src = src(E);
          Operand N = convert(lower(BO->getLHS()), BO->getLHS()->getType(),
                              Ctx.getSizeType(), Src);
          Operand Bytes = checkedBytes(
              std::move(N),
              byteSize(Room->getRHS()->getType()->getPointeeType(), Src), E);
          check(HasRoom{lower(P), std::move(Bytes)}, CheckKind::BoundsCheck, E);
          return;
        }
      }
    }
    if (BO && BO->isComparisonOp() && opKind(BO->getOpcode()) &&
        ((BO->getLHS()->getType()->isIntegralOrEnumerationType() &&
          BO->getRHS()->getType()->isIntegralOrEnumerationType()) ||
         (BO->getLHS()->getType()->isPointerType() &&
          BO->getRHS()->getType()->isPointerType()))) {
      Operand LV = lower(BO->getLHS()), RV = lower(BO->getRHS());
      check(Compare{std::get<Cmp>(*opKind(BO->getOpcode())),
                    BO->getLHS()->getType(), LV, RV},
            CheckKind::BoundsCheck, E);
      return;
    }
    checkTrue(truth(lower(C), C->getType(), src(E)), CheckKind::BoundsCheck, E);
  }

  void checkUnlessNull(Operand P, QualType PT, Operand Size, CheckKind K,
                       const Expr *E) {
    unsigned Checked = newBlock(), Join = newBlock();
    F.Blocks[Cur].Term =
        CondBr{Compare{Cmp::Eq, PT, P, constant(PT, 0)}, Join, Checked};
    Cur = Checked;
    check(InBounds{P, Size}, K, E);
    F.Blocks[Cur].Term = Br{Join};
    Cur = Join;
  }

  /// The bytes checked behind a pointer of type PtrT: its pointee's size, or 1
  /// when that is not a constant (void, an incomplete type, a function, a
  /// variable length array).
  Operand checkedPointeeSize(QualType PtrT) {
    QualType P = PtrT->getPointeeType();
    if (P.isNull() || P->isIncompleteType() || P->isFunctionType() ||
        P->isSizelessType() || P->isVoidType() || !P->isConstantSizeType())
      return sizeConstant(1);
    return sizeConstant(sizeOfFixed(Ctx, P));
  }

  Operand pointerStep(Operand P, QualType PtrT, Operand N, QualType NT,
                      bool Subtract, Source Src) {
    Operand Count = convert(std::move(N), NT, Ctx.getPointerDiffType(), Src);
    Operand Bytes = op(Arith::Mul, Ctx.getPointerDiffType(), std::move(Count),
                       pointeeSize(PtrT, Src), Src);
    return op(Subtract ? Arith::Sub : Arith::Add, PtrT, std::move(P),
              std::move(Bytes), Src);
  }

  Operand lowerUnary(const UnaryOperator *UO) {
    const Expr *Sub = UO->getSubExpr();
    QualType T = UO->getType();
    switch (UO->getOpcode()) {
    case UO_Deref: {
      Operand P = lower(Sub);
      if (safeCIsWidePointer(Sub->getType()))
        check(InBounds{P, checkedPointeeSize(Sub->getType())}, CheckKind::Deref,
              UO);
      return P;
    }
    case UO_AddrOf: {
      Operand P = lower(Sub);
      if (!T->isPointerTypeWithBounds() || keepsOperandBounds(Sub))
        return P;
      QualType Object = Sub->getType();
      while (const VariableArrayType *VAT = Ctx.getAsVariableArrayType(Object))
        Object = VAT->getElementType();
      return narrow(P, sizeConstant(sizeOfFixed(Ctx, Object)), src(UO));
    }
    case UO_Plus:
    case UO_Extension:
      return lower(Sub);
    case UO_Minus:
      if (Sub->getType()->isRealFloatingType()) {
        lower(Sub);
        return havoc(T, src(UO));
      }
      return op(Arith::Sub, T, constant(T, 0), lower(Sub), src(UO));
    case UO_Not:
      return op(Arith::Xor, T, lower(Sub), constant(T, -1), src(UO));
    case UO_LNot:
      if (Sub->getType()->isRealFloatingType()) {
        lower(Sub);
        return havoc(T, src(UO));
      }
      return op(Cmp::Eq, Sub->getType(), lower(Sub),
                constant(Sub->getType(), 0), src(UO));
    case UO_PreInc:
    case UO_PreDec:
    case UO_PostInc:
    case UO_PostDec:
      return lowerIncDec(UO);
    default:
      return unknown(UO, {Sub});
    }
  }

  Operand lowerIncDec(const UnaryOperator *UO) {
    const Expr *Sub = UO->getSubExpr();
    QualType T = Sub->getType();
    if (T->isRealFloatingType() && !T.isVolatileQualified()) {
      Operand A = lower(Sub);
      Operand Old = load(T.getUnqualifiedType(), A, src(UO));
      Operand New = havoc(T.getUnqualifiedType(), src(UO));
      emit(Store{T.getUnqualifiedType(), A, New, writtenWithin(Sub)});
      emitWriteChecks(UO, Sub);
      return UO->isPrefix() ? New : Old;
    }
    if (T->isAtomicType() || Sub->refersToBitField() ||
        (!T->isIntegralOrEnumerationType() && !T->isPointerType()) ||
        (T->isPointerType() &&
         Ctx.getAsVariableArrayType(T->getPointeeType()))) {
      Operand V = unknown(UO, {Sub});
      emitWriteChecks(UO, Sub);
      return V;
    }
    Operand A = lower(Sub);
    assumeInvariantBeforeWrite(Sub);
    Operand Old = load(T, A, src(UO));
    bool Down = UO->isDecrementOp();
    if (T->isPointerType() && T->isValueTerminatedType() && UO->isIncrementOp())
      checkTerminatedStep(Old, T, UO);
    Operand New =
        T->isPointerType()
            ? pointerStep(Old, T, constant(Ctx.IntTy, 1), Ctx.IntTy, Down,
                          src(UO))
            : op(Down ? Arith::Sub : Arith::Add, T.getUnqualifiedType(), Old,
                 constant(T, 1), src(UO));
    if (T->isPointerType() &&
        !(T->isValueTerminatedType() && UO->isIncrementOp()) &&
        T->isIndexablePointerType())
      checkIndexableStep(UO, Down, T, constant(Ctx.IntTy, 1), Ctx.IntTy, New);
    emit(
        Store{T.getUnqualifiedType(), A,
              Unsequenced.Stores.count(UO) ? unsequencedValue(UO, T, New) : New,
              writtenWithin(Sub)});
    emitWriteChecks(UO, Sub, storedBy(UO, New));
    return UO->isPrefix() ? New : Old;
  }

  /// The value Write stores: V, but for an unsequenced store.
  std::optional<Operand> storedBy(const Expr *Write, Operand V) const {
    return Unsequenced.Stores.count(Write) ? std::nullopt
                                           : std::optional(std::move(V));
  }

  void checkTerminatedStep(Operand P, QualType PtrT, const Expr *E) {
    const auto *VTT = PtrT->getAs<ValueTerminatedType>();
    QualType ET = PtrT->getPointeeType();
    if (!VTT || ET.isNull() || ET->isIncompleteType()) {
      checkUnexpressed(CheckKind::TermStep, E);
      return;
    }
    llvm::APSInt Term = VTT->getTerminatorValue(Ctx);
    Operand V = load(ET, P, src(E));
    check(Compare{Cmp::Ne, ET.getUnqualifiedType(), V,
                  llvm::APSInt(Term.extOrTrunc(Ctx.getIntWidth(ET)),
                               !ET->isSignedIntegerOrEnumerationType())},
          CheckKind::TermStep, E);
  }

  /// The checks a write to L brings: the _Invariant atoms that name the field L
  /// writes, of the object after the write. In a row of writes the last brings
  /// those of all, each reported at the last write to a field it names. Stored
  /// is the value the write stores, where the lowering has it.
  void emitWriteChecks(const Expr *Write, const Expr *L,
                       std::optional<Operand> Stored = std::nullopt) {
    if (const MemberExpr *ME = invariantArray(L)) {
      const auto *FD = cast<FieldDecl>(ME->getMemberDecl());
      if (const auto To = safec::elementOfParam(L); To && !MayWrite.empty()) {
        const Operand At = lower(L);
        const auto *R = std::get_if<Reg>(&At);
        const std::optional<ElementOf> Of =
            R ? F.Regs[R->Id].Element : std::nullopt;
        checkWrites(L, *To,
                    Of ? std::optional(std::pair(Of->Index, Of->Index))
                       : std::nullopt);
      }
      Operand New = Stored ? *Stored : load(L->getType(), lower(L), src(Write));
      for (Conjunct &C : conjuncts(atomsNaming(FD, true),
                                   Names{{},
                                         std::nullopt,
                                         std::nullopt,
                                         false,
                                         ElementValue{FD, New}},
                                   Polarity::Check))
        check(std::move(C.Fact), CheckKind::InvWrite, Write, C.Atom);
      return;
    }
    const auto *ME = dyn_cast<MemberExpr>(L->IgnoreParens());
    const auto *FD = ME ? dyn_cast<FieldDecl>(ME->getMemberDecl()) : nullptr;
    if (!FD || !safeCIsInvariantValueField(Ctx, FD))
      return;
    const WriteRow *Row = RowOf.lookup(Write);
    OpenRow = Row && Row->Writes.back() != Write ? Row : nullptr;
    if (OpenRow)
      return;
    const Operand Object = lower(ME->getBase());
    auto Naming = [&](const Expr *One) {
      return atomsNaming(cast<FieldDecl>(namedWrite(One)->getMemberDecl()),
                         false);
    };
    llvm::ArrayRef<const Expr *> Later =
        Row ? llvm::ArrayRef(Row->Writes) : llvm::ArrayRef(Write);
    while (!Later.empty()) {
      const Expr *One = Later.consume_front();
      llvm::SmallVector<const Expr *, 4> Atoms = Naming(One);
      llvm::erase_if(Atoms, [&](const Expr *Atom) {
        return llvm::any_of(Later, [&](const Expr *After) {
          return llvm::is_contained(Naming(After), Atom);
        });
      });
      for (Conjunct &C : conjuncts(
               Atoms, Names{{}, std::nullopt, Object, false, std::nullopt},
               Polarity::Check))
        check(std::move(C.Fact), CheckKind::InvWrite, One, C.Atom);
    }
  }

  /// L as an element of an array field whose struct's _Invariant bounds
  /// each element ('field[]'): the member expression naming the field.
  const MemberExpr *invariantArray(const Expr *L) {
    const auto *ASE = dyn_cast<ArraySubscriptExpr>(L->IgnoreParens());
    const auto *ME =
        ASE ? dyn_cast<MemberExpr>(ASE->getBase()->IgnoreParenImpCasts())
            : nullptr;
    const auto *FD = ME ? dyn_cast<FieldDecl>(ME->getMemberDecl()) : nullptr;
    return FD && safeCIsInvariantEachField(Ctx, FD) ? ME : nullptr;
  }

  /// The field an _Invariant's 'field[]' names, if ASE is one.
  static const FieldDecl *eachLeaf(const ArraySubscriptExpr *ASE) {
    const auto *Idx =
        dyn_cast<DeclRefExpr>(ASE->getIdx()->IgnoreParenImpCasts());
    const auto *Each = Idx ? dyn_cast<VarDecl>(Idx->getDecl()) : nullptr;
    if (!Each || !Each->isImplicit() || !Each->getIdentifier() ||
        Each->getName() != "__safec_each")
      return nullptr;
    const auto *Base =
        dyn_cast<DeclRefExpr>(ASE->getBase()->IgnoreParenImpCasts());
    return Base ? dyn_cast<FieldDecl>(Base->getDecl()) : nullptr;
  }

  /// The atoms of FD's struct's _Invariant that name FD: as a value, or with
  /// Each as 'FD[]'.
  llvm::SmallVector<const Expr *, 4> atomsNaming(const FieldDecl *FD,
                                                 bool Each) {
    std::function<bool(const Stmt *)> Mentions = [&](const Stmt *S) {
      if (!S)
        return false;
      if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(S))
        return Each && eachLeaf(ASE) == FD;
      if (const auto *DRE = dyn_cast<DeclRefExpr>(S))
        return !Each && DRE->getDecl() == FD;
      return llvm::any_of(S->children(), Mentions);
    };
    llvm::SmallVector<const Expr *, 4> Atoms;
    std::function<void(const Expr *)> Split = [&](const Expr *E) {
      E = E->IgnoreParens();
      if (const auto *BO = dyn_cast<BinaryOperator>(E);
          BO && BO->getOpcode() == BO_LAnd) {
        Split(BO->getLHS());
        Split(BO->getRHS());
        return;
      }
      if (Mentions(E))
        Atoms.push_back(E);
    };
    if (const RecordDecl *RD = FD->getParent()->getDefinition())
      for (const auto *At : RD->specific_attrs<SafeCInvariantAttr>())
        Split(At->getCond());
    return Atoms;
  }

  /// What List gives FD, or null where it leaves FD zero.
  static const Expr *fieldInit(const InitListExpr *List, const FieldDecl *FD) {
    unsigned At = 0;
    for (const FieldDecl *Before : FD->getParent()->fields()) {
      if (Before == FD)
        break;
      At += !Before->isUnnamedBitField();
    }
    const Expr *Init = At < List->getNumInits() ? List->getInit(At) : nullptr;
    return Init && !isa<ImplicitValueInitExpr>(Init) ? Init : nullptr;
  }

  /// Checks the _Invariant of the struct at A, of type T (or the one in T).
  void checkInvariantOf(Operand A, QualType T, CheckKind K,
                        const InitListExpr *E) {
    const RecordDecl *RD = T->getAsRecordDecl();
    RD = RD ? RD->getDefinition() : nullptr;
    if (!RD || !RD->hasAttr<SafeCInvariantAttr>()) {
      checkUnexpressed(K, E);
      return;
    }
    auto Check = [&](llvm::ArrayRef<const Expr *> Conds,
                     std::optional<ElementValue> Element, const Expr *Init) {
      for (Conjunct &C : conjuncts(
               Conds, Names{{}, std::nullopt, A, false, std::move(Element)},
               Polarity::Check))
        check(std::move(C.Fact), K, E, C.Atom, Init);
    };
    llvm::SmallVector<const Expr *, 4> Whole;
    for (const auto *At : RD->specific_attrs<SafeCInvariantAttr>())
      Whole.push_back(At->getCond());
    Whole = atomsOf(Whole);
    for (const FieldDecl *FD : RD->fields()) {
      const auto *CAT = Ctx.getAsConstantArrayType(FD->getType());
      if (!CAT || !safeCIsInvariantEachField(Ctx, FD))
        continue;
      llvm::SmallVector<const Expr *, 4> Each = atomsNaming(FD, true);
      llvm::erase_if(Whole, [&](const Expr *Atom) {
        return llvm::is_contained(Each, Atom);
      });
      QualType ET = CAT->getElementType();
      Operand Array = fieldAddress(A, FD, src(E));
      const Expr *Given = fieldInit(E, FD);
      const auto *List = dyn_cast_or_null<InitListExpr>(Given);
      const auto Listed = List ? safec::listedElements(List)
                               : llvm::SmallVector<safec::ListedElement, 8>();
      const Expr *Filler = List ? List->getArrayFiller() : nullptr;
      const bool RestZero =
          !Given || (List && (!Filler || isa<ImplicitValueInitExpr>(Filler)));
      bool LeavesZero = false;
      for (uint64_t I = 0; I < CAT->getZExtSize(); ++I) {
        const Expr *Init = !List               ? Given
                           : I < Listed.size() ? Listed[I].Init
                                               : Filler;
        if (RestZero && (!Init || isa<ImplicitValueInitExpr>(Init))) {
          LeavesZero = true;
          if (I >= Listed.size())
            break;
          continue;
        }
        Check(Each,
              ElementValue{
                  FD, load(ET, elementAddress(Array, ET, I, src(E)), src(E))},
              Init);
      }
      if (LeavesZero)
        Check(Each, ElementValue{FD, constant(ET, 0)}, nullptr);
    }
    Check(Whole, std::nullopt, nullptr);
  }

  /// Conds split at each '&&'.
  static llvm::SmallVector<const Expr *, 4>
  atomsOf(llvm::ArrayRef<const Expr *> Conds) {
    llvm::SmallVector<const Expr *, 4> Atoms;
    std::function<void(const Expr *)> Split = [&](const Expr *E) {
      E = E->IgnoreParens();
      if (const auto *BO = dyn_cast<BinaryOperator>(E);
          BO && BO->getOpcode() == BO_LAnd) {
        Split(BO->getLHS());
        Split(BO->getRHS());
        return;
      }
      Atoms.push_back(E);
    };
    for (const Expr *C : Conds)
      Split(C);
    return Atoms;
  }

  /// The pointer a '_Terminated' names, with the bytes its count gives it,
  /// and what the condition adds to it.
  std::optional<Terminated> lowerTerminated(const Expr *E, const Names &N) {
    const safec::OffsetPointer Of = safec::offsetPointer(E);
    const std::optional<Operand> P = lowerCounted(Of.Pointer, N);
    if (!P || Of.Offsets.empty())
      return P ? std::optional(Terminated{*P}) : std::nullopt;
    std::optional<Operand> Bytes;
    for (const auto &[By, Added] : llvm::reverse(Of.Offsets)) {
      const std::optional<Operand> One = lowerExact(By, N);
      if (!One)
        return std::nullopt;
      Bytes = !Bytes && Added
                  ? One
                  : exactOp(Added ? Arith::Add : Arith::Sub,
                            Bytes.value_or(constant(Ctx.Int128Ty, 0)), *One,
                            src(E));
      if (!Bytes)
        return std::nullopt;
    }
    return Terminated{op(Arith::Add, Of.Pointer->getType(), *P, *Bytes, src(E)),
                      InBounds{*P, *Bytes}};
  }
  std::optional<Operand> lowerCounted(const Expr *E, const Names &N) {
    const auto *DRE = dyn_cast<DeclRefExpr>(E->IgnoreParenImpCasts());
    const std::optional<Operand> P = DRE ? lowerPure(DRE, N) : std::nullopt;
    const auto *CAT =
        P ? DRE->getType()->getAs<CountAttributedType>() : nullptr;
    if (!CAT)
      return P;
    const Expr *CountE = CAT->getCountExpr();
    const std::optional<Operand> Count = lowerPure(CountE, N);
    if (!Count)
      return std::nullopt;
    Operand Bytes =
        convert(*Count, CountE->getType(), Ctx.getSizeType(), src(E));
    return narrow(*P, Bytes, src(E));
  }

  /// P where E is '_Terminated(P)'.
  static const Expr *terminatedName(const Expr *E) {
    const auto *CE = dyn_cast<CallExpr>(E->IgnoreParenImpCasts());
    return CE && CE->getBuiltinCallee() == Builtin::BI__builtin_safec_terminated
               ? CE->getArg(0)
               : nullptr;
  }

  /// One conjunct of a contract as written, and what it says.
  struct Conjunct {
    Cond Fact;
    const Expr *Atom;
  };

  /// Conds split at each '&&', one condition for each conjunct: an integer
  /// comparison as itself, any other conjunct as its truth. A conjunct the
  /// core does not express is, for a check, a havoc value that is not 0, and
  /// is left out of an assume. Each holds where the conjunction does, and
  /// together they imply it. A '_Writes' states no condition: a call's row
  /// reads it, and Sema checks the function's stores against it.
  llvm::SmallVector<Conjunct, 4> conjuncts(llvm::ArrayRef<const Expr *> Conds,
                                           const Names &N, Polarity P) {
    llvm::SmallVector<Conjunct, 4> All;
    for (const Expr *A : atomsOf(Conds)) {
      const auto *Row = dyn_cast<CallExpr>(A->IgnoreParenImpCasts());
      if (Row &&
          (Row->getBuiltinCallee() == Builtin::BI__builtin_safec_writes ||
           Row->getBuiltinCallee() == Builtin::BI__builtin_safec_writes_zero))
        continue;
      if (const Expr *Named = terminatedName(A)) {
        if (std::optional<Terminated> V = lowerTerminated(Named, N))
          All.push_back({std::move(*V), A});
        else if (P == Polarity::Check)
          All.push_back({Terminated{uncomputed(Named->getType(), src(A))}, A});
        continue;
      }
      if (const std::optional<safec::CRange> R = safec::comparedRange(A)) {
        std::optional<ElementSpan> Of = lowerElements(R->Of, N);
        std::optional<Operand> Bound =
            Of ? lowerExact(R->Bound, N) : std::nullopt;
        if (Bound)
          All.push_back(
              {Segment{std::move(*Of), std::get<Cmp>(*opKind(R->Kind)), *Bound},
               A});
        else if (P == Polarity::Check)
          All.push_back({Compare{Cmp::Ne, Ctx.IntTy, havoc(Ctx.IntTy, src(A)),
                                 constant(Ctx.IntTy, 0)},
                         A});
        continue;
      }
      const auto *BO = dyn_cast<BinaryOperator>(A);
      if (BO && BO->getOpcode() == BO_LOr && N.Result) {
        const llvm::SmallVector<const Expr *, 4> Said = atomsOf({BO->getRHS()});
        llvm::SmallVector<Conjunct, 4> Then;
        const Compare NonZero{Cmp::Ne, Ctx.IntTy, *N.Result,
                              Ctx.MakeIntValue(0, Ctx.IntTy)};
        for (const Expr *One : Said) {
          if (const Expr *Named = terminatedName(One)) {
            if (std::optional<Terminated> V = lowerTerminated(Named, N))
              Then.push_back(
                  {When{NonZero, std::move(*V)}, Said.size() == 1 ? A : One});
          } else if (std::optional<Compare> C = lowerComparison(One, N)) {
            Then.push_back({When{NonZero, std::move(*C)}, One});
          }
        }
        if (Then.size() == Said.size() || P == Polarity::Assume) {
          All.append(Then.begin(), Then.end());
          continue;
        }
      }
      if (std::optional<Compare> C = lowerComparison(A, N)) {
        All.push_back({std::move(*C), A});
        continue;
      }
      if (std::optional<Operand> V = lowerPure(A, N))
        All.push_back(
            {Compare{Cmp::Ne, Ctx.IntTy, truth(*V, A->getType(), src(A)),
                     constant(Ctx.IntTy, 0)},
             A});
      else if (P == Polarity::Check)
        All.push_back({Compare{Cmp::Ne, Ctx.IntTy, havoc(Ctx.IntTy, src(A)),
                               constant(Ctx.IntTy, 0)},
                       A});
    }
    return All;
  }

  /// The elements a contract writes as R.
  std::optional<ElementSpan> lowerElements(const safec::ElementRange &R,
                                           const Names &N) {
    const auto *ME = dyn_cast<MemberExpr>(R.Array);
    const auto *FD = ME ? dyn_cast<FieldDecl>(ME->getMemberDecl()) : nullptr;
    if (!FD || !ME->isArrow())
      return std::nullopt;
    const std::optional<Operand> P =
        N.Locals ? pureAddress(ME->getBase(), /*Arrow=*/true, N)
                 : lowerPure(ME->getBase(), N);
    const std::optional<Operand> Lo = P ? lowerExact(R.Lo, N) : std::nullopt;
    const std::optional<Operand> Hi = Lo ? lowerExact(R.Hi, N) : std::nullopt;
    if (!Hi)
      return std::nullopt;
    return ElementSpan{FD->getCanonicalDecl(), fieldAddress(*P, FD, src(R.At)),
                       *Lo, *Hi};
  }

  /// E where it compares integers, as mathematical integers.
  std::optional<Compare> lowerComparison(const Expr *E, const Names &N) {
    const auto *BO = dyn_cast<BinaryOperator>(E->IgnoreParens());
    if (!BO || !BO->isComparisonOp() || !opKind(BO->getOpcode()) ||
        !BO->getLHS()->getType()->isIntegralOrEnumerationType() ||
        !BO->getRHS()->getType()->isIntegralOrEnumerationType())
      return std::nullopt;
    std::optional<Operand> L = lowerExact(BO->getLHS(), N);
    std::optional<Operand> R = L ? lowerExact(BO->getRHS(), N) : std::nullopt;
    if (!L || !R)
      return std::nullopt;
    return Compare{std::get<Cmp>(*opKind(BO->getOpcode())), Ctx.Int128Ty, *L,
                   *R};
  }

  /// A side of a contract's comparison as a mathematical integer
  /// (static-bounds.md, Contracts): its implicit conversions are ignored, and
  /// its sums, of 64-bit values whose factors add up to at most 2^32, do not
  /// wrap in 128 bits. Constants are read as the contract reader and the type's
  /// identity read them: '0u - 1' is -1.
  std::optional<Operand> lowerExact(const Expr *E, const Names &N) {
    E = E->IgnoreParens();
    if (const auto *ICE = dyn_cast<ImplicitCastExpr>(E);
        ICE && ICE->getCastKind() == CK_IntegralCast)
      return lowerExact(ICE->getSubExpr(), N);
    const auto *UO = dyn_cast<UnaryOperator>(E);
    if (UO && UO->getOpcode() == UO_Plus)
      return lowerExact(UO->getSubExpr(), N);
    if (UO && UO->getOpcode() == UO_Minus) {
      std::optional<Operand> V = lowerExact(UO->getSubExpr(), N);
      return V ? exactOp(Arith::Sub, constant(Ctx.Int128Ty, 0), *V, src(E))
               : std::nullopt;
    }
    const auto *BO = dyn_cast<BinaryOperator>(E);
    if (!BO || !(BO->isAdditiveOp() || BO->getOpcode() == BO_Mul))
      return lowerPure(E, N);
    std::optional<Operand> L = lowerExact(BO->getLHS(), N);
    std::optional<Operand> R = L ? lowerExact(BO->getRHS(), N) : std::nullopt;
    if (!L || !R)
      return std::nullopt;
    return exactOp(std::get<Arith>(*opKind(BO->getOpcode())), *L, *R, src(E));
  }
  /// L K R as mathematical integers, for a sum, a difference or a product: a
  /// constant if both are; none if it does not fit 128 bits. 'n * -2' is
  /// '0 - n * 2', as facts have positive factors.
  std::optional<Operand> exactOp(Arith K, const Operand &L, const Operand &R,
                                 Source Src) {
    const auto *A = std::get_if<llvm::APSInt>(&L);
    const auto *B = std::get_if<llvm::APSInt>(&R);
    if (K == Arith::Mul && (A ? A : B) && (A ? *A : *B) == 1)
      return A ? R : L;
    if (K == Arith::Mul && !A != !B)
      if (const llvm::APSInt &By = A ? *A : *B;
          By.isNegative() && By.getSignificantBits() < 128)
        return exactOp(
            Arith::Sub, constant(Ctx.Int128Ty, 0),
            *exactOp(K, A ? R : L,
                     Operand(llvm::APSInt(-By.extOrTrunc(128), false)), Src),
            Src);
    if (!A || !B)
      return op(K, Ctx.Int128Ty, L, R, Src);
    const llvm::APInt X = A->extOrTrunc(128), Y = B->extOrTrunc(128);
    bool Overflows = false;
    llvm::APInt V = K == Arith::Mul   ? X.smul_ov(Y, Overflows)
                    : K == Arith::Add ? X.sadd_ov(Y, Overflows)
                                      : X.ssub_ov(Y, Overflows);
    if (Overflows)
      return std::nullopt;
    return Operand(llvm::APSInt(std::move(V), false));
  }

  /// A contract condition's value, with its names as N gives them; none if
  /// the core does not express it.
  std::optional<Operand> lowerPure(const Expr *E, const Names &N) {
    E = E->IgnoreParens();
    if (std::optional<llvm::APSInt> K = E->getIntegerConstantExpr(Ctx))
      return Operand(*K);
    if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(E)) {
      if (N.Element && eachLeaf(ASE) == N.Element->Field)
        return N.Element->Value;
      return std::nullopt;
    }
    if (const auto *ICE = dyn_cast<ImplicitCastExpr>(E)) {
      switch (ICE->getCastKind()) {
      case CK_LValueToRValue:
      case CK_NoOp:
        return lowerPure(ICE->getSubExpr(), N);
      case CK_IntegralCast:
        if (auto V = lowerPure(ICE->getSubExpr(), N))
          return convert(*V, ICE->getSubExpr()->getType(), E->getType(),
                         src(E));
        return std::nullopt;
      default:
        return std::nullopt;
      }
    }
    if (const auto *DRE = dyn_cast<DeclRefExpr>(E)) {
      const ValueDecl *VD = DRE->getDecl();
      if (const auto *ECD = dyn_cast<EnumConstantDecl>(VD))
        return Operand(llvm::APSInt(ECD->getInitVal()));
      if (const auto *P = dyn_cast<ParmVarDecl>(VD); P && !N.Locals) {
        unsigned I = P->getFunctionScopeIndex();
        if (I < N.Params.size())
          return N.Params[I];
        return std::nullopt;
      }
      if (const auto *V = dyn_cast<VarDecl>(VD);
          V && V->isImplicit() && V->getIdentifier() &&
          V->getName() == "__safec_return")
        return N.Result;
      if (const auto *FD = dyn_cast<FieldDecl>(VD); FD && N.Object) {
        if (FD->isBitField())
          return std::nullopt;
        return load(FD->getType(), fieldAddress(*N.Object, FD, src(E)), src(E));
      }
      if (const auto *V = dyn_cast<VarDecl>(VD); V && N.Locals) {
        return load(V->getType(), addressOfDecl(V), src(E));
      }
      return std::nullopt;
    }
    if (const auto *ME = dyn_cast<MemberExpr>(E);
        ME && ME->isArrow() && !N.Locals) {
      const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
      std::optional<Operand> P =
          FD ? lowerPure(ME->getBase(), N) : std::nullopt;
      if (!P || FD->isBitField())
        return std::nullopt;
      if (safeCIsInvariantValueField(Ctx, FD))
        assumeInvariantAt(*P, FD);
      return load(ME->getType(), fieldAddress(*P, FD, src(E)), src(E));
    }
    if (const auto *UO = dyn_cast<UnaryOperator>(E);
        UO && UO->getOpcode() == UO_Deref && !N.Locals) {
      std::optional<Operand> P = lowerPure(UO->getSubExpr(), N);
      return P ? std::optional(load(E->getType(), *P, src(E))) : std::nullopt;
    }
    if (const auto *ME = dyn_cast<MemberExpr>(E); ME && N.Locals) {
      const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
      if (!FD || FD->isBitField())
        return std::nullopt;
      std::optional<Operand> Base =
          pureAddress(ME->getBase(), ME->isArrow(), N);
      if (!Base)
        return std::nullopt;
      QualType FT = ME->getType();
      return load(FT, fieldAddress(*Base, FD, src(E)), src(E));
    }
    if (const auto *UO = dyn_cast<UnaryOperator>(E)) {
      std::optional<Operand> V = lowerPure(UO->getSubExpr(), N);
      if (!V)
        return std::nullopt;
      QualType T = E->getType();
      switch (UO->getOpcode()) {
      case UO_Plus:
        return V;
      case UO_Minus:
        return op(Arith::Sub, T, constant(T, 0), *V, src(E));
      case UO_Not:
        return op(Arith::Xor, T, *V, constant(T, -1), src(E));
      case UO_LNot:
        return op(Cmp::Eq, UO->getSubExpr()->getType(), *V,
                  constant(UO->getSubExpr()->getType(), 0), src(E));
      default:
        return std::nullopt;
      }
    }
    if (const auto *BO = dyn_cast<BinaryOperator>(E)) {
      if (BO->getType()->isPointerType() ||
          BO->getLHS()->getType()->isPointerType() ||
          BO->getRHS()->getType()->isPointerType())
        return std::nullopt;
      std::optional<Operand> L = lowerPure(BO->getLHS(), N);
      std::optional<Operand> R = L ? lowerPure(BO->getRHS(), N) : std::nullopt;
      if (!L || !R)
        return std::nullopt;
      QualType T = BO->getType(), OT = BO->getLHS()->getType();
      if (BO->isLogicalOp())
        return op(BO->getOpcode() == BO_LAnd ? Arith::And : Arith::Or,
                  Ctx.IntTy, truth(*L, OT, src(E)),
                  truth(*R, BO->getRHS()->getType(), src(E)), src(E));
      if (std::optional<std::variant<Arith, Cmp>> K = opKind(BO->getOpcode()))
        return op(*K, BO->isComparisonOp() ? OT : T, *L, *R, src(E));
      return std::nullopt;
    }
    return std::nullopt;
  }

  std::optional<Operand> pureAddress(const Expr *E, bool Arrow,
                                     const Names &N) {
    E = E->IgnoreParenImpCasts();
    if (Arrow) {
      const auto *DRE = dyn_cast<DeclRefExpr>(E);
      const auto *V = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
      if (!V)
        return std::nullopt;
      return load(V->getType(), addressOfDecl(V), src(E));
    }
    if (const auto *DRE = dyn_cast<DeclRefExpr>(E))
      if (const auto *V = dyn_cast<VarDecl>(DRE->getDecl()))
        return addressOfDecl(V);
    if (const auto *ME = dyn_cast<MemberExpr>(E)) {
      const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
      std::optional<Operand> Base =
          FD ? pureAddress(ME->getBase(), ME->isArrow(), N) : std::nullopt;
      if (!Base)
        return std::nullopt;
      return fieldAddress(*Base, FD, src(E));
    }
    return std::nullopt;
  }

  static std::optional<std::variant<Arith, Cmp>> opKind(BinaryOperatorKind K) {
    switch (K) {
    case BO_Add:
    case BO_AddAssign:
      return Arith::Add;
    case BO_Sub:
    case BO_SubAssign:
      return Arith::Sub;
    case BO_Mul:
    case BO_MulAssign:
      return Arith::Mul;
    case BO_Div:
    case BO_DivAssign:
      return Arith::Div;
    case BO_Rem:
    case BO_RemAssign:
      return Arith::Rem;
    case BO_Shl:
    case BO_ShlAssign:
      return Arith::Shl;
    case BO_Shr:
    case BO_ShrAssign:
      return Arith::Shr;
    case BO_And:
    case BO_AndAssign:
      return Arith::And;
    case BO_Or:
    case BO_OrAssign:
      return Arith::Or;
    case BO_Xor:
    case BO_XorAssign:
      return Arith::Xor;
    case BO_LT:
      return Cmp::Lt;
    case BO_LE:
      return Cmp::Le;
    case BO_GT:
      return Cmp::Gt;
    case BO_GE:
      return Cmp::Ge;
    case BO_EQ:
      return Cmp::Eq;
    case BO_NE:
      return Cmp::Ne;
    default:
      return std::nullopt;
    }
  }

  Operand lowerBinary(const BinaryOperator *BO) {
    const Expr *L = BO->getLHS(), *R = BO->getRHS();
    QualType T = BO->getType();
    BinaryOperatorKind K = BO->getOpcode();
    if (K == BO_Comma) {
      lower(L);
      return lower(R);
    }
    if (BO->isLogicalOp()) {
      if (!ExprSlots.count(BO)) {
        if (L->HasSideEffects(Ctx) || R->HasSideEffects(Ctx))
          return unknown(BO, {L, R});
        Operand LV = lower(L);
        Operand RV = lower(R);
        Operand LT = truth(LV, L->getType(), src(BO));
        Operand RT = truth(RV, R->getType(), src(BO));
        return op(K == BO_LAnd ? Arith::And : Arith::Or, Ctx.IntTy, LT, RT,
                  src(BO));
      }
      return load(Ctx.IntTy, slotAddr(ExprSlots.lookup(BO), src(BO)), src(BO));
    }
    if (K == BO_Assign)
      return lowerAssign(BO);
    if (const auto *CAO = dyn_cast<CompoundAssignOperator>(BO))
      return lowerCompoundAssign(CAO);
    if (L->getType()->isRealFloatingType() ||
        R->getType()->isRealFloatingType()) {
      lower(L);
      lower(R);
      return havoc(T, src(BO));
    }
    std::optional<std::variant<Arith, Cmp>> OK = opKind(K);
    if (!OK ||
        !(L->getType()->isIntegralOrEnumerationType() ||
          L->getType()->isPointerType()) ||
        !(R->getType()->isIntegralOrEnumerationType() ||
          R->getType()->isPointerType()))
      return unknown(BO, {L, R});
    Operand LV = lower(L), RV = lower(R);
    if ((K == BO_Add || K == BO_Sub) && T->isPointerType()) {
      bool LeftPtr = L->getType()->isPointerType();
      if (Ctx.getAsVariableArrayType(T->getPointeeType()))
        return unknown(BO, {L, R});
      Operand V = pointerStep(LeftPtr ? LV : RV, T, LeftPtr ? RV : LV,
                              LeftPtr ? R->getType() : L->getType(),
                              K == BO_Sub, src(BO));
      emitArithChecks(BO, LeftPtr ? LV : RV, LeftPtr ? L : R, LeftPtr ? RV : LV,
                      LeftPtr ? R->getType() : L->getType(), V);
      return V;
    }
    if (K == BO_Sub && L->getType()->isPointerType() &&
        R->getType()->isPointerType()) {
      Operand D = op(Arith::Sub, T, LV, RV, src(BO));
      return op(Arith::Div, T, D,
                convert(pointeeSize(L->getType(), src(BO)), Ctx.getSizeType(),
                        T, src(BO)),
                src(BO));
    }
    if (std::holds_alternative<Cmp>(*OK))
      return op(*OK, L->getType(), LV, RV, src(BO));
    return op(*OK, T, LV, RV, src(BO));
  }

  /// The checks on P stepped by Step, of type StepT, to New: a terminated
  /// pointer's terminator, and an __indexable pointer's step.
  void emitArithChecks(const BinaryOperator *BO, Operand P, const Expr *PE,
                       Operand Step, QualType StepT, Operand New) {
    if (BO->getType()->isIntegerType())
      return;
    if (PE->getType()->isValueTerminatedType())
      checkTerminatedStep(P, PE->getType(), BO);
    else if (PE->getType()->isIndexablePointerType())
      checkIndexableStep(
          BO, BO->getOpcode() == BO_Sub || BO->getOpcode() == BO_SubAssign,
          PE->getType(), Step, StepT, New);
  }

  /// The checks on E, which steps an __indexable pointer of type PtrT by Step,
  /// of type StepT, to New: it does not go below its start, nor so far past its
  /// end that its bytes wrap around to there.
  void checkIndexableStep(const Expr *E, bool Down, QualType PtrT, Operand Step,
                          QualType StepT, Operand New) {
    check(Compare{Down ? Cmp::Le : Cmp::Ge, StepT, Step, constant(StepT, 0)},
          CheckKind::IndexableArith, E);
    const QualType Element = PtrT->getPointeeType();
    const uint64_t Most =
        Element->isVoidType() ? SafeCLargestObjectBytes
        : Element->isConstantSizeType()
            ? SafeCLargestObjectBytes /
                  std::max<uint64_t>(
                      Ctx.getTypeSizeInChars(Element).getQuantity(), 1)
            : 0;
    if (llvm::APSInt::getMaxValue(Ctx.getIntWidth(StepT),
                                  StepT->isUnsignedIntegerOrEnumerationType())
            .ugt(Most))
      check(Compare{Down ? Cmp::Ge : Cmp::Le, StepT, Step,
                    constant(StepT, Down ? -int64_t(Most) : int64_t(Most))},
            CheckKind::IndexableArith, E);
    check(NotBelow{New}, CheckKind::IndexableArith, E);
  }

  Operand lowerAssign(const BinaryOperator *BO) {
    const Expr *L = BO->getLHS(), *R = BO->getRHS();
    QualType T = L->getType();
    if (T->isAtomicType() || L->refersToBitField()) {
      Operand V = unknown(BO, {L, R});
      emitWriteChecks(BO, L);
      return V;
    }
    Operand A = lower(L);
    Operand V = lower(R);
    emitTerminatedAssign(BO, L);
    assumeInvariantBeforeWrite(L);
    if (Unsequenced.Stores.count(BO) && isRecord(T)) {
      emit(Call{newReg(src(BO)), Unknown{src(BO)}, {V}});
      storeHavoc(A, T, src(BO));
    } else if (Unsequenced.Stores.count(BO))
      emit(Store{T.getUnqualifiedType(), A, unsequencedValue(BO, T, V),
                 writtenWithin(L)});
    else if (isRecord(T))
      copyLeaves(A, V, T, BO, writtenWithin(L));
    else
      emit(Store{T.getUnqualifiedType(), A, V, writtenWithin(L)});
    emitWriteChecks(BO, L, storedBy(BO, V));
    return isRecord(T) ? A : V;
  }

  void emitTerminatedAssign(const BinaryOperator *BO, const Expr *L) {
    const Expr *LS = L->IgnoreParenCasts();
    const Expr *PtrE = nullptr;
    if (const auto *U = dyn_cast<UnaryOperator>(LS);
        U && U->getOpcode() == UO_Deref)
      PtrE = U->getSubExpr();
    else if (const auto *A = dyn_cast<ArraySubscriptExpr>(LS))
      PtrE = A->getBase();
    if (PtrE && PtrE->getType()->getAs<ValueTerminatedType>())
      checkUnexpressed(CheckKind::TermAssign, BO);
  }

  Operand lowerCompoundAssign(const CompoundAssignOperator *CAO) {
    const Expr *L = CAO->getLHS(), *R = CAO->getRHS();
    QualType T = L->getType();
    std::optional<std::variant<Arith, Cmp>> OK = opKind(CAO->getOpcode());
    bool Ptr = T->isPointerType();
    if ((T->isRealFloatingType() || R->getType()->isRealFloatingType()) &&
        !T.isVolatileQualified() && !T->isAtomicType() &&
        !L->refersToBitField()) {
      Operand A = lower(L);
      QualType UT = T.getUnqualifiedType();
      load(UT, A, src(CAO));
      lower(R);
      Operand New = havoc(UT, src(CAO));
      emit(Store{UT, A, New, writtenWithin(L)});
      emitWriteChecks(CAO, L);
      return New;
    }
    if (CAO->containsErrors() || T->isAtomicType() || L->refersToBitField() ||
        !OK || !(T->isIntegralOrEnumerationType() || Ptr) ||
        !R->getType()->isIntegralOrEnumerationType() ||
        (Ptr && Ctx.getAsVariableArrayType(T->getPointeeType()))) {
      Operand V = unknown(CAO, {L, R});
      emitWriteChecks(CAO, L);
      return V;
    }
    Operand A = lower(L);
    assumeInvariantBeforeWrite(L);
    QualType UT = T.getUnqualifiedType();
    Operand Old = load(T, A, src(CAO));
    Operand RV = lower(R);
    Operand New;
    if (Ptr) {
      New = pointerStep(Old, T, RV, R->getType(),
                        CAO->getOpcode() == BO_SubAssign, src(CAO));
      emitArithChecks(CAO, Old, L, RV, R->getType(), New);
    } else {
      QualType CT = CAO->getComputationLHSType();
      QualType RT = CAO->getComputationResultType();
      Operand LC = convert(Old, T, CT, src(CAO));
      New = convert(op(*OK, RT, LC, RV, src(CAO)), RT, T, src(CAO));
    }
    emitTerminatedAssign(CAO, L);
    emit(Store{UT, A,
               Unsequenced.Stores.count(CAO) ? unsequencedValue(CAO, T, New)
                                             : New,
               writtenWithin(L)});
    emitWriteChecks(CAO, L, storedBy(CAO, New));
    return New;
  }

  Operand lowerSubscript(const ArraySubscriptExpr *ASE) {
    const Expr *Base = ASE->getBase(), *Idx = ASE->getIdx();
    Operand P = lower(Base);
    Operand I = lower(Idx);
    QualType ET = ASE->getType();
    Operand Count =
        convert(I, Idx->getType(), Ctx.getPointerDiffType(), src(ASE));
    Operand Bytes = op(Arith::Mul, Ctx.getPointerDiffType(), Count,
                       byteSize(ET, src(ASE)), src(ASE));
    Operand A = op(Arith::Add, Base->getType(), P, Bytes, src(ASE));
    if (const MemberExpr *Array = invariantArray(ASE))
      F.Regs[std::get<Reg>(A).Id].Element =
          ElementOf{cast<FieldDecl>(Array->getMemberDecl())->getCanonicalDecl(),
                    lower(Array), Count};
    if (Base->getType()->isPointerTypeWithBounds()) {
      const auto *Parent =
          dyn_cast_or_null<UnaryOperator>(PM.getParentIgnoreParens(ASE));
      if (!(Parent && Parent->getOpcode() == UO_AddrOf && !ET->isArrayType()))
        check(InBounds{A, byteSize(ET, src(ASE))}, CheckKind::Subscript, ASE);
    }
    return A;
  }

  Operand lowerMember(const MemberExpr *ME) {
    const Expr *Base = ME->getBase();
    const ValueDecl *FD = ME->getMemberDecl();
    if (!isa<FieldDecl, IndirectFieldDecl>(FD) ||
        (!ME->isArrow() && !Base->isGLValue()))
      return unknown(ME, {Base});
    Operand P = lower(Base);
    if (ME->isArrow() && safeCIsWidePointer(Base->getType()))
      check(InBounds{P, checkedPointeeSize(Base->getType())}, CheckKind::Member,
            ME);
    return fieldAddress(P, FD, src(ME));
  }

  /// The variable whose storage L is in, through '.' fields and subscripts
  /// of arrays.
  static const VarDecl *placeRoot(const Expr *L) {
    while (true) {
      L = L->IgnoreParenImpCasts();
      if (const auto *OVE = dyn_cast<OpaqueValueExpr>(L);
          OVE && OVE->getSourceExpr())
        L = OVE->getSourceExpr();
      else if (const auto *ME = dyn_cast<MemberExpr>(L); ME && !ME->isArrow())
        L = ME->getBase();
      else if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(L);
               ASE &&
               ASE->getBase()->IgnoreParenImpCasts()->getType()->isArrayType())
        L = ASE->getBase();
      else
        break;
    }
    const auto *DRE = dyn_cast<DeclRefExpr>(L);
    return DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
  }
  /// The field whose storage L is: its last field, or, when a union is on
  /// the chain of members and array elements from the object L is in, the
  /// outermost such union's place. None when L is not a field access or that
  /// union is reached through a pointer.
  static const FieldDecl *placeField(const Expr *L) {
    const FieldDecl *Place = nullptr;
    bool InUnion = false;
    while (true) {
      L = L->IgnoreParens();
      if (const auto *OVE = dyn_cast<OpaqueValueExpr>(L);
          OVE && OVE->getSourceExpr()) {
        L = OVE->getSourceExpr();
        continue;
      }
      if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(L);
          ASE && (Place || InUnion) &&
          ASE->getBase()->IgnoreParenImpCasts()->getType()->isArrayType()) {
        L = ASE->getBase()->IgnoreParenImpCasts();
        continue;
      }
      const auto *ME = dyn_cast<MemberExpr>(L);
      const auto *FD = ME ? dyn_cast<FieldDecl>(ME->getMemberDecl()) : nullptr;
      if (!FD)
        return InUnion ? nullptr : Place;
      if (FD->getParent()->isUnion()) {
        InUnion = true;
        Place = nullptr;
      } else if (!Place) {
        InUnion = false;
        Place = FD;
      }
      if (ME->isArrow())
        return InUnion ? nullptr : Place;
      L = ME->getBase();
    }
  }
  /// An object of type T holds an object of record R: T is R, an array of
  /// it, or a record with a field that holds one.
  bool holds(QualType T, const RecordDecl *R) const {
    const RecordDecl *RD = Ctx.getBaseElementType(T)->getAsRecordDecl();
    if (!RD)
      return false;
    if (RD->getCanonicalDecl() == R->getCanonicalDecl())
      return true;
    return llvm::any_of(RD->fields(), [&](const FieldDecl *FD) {
      return holds(FD->getType(), R);
    });
  }
  /// VD is a non-volatile local of this function, its address taken or not.
  bool isLocalVar(const VarDecl *VD) const {
    return VD && VD->hasLocalStorage() &&
           !VD->getType().isVolatileQualified() && !VD->hasAttr<BlocksAttr>() &&
           VD->getDeclContext() == dyn_cast<DeclContext>(F.D);
  }
  /// ME is a field that its struct's _Invariant holds of: no volatile or
  /// atomic one. A struct with an _Invariant is in no union.
  static bool satisfiesInvariant(const MemberExpr *ME) {
    const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
    return FD && !ME->getType().isVolatileQualified() &&
           !FD->getType()->isAtomicType();
  }

  /// Before L, a field of a struct with an _Invariant that names it, is
  /// written, the struct satisfies the invariant.
  void assumeInvariantBeforeWrite(const Expr *L) {
    if (const MemberExpr *AME = invariantArray(L)) {
      Operand Old = load(L->getType(), lower(L), src(L));
      assumeElementInvariant(cast<FieldDecl>(AME->getMemberDecl()), Old);
      return;
    }
    const auto *ME = dyn_cast<MemberExpr>(L->IgnoreParens());
    const auto *FD = ME ? dyn_cast<FieldDecl>(ME->getMemberDecl()) : nullptr;
    if (FD && safeCIsInvariantValueField(Ctx, FD))
      assumeInvariantAt(lower(ME->getBase()), FD);
  }

  /// Where the function's _Writes lists elements of the array To, those E may
  /// change, at the indexes from the first of Changed to the second, are among
  /// them. Never proven where either is not known.
  void checkWrites(const Expr *E, const safec::ParamField &To,
                   const std::optional<std::pair<Operand, Operand>> &Changed) {
    for (const ListedElements &Listed : MayWrite) {
      if (!(To == Listed.Array))
        continue;
      if (!Changed || !Listed.Of) {
        check(Compare{Cmp::Ne, Ctx.IntTy, havoc(Ctx.IntTy, src(E)),
                      constant(Ctx.IntTy, 0)},
              CheckKind::Writes, E, Listed.At);
        continue;
      }
      check(Compare{Cmp::Le, Ctx.Int128Ty, Listed.Of->Lo, Changed->first},
            CheckKind::Writes, E, Listed.At);
      check(Compare{Cmp::Le, Ctx.Int128Ty, Changed->second, Listed.Of->Hi},
            CheckKind::Writes, E, Listed.At);
    }
  }

  /// The elements that the _Writes of CE's callee lists are among those that
  /// this function's lists.
  void checkCallWrites(const CallExpr *CE, const FunctionProtoType *FPT,
                       llvm::ArrayRef<Operand> Args) {
    for (const safec::ElementRange &R :
         safec::readFnContracts(Ctx, FPT).WritesRanges) {
      const safec::ParamField Of = *safec::elementOfParam(R.At);
      const unsigned I = Of.Param->getFunctionScopeIndex();
      const auto *DRE =
          I < CE->getNumArgs()
              ? dyn_cast<DeclRefExpr>(safeCAsWritten(CE->getArg(I)))
              : nullptr;
      const auto *P = DRE ? dyn_cast<ParmVarDecl>(DRE->getDecl()) : nullptr;
      if (!P)
        continue;
      const std::optional<ElementSpan> Changed = lowerElements(
          R, Names{Args, std::nullopt, std::nullopt, false, std::nullopt});
      checkWrites(CE, {P, Of.Field},
                  Changed ? std::optional(std::pair(Changed->Lo, Changed->Hi))
                          : std::nullopt);
    }
  }

  /// The element Value of FD satisfies the _Invariant atoms over 'FD[]'.
  void assumeElementInvariant(const FieldDecl *FD, Operand Value) {
    for (Conjunct &C : conjuncts(atomsNaming(FD, true),
                                 Names{{},
                                       std::nullopt,
                                       std::nullopt,
                                       false,
                                       ElementValue{FD, Value}},
                                 Polarity::Assume))
      emit(Assume{std::move(C.Fact), AssumeSource::StructInvariant});
  }

  /// _Take as CodeGen emits it: the pointer is loaded, with its bounds when
  /// it carries them, and null is stored in its place. The counts of a place
  /// that may not be null are set to 0; those of one that may be null stay.
  /// When an _Invariant names a count that is set, the struct satisfies it
  /// before, and its atoms over the first such count are checked after.
  Operand lowerTake(const CallExpr *CE) {
    const Expr *Taken = CE->getArg(0);
    Operand A = lower(Taken);
    const auto *ME = dyn_cast<MemberExpr>(Taken->IgnoreParens());
    const auto *CAT =
        ME ? Taken->getType()->getAs<CountAttributedType>() : nullptr;
    llvm::SmallVector<const FieldDecl *, 2> Counts;
    if (CAT && !CAT->isOrNull())
      for (const TypeCoupledDeclRefInfo &I : CAT->dependent_decls())
        if (const auto *Count = dyn_cast<FieldDecl>(I.getDecl()))
          Counts.push_back(Count);
    const FieldDecl *const *Named =
        llvm::find_if(Counts, [&](const FieldDecl *C) {
          return safeCIsInvariantValueField(Ctx, C);
        });
    std::optional<Operand> Object;
    if (ME)
      Object = lower(ME->getBase());
    if (Named != Counts.end())
      assumeInvariantAt(*Object, *Named);
    QualType PT = Taken->getType().getUnqualifiedType();
    Operand V = load(Taken->getType(), A, src(CE));
    if (ME)
      assumeFieldPointer(V, Taken->getType(), ME);
    if (const auto *Counted = Taken->getType()->getAs<CountAttributedType>()) {
      const Expr *N = Counted->getCountExpr();
      const auto *DRE = dyn_cast<DeclRefExpr>(N->IgnoreParenImpCasts());
      const auto *Count =
          DRE && ME ? dyn_cast<FieldDecl>(DRE->getDecl()) : nullptr;
      Operand Lowered =
          Count ? convert(load(Count->getType(),
                               fieldAddress(*Object, Count, src(CE)), src(CE)),
                          Count->getType(), N->getType(), src(CE))
                : lower(N);
      V = withCount(V, std::move(Lowered), N,
                    Counted->isCountInBytes() ? sizeConstant(1)
                                              : pointeeSize(PT, src(CE)),
                    Counted->isOrNull(), 0, CE);
    }
    emit(Store{PT, A, constant(PT, 0), writtenWithin(Taken)});
    for (const FieldDecl *Count : Counts) {
      QualType CT = Count->getType().getUnqualifiedType();
      emit(Store{CT, fieldAddress(*Object, Count, src(CE)), constant(CT, 0),
                 writtenWithin(Taken)});
    }
    if (Named != Counts.end())
      for (Conjunct &C :
           conjuncts(atomsNaming(*Named, false),
                     Names{{}, std::nullopt, *Object, false, std::nullopt},
                     Polarity::Check))
        check(std::move(C.Fact), CheckKind::InvWrite, CE, C.Atom);
    return V;
  }

  /// The struct at Object, FD's parent, satisfies its _Invariant, unless a
  /// row of writes to one of its type is not done: Object may be that one.
  void assumeInvariantAt(Operand Object, const FieldDecl *FD) {
    const RecordDecl *RD = FD->getParent()->getDefinition();
    if (!RD || !RD->hasAttr<SafeCInvariantAttr>() ||
        (OpenRow && OpenRow->Struct == RD))
      return;
    llvm::SmallVector<const Expr *, 2> Conds;
    for (const auto *At : RD->specific_attrs<SafeCInvariantAttr>())
      Conds.push_back(At->getCond());
    for (Conjunct &C :
         conjuncts(Conds, Names{{}, std::nullopt, Object, false, std::nullopt},
                   Polarity::Assume))
      emit(Assume{std::move(C.Fact), AssumeSource::StructInvariant});
  }

  /// The arguments of a builtin that CodeGen evaluates, or not, when none has
  /// a side effect: what follows knows nothing from them.
  void lowerMaybeEvaluated(CallExpr::const_arg_range Args) {
    if (llvm::any_of(Args,
                     [&](const Expr *A) { return A->HasSideEffects(Ctx); }))
      return;
    const Reg Evaluated = newReg(src(*Args.begin()));
    emit(Havoc{Evaluated, Ctx.IntTy});
    const unsigned Evaluates = newBlock(), After = newBlock();
    F.Blocks[Cur].Term =
        CondBr{Compare{Cmp::Ne, Ctx.IntTy, Evaluated, constant(Ctx.IntTy, 0)},
               Evaluates, After};
    Cur = Evaluates;
    for (const Expr *A : Args)
      lower(A);
    F.Blocks[Cur].Term = Br{After};
    Cur = After;
  }

  Operand lowerCall(const CallExpr *CE) {
    const FunctionDecl *FD = CE->getDirectCallee();
    unsigned Builtin = FD ? FD->getBuiltinID() : 0;
    if ((Builtin == Builtin::BI__builtin_expect ||
         Builtin == Builtin::BI__builtin_expect_with_probability) &&
        CE->getNumArgs() >= 1) {
      for (const Expr *A : CE->arguments())
        lower(A);
      return lower(CE->getArg(0));
    }
    if (Builtin == Builtin::BI__builtin_safec_take && CE->getNumArgs() == 1)
      return lowerTake(CE);
    if ((Builtin == Builtin::BI__builtin_assume ||
         Builtin == Builtin::BI__assume) &&
        CE->getNumArgs() == 1 && !CE->getArg(0)->HasSideEffects(Ctx)) {
      const Expr *Given = CE->getArg(0);
      const Operand V = lower(Given);
      const unsigned Holds = newBlock();
      F.Blocks[Cur].Term = CondBr{
          Compare{Cmp::Ne, Given->getType(), V, constant(Given->getType(), 0)},
          Holds, halt()};
      Cur = Holds;
      return constant(Ctx.IntTy, 0);
    }
    if (CE->isUnevaluatedBuiltinCall(Ctx)) {
      lowerMaybeEvaluated(CE->arguments());
      return uncomputed(CE->getType(), src(CE));
    }
    llvm::SmallVector<Operand, 4> Args;
    std::optional<Operand> Pointer;
    if (!FD)
      Pointer = lower(CE->getCallee());
    const bool NamesParameter = Builtin == Builtin::BI__builtin_va_start ||
                                Builtin == Builtin::BI__builtin_c23_va_start ||
                                Builtin == Builtin::BI__builtin_ms_va_start;
    for (const Expr *A : llvm::ArrayRef(CE->getArgs(), CE->getNumArgs())
                             .take_front(NamesParameter ? 1 : ~size_t(0)))
      Args.push_back(isRecord(A->getType()) ? copyOut(A, A->getType(), lower(A))
                                            : lower(A));
    if (safeCIsCtypeCall(CE)) {
      QualType AT = CE->getArg(0)->getType();
      check(Compare{Cmp::Ge, AT, Args[0], constant(AT, -1)}, CheckKind::Ctype,
            CE);
      check(Compare{Cmp::Le, AT, Args[0], constant(AT, 255)}, CheckKind::Ctype,
            CE);
    }
    if (FD && safec::hasCheckedRestrict(FD)) {
      const FunctionDecl *First = FD->getFirstDecl();
      for (unsigned I = 0; I < Args.size() && I < First->getNumParams(); ++I)
        for (unsigned J = 0; J < Args.size(); ++J)
          if (const QualType PT = First->getParamDecl(I)->getType();
              I != J && PT->isPointerType() && PT.isRestrictQualified() &&
              CE->getArg(J)->getType()->isPointerType())
            check(Apart{Args[I], Args[J]}, CheckKind::Restrict, CE,
                  CE->getArg(I), CE->getArg(J));
    }
    const FunctionProtoType *FPT = safec::contractType(CE);
    if (FPT && !FPT->getExtraAttributeInfo().SafeCPre.empty())
      for (Conjunct &C : conjuncts(
               FPT->getExtraAttributeInfo().SafeCPre,
               Names{Args, std::nullopt, std::nullopt, false, std::nullopt},
               Polarity::Check))
        check(std::move(C.Fact), CheckKind::Pre, CE, C.Atom);
    if (FD && FD->getIdentifier() && FD->getName() == "strlen" &&
        FD->isExternC() && Args.size() == 1 && FD->getNumParams() == 1 &&
        Nullability && isNonnullType(FD->getParamDecl(0)->getType()) &&
        safec::isWrittenByLibrary(Ctx, FD)) {
      return length(Args.front(), CE);
    }
    const bool OnStack =
        Builtin == Builtin::BIalloca || Builtin == Builtin::BI_alloca ||
        Builtin == Builtin::BI__builtin_alloca ||
        Builtin == Builtin::BI__builtin_alloca_uninitialized ||
        Builtin == Builtin::BI__builtin_alloca_with_align ||
        Builtin == Builtin::BI__builtin_alloca_with_align_uninitialized;
    Reg R = newReg(src(CE));
    if (safec::threadVariable(FD))
      ThreadVariables.insert(R.Id);
    EffectRow Row = OnStack ? OnlyEffects{{}, AssumeSource::LibraryFact}
                            : effectRow(CE, FPT, Args);
    llvm::SmallVector<ArgAddress, 4> Kept = argumentsKept(CE, FPT);
    if (FD) {
      emit(Call{R, Direct{FD}, Args, std::move(Row), std::move(Kept)});
    } else {
      if (auto *Any = std::get_if<AnyEffect>(&Row))
        for (unsigned &I : Any->Except)
          ++I;
      Kept.insert(Kept.begin(), ArgAddress::Kept);
      llvm::SmallVector<Operand, 4> WithPointer{*Pointer};
      WithPointer.append(Args.begin(), Args.end());
      emit(Call{R, Indirect{CE->getCallee()->getType()}, std::move(WithPointer),
                std::move(Row), std::move(Kept)});
    }
    assumeTypeRange(R, CE->getType());
    if (OnStack)
      emit(Assume{InBounds{R, sizeConstant(0)}, AssumeSource::LibraryFact});
    if (QualType RT = CE->getCallReturnType(Ctx); Nullability)
      assumeSingle(
          R, CE->getType(),
          !libcReturnsNullable(CE, *Nullability) &&
                  (isNonnullType(RT) ||
                   (FD && unannotatedMeansNonnull(RT, FD, *Nullability)))
              ? Nullness::Nonnull
              : Nullness::MayBeNull);
    if (FPT && !FPT->getExtraAttributeInfo().SafeCPost.empty())
      for (Conjunct &C :
           conjuncts(FPT->getExtraAttributeInfo().SafeCPost,
                     Names{Args, Operand(R), std::nullopt, false, std::nullopt},
                     Polarity::Assume))
        emit(Assume{std::move(C.Fact), AssumeSource::PostAfterCall});
    if (FD)
      assumeLibraryPost(CE, FD->getCanonicalDecl(), R, Args);
    if (isRecord(CE->getType()))
      return unknownRecord(CE);
    return R;
  }

  /// The prototype CE's arguments are converted to.
  static const FunctionProtoType *prototypeOf(const CallExpr *CE,
                                              const FunctionProtoType *FPT) {
    return FPT ? FPT
               : CE->getCallee()
                     ->getType()
                     ->getPointeeOrArrayElementType()
                     ->getAs<FunctionProtoType>();
  }

  /// The effects of CE as its _Writes says, or any where it has none, but no
  /// store goes through a parameter that points to const. In an __unsafe region
  /// the type of an argument does not say what is written.
  EffectRow effectRow(const CallExpr *CE, const FunctionProtoType *FPT,
                      llvm::ArrayRef<Operand> Args) {
    const bool Unsafe = S.isInSafeCUnsafeRegion(CE->getBeginLoc());
    if (FPT && !Unsafe && !MayWrite.empty())
      checkCallWrites(CE, FPT, Args);
    const std::optional<llvm::SmallVector<safec::CallEffect, 2>> Named =
        safec::callEffects(CE, FPT, Ctx);
    if (Named && (!Unsafe || Named->empty())) {
      const FunctionDecl *FD = CE->getDirectCallee();
      OnlyEffects Row{{},
                      FD && safec::isWrittenByLibrary(Ctx, FD)
                          ? AssumeSource::LibraryFact
                          : AssumeSource::PostAfterCall};
      for (const safec::CallEffect &E : *Named) {
        if (E.Range) {
          std::optional<ElementSpan> Of =
              lowerElements(*E.Range, Names{Args, std::nullopt, std::nullopt,
                                            false, std::nullopt});
          if (!Of)
            return AnyEffect{};
          Row.Effects.push_back(
              WritesElements{Args[*E.Argument], std::move(*Of)});
          continue;
        }
        const QualType Pointee =
            safec::writtenPointee(safeCAsWritten(E.Pointer));
        const QualType T = Pointee.isNull() ? Ctx.VoidTy : Pointee;
        if (E.Argument)
          Row.Effects.push_back(WritesTarget{Args[*E.Argument], T, E.Zeros});
        else
          Row.Effects.push_back(WritesTarget{E.Pointer, T, E.Zeros});
      }
      return Row;
    }
    AnyEffect Any;
    if (const FunctionProtoType *Proto = prototypeOf(CE, FPT); Proto && !Unsafe)
      for (unsigned I = 0; I < Args.size() && I < Proto->getNumParams(); ++I)
        if (const QualType PT = Proto->getParamType(I);
            PT->isPointerType() && PT->getPointeeType().isConstQualified())
          Any.Except.push_back(I);
    return Any;
  }

  /// How CE keeps the address in each argument, from its parameters' types.
  /// An address outlives the call only in memory that can hold it: the result,
  /// what a pointer argument reaches, or a global or a pointer field, where
  /// Safe C's ownership rules refuse a borrow. No later store goes through an
  /// address a parameter took as a pointer to const.
  llvm::SmallVector<ArgAddress, 4> argumentsKept(const CallExpr *CE,
                                                 const FunctionProtoType *FPT) {
    llvm::SmallVector<ArgAddress, 4> Kept(CE->getNumArgs(), ArgAddress::Kept);
    if (S.isInSafeCUnsafeRegion(CE->getBeginLoc()))
      return Kept;
    const FunctionDecl *FD = CE->getDirectCallee();
    const FunctionProtoType *Proto = prototypeOf(CE, FPT);
    const QualType RT = CE->getType();
    const bool PlainResult = RT->isVoidType() || safec::isPlainData(Ctx, RT);
    const bool ConstResult =
        RT->isPointerType() && RT->getPointeeType().isConstQualified();
    const bool Borrows =
        safeCOwnershipChecked() && FD && PlainResult &&
        !Ctx.getSourceManager().isInSystemHeader(FD->getLocation()) &&
        llvm::all_of(CE->arguments(), [&](const Expr *A) {
          const QualType T = safeCAsWritten(A)->getType();
          return !T->isPointerType() ||
                 safec::isPlainData(Ctx, T->getPointeeType());
        });
    for (unsigned I = 0; Proto && I < Kept.size() && I < Proto->getNumParams();
         ++I) {
      const QualType PT = Proto->getParamType(I);
      if (!PT->isPointerType())
        continue;
      const bool Noescape = (FD && I < FD->getNumParams() &&
                             FD->getParamDecl(I)->hasAttr<NoEscapeAttr>()) ||
                            Proto->getExtParameterInfo(I).isNoEscape();
      if ((Noescape && (RT->isVoidType() || RT->isArithmeticType())) || Borrows)
        Kept[I] = ArgAddress::Dropped;
      else if (PT->getPointeeType().isConstQualified() &&
               (PlainResult || ConstResult))
        Kept[I] = ArgAddress::ReadOnly;
    }
    return Kept;
  }

  /// The local char array a call of snprintf writes, when its size argument
  /// is a constant from 1 to the array's size and its result is an int.
  const VarDecl *snprintfBuffer(const CallExpr *CE,
                                const FunctionDecl *FD) const {
    if (!FD->getIdentifier() || FD->getName() != "snprintf" ||
        CE->getNumArgs() < 3 ||
        !CE->getType()->isSpecificBuiltinType(BuiltinType::Int))
      return nullptr;
    const auto *DRE = dyn_cast<DeclRefExpr>(safeCAsWritten(CE->getArg(0)));
    const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
    const auto *CAT = VD && isLocalVar(VD)
                          ? Ctx.getAsConstantArrayType(VD->getType())
                          : nullptr;
    Expr::EvalResult N;
    if (!CAT || Ctx.getTypeSize(CAT->getElementType()) != Ctx.getCharWidth() ||
        !CE->getArg(1)->EvaluateAsInt(N, Ctx) || N.Val.getInt() < 1 ||
        N.Val.getInt() > Ctx.getTypeSizeInChars(CAT).getQuantity())
      return nullptr;
    return VD;
  }
  /// Every evaluated use of VD is an argument of a direct call of a C library
  /// function none of whose parameters points to a writable type that may
  /// hold a pointer: at a parameter its _Writes names, where the result holds
  /// no pointer, or converted to a terminated pointer at a parameter whose
  /// pointee is const, where the result is no pointer to plain data or an
  /// incomplete type. The function holds no variably modified type, whose size
  /// expressions no child reaches. No pointer to VD outlives such a call.
  bool onlyLibraryArgument(const VarDecl *VD) const {
    auto Names = [&](const Expr *E) {
      const auto *DRE = dyn_cast<DeclRefExpr>(safeCAsWritten(E));
      return DRE && DRE->getDecl() == VD;
    };
    auto Admitted = [&](const CallExpr *CE, unsigned K) {
      const FunctionDecl *FD = CE->getDirectCallee();
      if (!FD || K >= FD->getNumParams() || !safec::isWrittenByLibrary(Ctx, FD))
        return false;
      QualType RT = CE->getType();
      if (RT->isPointerType() &&
          (RT->getPointeeType()->isIncompleteType() ||
           safec::isPlainData(Ctx, RT->getPointeeType())))
        return false;
      for (const ParmVarDecl *Other : FD->parameters()) {
        QualType T = Other->getType();
        if (T->isPointerType() && !T->getPointeeType().isConstQualified() &&
            !safec::isPlainData(Ctx, T->getPointeeType(),
                                /*VoidIsPlain=*/false))
          return false;
      }
      const Expr *Arg = CE->getArg(K);
      const auto *TFI =
          dyn_cast<TerminatedByFromIndexableExpr>(Arg->IgnoreParenImpCasts());
      if (TFI && Names(TFI->getPointer()) && !TFI->getPointerToTerminator())
        return FD->getParamDecl(K)
            ->getType()
            ->getPointeeType()
            .isConstQualified();
      if (!Names(Arg) || !safec::isPlainData(Ctx, RT, /*VoidIsPlain=*/true))
        return false;
      const FunctionProtoType *FPT = safec::contractType(CE);
      std::function<bool(const Expr *)> Writes = [&](const Expr *E) {
        E = E->IgnoreParens();
        if (const auto *BO = dyn_cast<BinaryOperator>(E);
            BO && BO->getOpcode() == BO_LAnd)
          return Writes(BO->getLHS()) || Writes(BO->getRHS());
        return safec::isWritesAtom(E) &&
               llvm::any_of(cast<CallExpr>(E)->arguments(), [&](const Expr *P) {
                 const auto *R = dyn_cast<DeclRefExpr>(safeCAsWritten(P));
                 const auto *PVD =
                     R ? dyn_cast<ParmVarDecl>(R->getDecl()) : nullptr;
                 return PVD && PVD->getFunctionScopeIndex() == K;
               });
      };
      return FPT &&
             llvm::any_of(FPT->getExtraAttributeInfo().SafeCPost, Writes);
    };
    std::function<bool(const Stmt *)> Only = [&](const Stmt *S) {
      if (!S)
        return true;
      if (const auto *UE = dyn_cast<UnaryExprOrTypeTraitExpr>(S))
        return !UE->getTypeOfArgument()->isVariablyModifiedType();
      if (const auto *E = dyn_cast<Expr>(S);
          E && E->getType()->isVariablyModifiedType())
        return false;
      if (const auto *DS = dyn_cast<DeclStmt>(S);
          DS && llvm::any_of(DS->decls(), [](const Decl *D) {
            const auto *VD = dyn_cast<ValueDecl>(D);
            const auto *TD = dyn_cast<TypedefNameDecl>(D);
            return (VD && VD->getType()->isVariablyModifiedType()) ||
                   (TD && TD->getUnderlyingType()->isVariablyModifiedType());
          }))
        return false;
      if (const auto *DRE = dyn_cast<DeclRefExpr>(S))
        return DRE->getDecl() != VD;
      if (const auto *CE = dyn_cast<CallExpr>(S)) {
        if (!Only(CE->getCallee()))
          return false;
        for (unsigned K = 0; K < CE->getNumArgs(); ++K)
          if (!Admitted(CE, K) && !Only(CE->getArg(K)))
            return false;
        return true;
      }
      if (const auto *OVE = dyn_cast<OpaqueValueExpr>(S))
        return Only(OVE->getSourceExpr());
      if (const auto *BCE = dyn_cast<BoundsCheckExpr>(S))
        return Only(BCE->getGuardedExpr());
      if (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(S))
        return Only(MSE->getWrappedExpr());
      return llvm::all_of(S->children(), Only);
    };
    return Only(F.D->getBody());
  }

  /// A C library function with no contract of its own: what Safe C knows
  /// of its result R.
  void assumeLibraryPost(const CallExpr *CE, const FunctionDecl *FD, Reg R,
                         llvm::ArrayRef<Operand> Args) {
    const auto *FPT = FD->getType()->getAs<FunctionProtoType>();
    std::function<bool(const Expr *)> OnlyWrites = [&](const Expr *E) {
      E = E->IgnoreParens();
      if (const auto *BO = dyn_cast<BinaryOperator>(E);
          BO && BO->getOpcode() == BO_LAnd)
        return OnlyWrites(BO->getLHS()) && OnlyWrites(BO->getRHS());
      return safec::isWritesAtom(E);
    };
    if (FPT &&
        (!FPT->getExtraAttributeInfo().SafeCPre.empty() ||
         !llvm::all_of(FPT->getExtraAttributeInfo().SafeCPost, OnlyWrites)))
      return;
    const FunctionDecl *Callee = CE->getDirectCallee();
    if (const auto *AS = Callee->getAttr<AllocSizeAttr>();
        AS && AS->getNumElemsParam().isValid() &&
        safec::isWrittenByLibrary(Ctx, Callee)) {
      unsigned SizeAt = AS->getElemSizeParam().getASTIndex();
      unsigned NumAt = AS->getNumElemsParam().getASTIndex();
      for (auto [ConstantAt, VariableAt] :
           {std::pair{SizeAt, NumAt}, std::pair{NumAt, SizeAt}}) {
        if (ConstantAt >= Args.size() || VariableAt >= Args.size())
          continue;
        const auto *K = std::get_if<llvm::APSInt>(&Args[ConstantAt]);
        if (!K || !K->isStrictlyPositive())
          continue;
        QualType SizeT = Ctx.getSizeType();
        emit(Assume{
            When{NonNull{R},
                 Compare{Cmp::Le, SizeT, Args[VariableAt],
                         constant(SizeT, int64_t(SafeCLargestObjectBytes /
                                                 K->getLimitedValue()))}},
            AssumeSource::LibraryFact});
        break;
      }
    }
    if (!safec::isWrittenByLibrary(Ctx, FD))
      return;
    if (const VarDecl *Buffer = snprintfBuffer(CE, FD);
        Buffer && onlyLibraryArgument(Buffer))
      emit(Assume{
          When{Compare{Cmp::Ge, Ctx.IntTy, R, Ctx.MakeIntValue(0, Ctx.IntTy)},
               Terminated{Args[0]}},
          AssumeSource::LibraryFact});
    std::optional<SafeCLibraryPost> Fact = safeCLibraryPost(Ctx, FD);
    if (!Fact)
      return;
    QualType RT = CE->getType();
    if (std::holds_alternative<SafeCLibraryByte>(*Fact)) {
      emit(Assume{Compare{Cmp::Ge, RT, R, constant(RT, -1)},
                  AssumeSource::LibraryFact});
      emit(Assume{Compare{Cmp::Le, RT, R, constant(RT, 255)},
                  AssumeSource::LibraryFact});
      return;
    }
    const auto &Count = std::get<SafeCLibraryCount>(*Fact);
    if (Count.Count >= Args.size())
      return;
    QualType Wide = Ctx.Int128Ty;
    Operand Result = convert(R, RT, Wide, src(CE));
    Operand Bound = convert(Args[Count.Count],
                            CE->getArg(Count.Count)->getType(), Wide, src(CE));
    emit(Assume{Compare{Cmp::Le, Wide, Result, Bound},
                AssumeSource::LibraryFact});
    if (Count.MinusOne)
      emit(Assume{Compare{Cmp::Ge, Wide, Result, constant(Wide, -1)},
                  AssumeSource::LibraryFact});
  }

  Operand lowerTrait(const UnaryExprOrTypeTraitExpr *UE) {
    UnaryExprOrTypeTrait Kind = UE->getKind();
    const VariableArrayType *VAT =
        Ctx.getAsVariableArrayType(UE->getTypeOfArgument());
    if (VAT && (Kind == UETT_SizeOf || Kind == UETT_DataSizeOf ||
                (Kind == UETT_CountOf &&
                 !(VAT->getElementType()->isArrayType() &&
                   VAT->getSizeExpr()->isIntegerConstantExpr(Ctx))))) {
      if (UE->isArgumentType())
        lowerVariablyModified(UE->getTypeOfArgument());
      else
        lower(UE->getArgumentExpr());
      if (Kind == UETT_CountOf)
        return convert(lower(VAT->getSizeExpr()), VAT->getSizeExpr()->getType(),
                       Ctx.getSizeType(), src(UE));
      return byteSize(UE->getTypeOfArgument(), src(UE));
    }
    Expr::EvalResult R;
    if (UE->EvaluateAsInt(R, Ctx))
      return R.Val.getInt();
    return unknown(UE, {});
  }

  /// A and B compute one address from one lowered value: the same node, or
  /// the same fields from it, through decays and opaque values.
  static bool sameAddress(const Expr *A, const Expr *B) {
    auto Peel = [](const Expr *E) {
      while (true) {
        E = E->IgnoreParens();
        if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E);
            OVE && OVE->getSourceExpr())
          E = OVE->getSourceExpr();
        else if (const auto *ICE = dyn_cast<ImplicitCastExpr>(E);
                 ICE && (ICE->getCastKind() == CK_ArrayToPointerDecay ||
                         ICE->getCastKind() == CK_NoOp))
          E = ICE->getSubExpr();
        else
          return E;
      }
    };
    A = Peel(A);
    B = Peel(B);
    if (A == B)
      return true;
    const auto *DA = dyn_cast<DeclRefExpr>(A);
    const auto *DB = dyn_cast<DeclRefExpr>(B);
    if (DA && DB)
      return DA->getDecl() == DB->getDecl() && isa<VarDecl>(DA->getDecl()) &&
             DA->isGLValue() && DB->isGLValue();
    const auto *MA = dyn_cast<MemberExpr>(A);
    const auto *MB = dyn_cast<MemberExpr>(B);
    return MA && MB && MA->getMemberDecl() == MB->getMemberDecl() &&
           MA->isArrow() == MB->isArrow() &&
           sameAddress(MA->getBase(), MB->getBase());
  }
  /// A pointer with a count annotation made wide: its bounds are the count,
  /// when the upper bound is the pointer plus the count, as
  /// AggExprEmitter::VisitBoundsSafetyPointerPromotionExpr builds them. One to
  /// a struct that ends in a counted flexible array spans the struct up to
  /// that array and the array's elements.
  Operand lowerPromotion(const BoundsSafetyPointerPromotionExpr *PPE) {
    const Expr *PtrE = PPE->getPointer();
    Operand P = lower(PtrE);
    if (PtrE->isGLValue()) {
      QualType PT = PtrE->getType();
      P = load(PT, P, src(PtrE));
    }
    for (const Stmt *C : PPE->children())
      if (const auto *CE = dyn_cast_or_null<Expr>(C);
          CE && CE != PPE->getPointer())
        lower(CE);
    const Expr *UpperE = PPE->getUpperBound()
                             ? PPE->getUpperBound()->IgnoreParenImpCasts()
                             : nullptr;
    if (const auto *GB = dyn_cast_or_null<GetBoundExpr>(UpperE);
        GB && GB->getBoundKind() == GetBoundExpr::BK_Upper) {
      const Expr *Wide = GB->getSubExpr()->IgnoreParens();
      if (const auto *OVE = dyn_cast<OpaqueValueExpr>(Wide);
          OVE && OVE->getSourceExpr())
        Wide = OVE->getSourceExpr()->IgnoreParens();
      if (const auto *Inner = dyn_cast<BoundsSafetyPointerPromotionExpr>(Wide);
          Inner && !Inner->getNullCheck() && Inner->getUpperBound())
        UpperE = Inner->getUpperBound()->IgnoreParenImpCasts();
    }
    auto Unstated = [&]() -> Operand { return unstatedBounds(P, PPE); };
    const auto *Upper = dyn_cast_or_null<BinaryOperator>(UpperE);
    const auto *PR = std::get_if<Reg>(&P);
    if (!Upper || Upper->getOpcode() != BO_Add || !PR ||
        !Upper->getLHS()->getType()->isPointerType())
      return Unstated();
    Operand Base = lower(Upper->getLHS());
    const auto *LR = std::get_if<Reg>(&Base);
    const auto *Tail =
        dyn_cast<MemberExpr>(Upper->getLHS()->IgnoreParenImpCasts());
    const bool Flexible = Tail && Tail->isArrow() &&
                          Tail->getType()->isIncompleteArrayType() &&
                          sameAddress(Tail->getBase(), PPE->getPointer());
    if (!LR || (LR->Id != PR->Id && !Flexible &&
                !sameAddress(Upper->getLHS(), PPE->getPointer())))
      return Unstated();
    const Expr *N = Upper->getRHS();
    if (const auto *CAT =
            PPE->getPointer()->getType()->getAs<CountAttributedType>();
        CAT && CAT->getCountExpr() && !Flexible && !returnedUnchecked(PPE))
      assumeCountArithmetic(CAT->getCountExpr(), N, P, PPE->getNullCheck(),
                            [&](const Expr *E) { return lower(E); });
    Operand Lowered = lower(N);
    const uint64_t Before =
        Flexible
            ? Ctx.getFieldOffset(Tail->getMemberDecl()) / Ctx.getCharWidth()
            : 0;
    if (const Expr *L = PPE->getLowerBound();
        L && !sameAddress(L, PPE->getPointer()))
      return Unstated();
    return withCount(P, std::move(Lowered), N,
                     pointeeSize(Upper->getLHS()->getType(), src(PPE)),
                     PPE->getNullCheck() || Flexible, Before, PPE);
  }
  Operand unstatedBounds(const Operand &P, const Expr *E) {
    Reg R = newReg(src(E));
    emit(Call{R, Unknown{E}, {P}});
    return R;
  }
  /// P with the bounds its count says: Before bytes, then as many elements as
  /// Lowered, the value of N. A pointer that may be null has them if it is not.
  Operand withCount(Operand P, Operand Lowered, const Expr *N,
                    Operand ElementBytes, bool OrNull, uint64_t Before,
                    const Expr *E) {
    if (exceedsLargestObject(N, ElementBytes))
      return unstatedBounds(P, E);
    for (Compare &C : countRange(Lowered, N->getType(), ElementBytes))
      if (!OrNull)
        emit(Assume{std::move(C), AssumeSource::CountAnnotation});
      else
        emit(Assume{When{NonNull{P}, std::move(C)},
                    AssumeSource::CountAnnotation});
    Operand Count =
        convert(std::move(Lowered), N->getType(), Ctx.getSizeType(), src(E));
    Operand Bytes =
        op(Arith::Mul, Ctx.getSizeType(), Count, ElementBytes, src(E));
    if (Before)
      Bytes = op(Arith::Add, Ctx.getSizeType(), Bytes, sizeConstant(Before),
                 src(E));
    if (OrNull)
      emit(Assume{When{NonNull{P}, InBounds{P, Bytes}},
                  AssumeSource::CountAnnotation});
    else
      emit(Assume{InBounds{P, Bytes}, AssumeSource::CountAnnotation});
    return narrow(P, Bytes, src(E));
  }
};

class Printer {
  const Function &F;
  ASTContext &Ctx;
  llvm::raw_ostream &OS;

public:
  Printer(const Function &F, ASTContext &Ctx, llvm::raw_ostream &OS)
      : F(F), Ctx(Ctx), OS(OS) {}

  void print() {
    OS << "core " << name(F.D) << "\n";
    for (unsigned I = 0; I < F.NumParams; ++I)
      OS << "  param %" << I << " " << source(F.Regs[I].Of) << "\n";
    for (unsigned I = 0; I < F.Slots.size(); ++I) {
      const Slot &Sl = F.Slots[I];
      OS << "  slot " << I << " " << source(Sl.Of) << " : "
         << Sl.Type.getAsString() << " ";
      if (const auto *Fx = std::get_if<FixedSize>(&Sl.Size))
        OS << Fx->Bytes;
      else
        OS << "%" << std::get<ComputedSize>(Sl.Size).Bytes.Id;
      OS << " bytes\n";
    }
    for (unsigned I = 0; I < F.Blocks.size(); ++I) {
      OS << "bb" << I << ":\n";
      for (const Instruction &In : F.Blocks[I].Insts) {
        OS << "  ";
        std::visit([&](const auto &X) { inst(X); }, In);
        OS << "\n";
      }
      OS << "  ";
      std::visit([&](const auto &X) { term(X); }, F.Blocks[I].Term);
      OS << "\n";
    }
  }

private:
  static std::string name(const Decl *D) {
    if (const auto *ND = dyn_cast<NamedDecl>(D))
      return ND->getNameAsString();
    return "<block>";
  }
  std::string text(const Stmt *St) {
    const SourceManager &SM = Ctx.getSourceManager();
    PresumedLoc P = SM.getPresumedLoc(SM.getExpansionLoc(St->getBeginLoc()));
    std::string Out = "'" + sourceText(St, Ctx) + "'";
    if (P.isValid())
      Out += " " + std::to_string(P.getLine()) + ":" +
             std::to_string(P.getColumn());
    return Out;
  }
  std::string source(Source Src) {
    if (Src.isNull())
      return "<element>";
    if (const auto *D = dyn_cast<const Decl *>(Src))
      return name(D);
    const Stmt *St = cast<const Stmt *>(Src);
    if (const auto *SL = dyn_cast<StringLiteral>(St))
      return text(SL);
    return std::string("<") + St->getStmtClassName() + " " + text(St) + ">";
  }
  void operand(const Operand &O) {
    if (const auto *R = std::get_if<Reg>(&O))
      OS << "%" << R->Id;
    else
      OS << std::get<llvm::APSInt>(O);
  }
  static const char *kind(const std::variant<Arith, Cmp> &K) {
    if (const auto *A = std::get_if<Arith>(&K)) {
      static const char *Names[] = {"add", "sub", "mul", "div", "rem",
                                    "shl", "shr", "and", "or",  "xor"};
      return Names[static_cast<unsigned>(*A)];
    }
    static const char *Names[] = {"lt", "le", "gt", "ge", "eq", "ne"};
    return Names[static_cast<unsigned>(std::get<Cmp>(K))];
  }
  static const char *kind(AssumeSource K) {
    static const char *Names[] = {"type-range",       "count",
                                  "pre-at-entry",     "post-after-call",
                                  "struct-invariant", "loop-invariant",
                                  "library-fact",     "unsafe",
                                  "single",           "string-literal",
                                  "string-length",    "const-table",
                                  "array-size"};
    return Names[static_cast<unsigned>(K)];
  }
  void cond(const Cond &C) {
    if (const auto *B = std::get_if<InBounds>(&C)) {
      OS << "bounds(";
      operand(B->Pointer);
      OS << ", ";
      operand(B->Size);
      OS << ")";
      return;
    }
    if (const auto *B = std::get_if<HasRoom>(&C)) {
      OS << "room(";
      operand(B->Pointer);
      OS << ", ";
      operand(B->Size);
      OS << ")";
      return;
    }
    if (const auto *Sum = std::get_if<NoWrap>(&C)) {
      OS << "no_wrap(" << (Sum->Kind == Arith::Mul ? "mul " : "add ")
         << Sum->Type.getAsString() << " ";
      operand(Sum->LHS);
      OS << ", ";
      operand(Sum->RHS);
      OS << ")";
      return;
    }
    if (const auto *B = std::get_if<NotBelow>(&C)) {
      OS << "not_below(";
      operand(B->Pointer);
      OS << ")";
      return;
    }
    if (const auto *T = std::get_if<Terminated>(&C)) {
      OS << "terminated(";
      operand(T->Pointer);
      if (T->Before) {
        OS << " after ";
        operand(T->Before->Size);
        OS << " of ";
        operand(T->Before->Pointer);
      }
      OS << ")";
      return;
    }
    if (const auto *G = std::get_if<When>(&C)) {
      OS << "when ";
      if (const auto *P = std::get_if<NonNull>(&G->Test)) {
        OS << "nonnull(";
        operand(P->Pointer);
        OS << ")";
      } else {
        cond(std::get<Compare>(G->Test));
      }
      OS << ": ";
      std::visit([&](const auto &Then) { cond(Then); }, G->Then);
      return;
    }
    if (const auto *Two = std::get_if<Apart>(&C)) {
      OS << "apart(";
      operand(Two->P);
      OS << ", ";
      operand(Two->Q);
      OS << ")";
      return;
    }
    if (const auto *All = std::get_if<Segment>(&C)) {
      OS << "segment(";
      elements(All->Of);
      OS << ") " << kind(std::variant<Arith, Cmp>(All->Kind)) << " ";
      operand(All->Bound);
      return;
    }
    compare(std::get<Compare>(C));
  }
  void elements(const ElementSpan &Of) {
    OS << Of.Field->getType().getAsString() << " ";
    operand(Of.Array);
    OS << ", ";
    operand(Of.Lo);
    OS << " ... ";
    operand(Of.Hi);
  }
  void compare(const Compare &C) {
    OS << kind(C.Kind) << " " << C.Type.getAsString() << " ";
    operand(C.LHS);
    OS << ", ";
    operand(C.RHS);
  }
  void inst(const GlobalAddr &I) {
    OS << "%" << I.Result.Id << " = global " << source(I.Of);
  }
  void inst(const Op &I) {
    OS << "%" << I.Result.Id << " = " << kind(I.Kind) << " "
       << I.Type.getAsString() << " ";
    operand(I.LHS);
    OS << ", ";
    operand(I.RHS);
  }
  void inst(const Narrow &I) {
    OS << "%" << I.Result.Id << " = narrow ";
    operand(I.Pointer);
    OS << ", ";
    operand(I.Size);
  }
  void inst(const Bound &I) {
    OS << "%" << I.Result.Id
       << (I.Which == BoundOf::Upper ? " = upper " : " = lower ");
    operand(I.Pointer);
  }
  void inst(const Load &I) {
    OS << "%" << I.Result.Id << " = load " << I.Type.getAsString() << " ";
    operand(I.Address);
  }
  void inst(const Store &I) {
    OS << "store " << I.Type.getAsString() << " ";
    operand(I.Address);
    OS << ", ";
    operand(I.Value);
  }
  void inst(const SlotAddr &I) {
    OS << "%" << I.Result.Id << " = slot " << I.Slot;
  }
  void inst(const Havoc &I) {
    OS << "%" << I.Result.Id << " = havoc " << I.Type.getAsString();
  }
  void inst(const Length &I) {
    OS << "%" << I.Result.Id << " = length ";
    operand(I.Pointer);
  }
  void inst(const Call &I) {
    OS << "%" << I.Result.Id << " = call ";
    if (const auto *D = std::get_if<Direct>(&I.Target))
      OS << D->Callee->getNameAsString();
    else if (const auto *In = std::get_if<Indirect>(&I.Target))
      OS << "indirect<" << In->PointerType.getAsString() << ">";
    else if (Source C = std::get<Unknown>(I.Target).Construct;
             const auto *St = dyn_cast_if_present<const Stmt *>(C))
      OS << "unknown<" << St->getStmtClassName() << ">";
    else if (const auto *Dc = dyn_cast_if_present<const Decl *>(C))
      OS << "unknown<" << Dc->getDeclKindName() << "Decl>";
    else
      OS << "unknown<element>";
    OS << "(";
    for (unsigned K = 0; K < I.Args.size(); ++K) {
      if (K)
        OS << ", ";
      operand(I.Args[K]);
    }
    OS << ")";
    OS << " ! ";
    if (const auto *Any = std::get_if<AnyEffect>(&I.Row)) {
      OS << "any";
      for (unsigned K : Any->Except) {
        OS << (K == Any->Except.front() ? " except " : ", ");
        operand(I.Args[K]);
      }
      return;
    }
    const OnlyEffects &Only = std::get<OnlyEffects>(I.Row);
    OS << "{";
    for (const Effect &E : Only.Effects) {
      if (&E != &Only.Effects.front())
        OS << ", ";
      if (const auto *O = std::get_if<WritesObject>(&E)) {
        OS << (O->When == ObjectWrite::Always ? "object " : "escaped-object ");
        operand(O->Address);
        continue;
      }
      if (const auto *Only = std::get_if<WritesElements>(&E)) {
        OS << "segment ";
        elements(Only->Of);
        continue;
      }
      const WritesTarget &T = std::get<WritesTarget>(E);
      OS << "target ";
      if (const auto *P = std::get_if<Operand>(&T.Pointer))
        operand(*P);
      else
        std::get<const Expr *>(T.Pointer)->printPretty(OS, nullptr,
                                                       Ctx.getPrintingPolicy());
      OS << " : " << T.Type.getAsString() << (T.Zeros ? " zeros" : "");
    }
    OS << "} " << kind(Only.Why);
  }
  void inst(const Assume &I) {
    OS << "assume ";
    cond(I.Fact);
    OS << " " << kind(I.Why);
  }
  void inst(const Check &I) {
    OS << "check ";
    cond(I.Fact);
    OS << " " << safec::core::name(I.Kind) << " " << text(I.E);
  }
  void term(const Br &T) { OS << "br bb" << T.Target; }
  void term(const CondBr &T) {
    OS << "cond_br ";
    compare(T.Condition);
    OS << ", bb" << T.Then << ", bb" << T.Else;
  }
  void term(const Ret &T) {
    OS << "ret";
    if (T.Value) {
      OS << " ";
      operand(*T.Value);
    }
  }
};

/// The width of the prover's integers: an end whose arithmetic overflows it is
/// unbounded.
constexpr unsigned ProofBits = 256;
/// The widest type whose values the prover knows: such a value times the
/// constant of a fact fits its integers.
constexpr unsigned WidestType = 128;

/// An integer's least and greatest values; an absent end is unbounded.
struct Interval {
  std::optional<llvm::APInt> Lo, Hi;
};

/// How the facts name a value: a variable, or a constant of ProofBits bits.
using Term = std::variant<unsigned, llvm::APInt>;

/// T * K, as an integer.
struct ScaledTerm {
  Term T;
  llvm::APInt K = llvm::APInt(ProofBits, 1);
  bool operator==(const ScaledTerm &O) const { return T == O.T && K == O.K; }
};

/// A pointer: its offset in bytes from the lower end of its bounds, and the
/// size of its bounds in bytes; it also names the offset by
/// terms whose sum, as an integer, is equal to it (none, or
/// the steps from offset 0, the first variable) and the size by a term it is
/// at least. Origin is a variable equal to the address the offset counts from,
/// where one is known: the pointer's address is Origin + Offset, also where it
/// is null. Where MayHoldMore, the bounds may be larger than the size says, so
/// their upper end is not known.
struct PointerValue {
  Interval Offset;
  llvm::APInt Size;
  llvm::SmallVector<ScaledTerm, 2> OffsetTerms = {};
  std::optional<ScaledTerm> SizeTerm = std::nullopt;
  std::optional<unsigned> Origin = std::nullopt;
  bool MayHoldMore = false;
};

/// What the prover names of a pointer that differs between a join's arms: its
/// offset and its size, in units of the size of the type it points to.
enum class Measure { Offset, Size };

/// A register defined as Factor * K in Type, for a constant K > 0.
struct Product {
  Term Factor;
  llvm::APInt K;
  QualType Type;
};

/// c9: a pointer that has Bounds where the state shows one of the Guards
/// non-null, each a term that is null exactly when the pointer at offset 0
/// is (a `narrow` keeps its pointer's address); elsewhere it is null moved by
/// FromNull, so only where that is 0 is it null or in Bounds, and only there
/// does its null test tell its Guards. A join of null and a pointer at offset
/// 4 has FromNull 0 and offset 4.
struct MaybeNull {
  PointerValue Bounds;
  llvm::SmallVector<unsigned, 2> Guards;
  Interval FromNull;
  bool nullOrInBounds() const {
    return FromNull.Lo && FromNull.Hi && FromNull.Lo->isZero() &&
           FromNull.Hi->isZero();
  }
};

/// What the prover knows of a register: nothing, an integer, a pointer, or a
/// pointer that may be null.
using Value = std::variant<std::monostate, Interval, PointerValue, MaybeNull>;

static std::optional<llvm::APInt> widen(const llvm::APSInt &C) {
  if (C.getBitWidth() > WidestType)
    return std::nullopt;
  return C.extend(ProofBits);
}

static Interval exactly(const llvm::APInt &V) { return {V, V}; }

static std::optional<llvm::APInt> plus(const std::optional<llvm::APInt> &A,
                                       const std::optional<llvm::APInt> &B) {
  if (!A || !B)
    return std::nullopt;
  bool Overflow = false;
  llvm::APInt R = A->sadd_ov(*B, Overflow);
  if (Overflow)
    return std::nullopt;
  return R;
}

static std::optional<llvm::APInt> minus(const std::optional<llvm::APInt> &A,
                                        const std::optional<llvm::APInt> &B) {
  if (!A || !B)
    return std::nullopt;
  bool Overflow = false;
  llvm::APInt R = A->ssub_ov(*B, Overflow);
  if (Overflow)
    return std::nullopt;
  return R;
}

static Interval add(const Interval &A, const Interval &B) {
  return {plus(A.Lo, B.Lo), plus(A.Hi, B.Hi)};
}

static Interval subtract(const Interval &A, const Interval &B) {
  return {minus(A.Lo, B.Hi), minus(A.Hi, B.Lo)};
}

/// The powers of 2 a shift of a Width-bit integer by a count in N scales by. A
/// count of Width or more is undefined, and the machine may take its low bits:
/// a right shift (Any) then scales by any of the powers, a left one by none
/// known.
static Interval powersOfTwo(const Interval &N, unsigned Width, bool Any) {
  if (!N.Lo || N.Lo->isNegative())
    return {};
  bool Fits = N.Hi && N.Hi->slt(Width);
  if (!Fits && !Any)
    return {};
  uint64_t Least = Fits ? N.Lo->getZExtValue() : 0;
  uint64_t Greatest = Fits ? N.Hi->getZExtValue() : Width - 1;
  return {llvm::APInt::getOneBitSet(ProofBits, Least),
          llvm::APInt::getOneBitSet(ProofBits, Greatest)};
}

/// The range of the integer type T; none for another type.
static std::optional<Interval> typeRange(const ASTContext &Ctx, QualType T) {
  if (!T->isIntegralOrEnumerationType() || T->isAtomicType())
    return std::nullopt;
  QualType UT = T.getUnqualifiedType();
  unsigned Width = Ctx.getIntWidth(UT);
  bool Unsigned = !UT->isSignedIntegerOrEnumerationType();
  std::optional<llvm::APInt> Lo =
      widen(llvm::APSInt::getMinValue(Width, Unsigned));
  std::optional<llvm::APInt> Hi =
      widen(llvm::APSInt::getMaxValue(Width, Unsigned));
  if (!Lo || !Hi)
    return std::nullopt;
  return Interval{Lo, Hi};
}

/// The fact variable that stands for the constant 0. Register r is variable
/// r + 1, and a block's names for its cells follow the registers.
constexpr unsigned Zero = 0;

/// The most significant bits a fact's constant has: a fact past it is not
/// kept. This bound holds a 64-bit type's range and the difference of two such
/// values.
constexpr unsigned FactBits = 67;
static_assert(65 - __builtin_clzll(SafeCLargestObjectBytes) <= FactBits,
              "a count source's range must be a fact the prover keeps");

static llvm::cl::opt<bool> SafeCBoundsJoin(
    "safe-c-bounds-join", llvm::cl::Hidden, llvm::cl::init(true),
    llvm::cl::desc("Safe C: join the bounds of the blocks before a block; "
                   "off, those of one are kept, which its edges refuse"));

static llvm::cl::opt<bool> SafeCRefuseHardIndex(
    "safe-c-refuse-hard-index", llvm::cl::Hidden, llvm::cl::init(false),
    llvm::cl::desc("Safe C: refuse an access whose index a mask, a shift, a "
                   "division or a remainder by a variable computes, unless "
                   "constant ranges or a test of the index prove it"));

/// The most passes over the blocks before the prover gives the function no
/// proven verdict; also the most block runs, counted in passes, that the loop
/// visits take before the passes start.
constexpr unsigned MaxSweeps = 64;
/// How often a loop head's widening may drop a fact in one visit that the facts
/// left then state again with a greater bound; dropped once more, it stays
/// dropped.
constexpr unsigned MaxRestated = 4;

/// The most facts on elements that a state holds, that one proof joins, and
/// that one join tries or one loop head takes and loses.
constexpr unsigned MostSegments = 12;
constexpr unsigned MostSegmentsJoined = 4;
constexpr unsigned MostSegmentsTried = 64;

/// The most nested steps of a linear proof (an expansion, a
/// question whether a numbered term wraps, a substitution of a bound) before
/// a form is closed by constant bounds and pairs alone.
constexpr unsigned LinearBudget = 11;
/// LinearBudget for a check before the states are final: one not proven then
/// is assumed as one that failed is, and proven or reported from the last.
constexpr unsigned UnsettledBudget = 4;

/// The most forms one linear proof visits.
constexpr unsigned LinearFuel = 16384;
/// LinearFuel before the states are final.
constexpr unsigned UnsettledFuel = 4096;
/// The steps of LinearBudget that the use of a condition with a sum takes: a
/// state has many, and a proof needs few.
constexpr unsigned SaidSteps = 3;
/// The most sums and products that one condition is read as.
constexpr unsigned MostSaid = 64;
/// LinearBudget for a condition that a join keeps.
constexpr unsigned JoinSteps = 3;
/// The most conditions a function's joins try to keep for its contracts.
constexpr unsigned MostWanted = 64;
/// The most times the states are found again for conditions the contracts
/// turned out to want.
constexpr unsigned WantedRounds = 4;
/// The most ways to name a condition's values that a join tries.
constexpr unsigned MostNamings = 16;
/// How many forms a search takes before it is worth looking up.
constexpr unsigned RepeatedFuel = 64;

/// A numbered term: Kind, an `add`, a `sub`, or a `mul`, of X and Y in Type; a
/// constant is only the X of a `mul`.
struct Numbered {
  Arith Kind;
  QualType Type;
  Term X;
  unsigned Y;
};

/// The most variables a monomial multiplies.
constexpr unsigned MostFactors = 8;
/// The most monomials of two factors or more a step of a linear proof leaves.
constexpr unsigned MostProducts = 8;

/// A product of variables, the greatest first and Zero after the last.
struct Monomial {
  std::array<unsigned, MostFactors> Of{};
  Monomial() = default;
  Monomial(unsigned V) { Of[0] = V; }
  llvm::ArrayRef<unsigned> factors() const {
    unsigned N = 0;
    while (N < MostFactors && Of[N] != Zero)
      ++N;
    return llvm::ArrayRef<unsigned>(Of.data(), N);
  }
  unsigned degree() const { return factors().size(); }
  bool has(unsigned V) const { return llvm::is_contained(factors(), V); }
  Monomial without(unsigned V) const {
    Monomial R;
    unsigned N = 0;
    bool Gone = false;
    for (unsigned W : factors())
      if (W == V && !Gone)
        Gone = true;
      else
        R.Of[N++] = W;
    return R;
  }
  std::optional<Monomial> times(const Monomial &O) const {
    if (degree() + O.degree() > MostFactors)
      return std::nullopt;
    Monomial R;
    std::merge(factors().begin(), factors().end(), O.factors().begin(),
               O.factors().end(), R.Of.begin(), std::greater<unsigned>());
    return R;
  }
  bool operator==(const Monomial &O) const { return Of == O.Of; }
  bool operator!=(const Monomial &O) const { return Of != O.Of; }
  bool operator<(const Monomial &O) const { return Of < O.Of; }
};

/// A number of a proof's search, which cannot wrap.
using Number = llvm::DynamicAPInt;
static Number number(const llvm::APInt &C) {
  const std::optional<int64_t> Word = C.trySExtValue();
  return Word ? Number(*Word) : Number(C.trunc(C.getSignificantBits()));
}

/// sum(k * t) + C over terms.
template <class Of, class N> struct SumOf {
  llvm::SmallVector<std::pair<Of, N>, 4> T;
  N C;
  void add(const Of &V, const N &K) {
    if (V == Of(Zero))
      return;
    for (unsigned I = 0; I < T.size(); ++I)
      if (T[I].first == V) {
        T[I].second += K;
        if (T[I].second == 0)
          T.erase(T.begin() + I);
        return;
      }
    if (K != 0)
      T.push_back({V, K});
  }
};

/// What a proof is asked for, over variables.
struct Linear : SumOf<unsigned, llvm::APInt> {
  Linear() { C = llvm::APInt(ProofBits, 0); }
  using SumOf::add;
  void add(const Term &X, const llvm::APInt &K) {
    if (const auto *C0 = std::get_if<llvm::APInt>(&X))
      C += K * *C0;
    else
      add(std::get<unsigned>(X), K);
  }
  /// None of the sums and products that made this wrapped: each multiplied one
  /// that was bounded by a fact's bound or an end of a type.
  bool bounded() const {
    return C.getSignificantBits() <= 192 && llvm::all_of(T, [](const auto &VK) {
             return VK.second.getSignificantBits() <= 96;
           });
  }
};

/// What a proof's search holds, over products of variables.
struct Polynomial : SumOf<Monomial, Number> {
  bool has(const Monomial &M) const {
    return llvm::any_of(T, [&](const auto &MK) { return MK.first == M; });
  }
  bool operator<(const Polynomial &O) const {
    return C != O.C ? C < O.C
                    : std::lexicographical_compare(T.begin(), T.end(),
                                                   O.T.begin(), O.T.end());
  }
};

/// K * M.
struct Scaled {
  Number K;
  Monomial M;
};

/// One linear proof's search: the forms it may still visit, and each form
/// it failed for with the most steps it had left then (a form fails again
/// with no more steps, so it is not searched again); the numbered terms proved
/// exact; whether a pass left a form for want of steps or of Fuel; and the
/// facts with a numbered term. One search asks one state.
struct LinearSearch {
  unsigned Fuel = LinearFuel;
  std::map<Polynomial, unsigned> Failed;
  llvm::SmallDenseSet<unsigned, 4> Exact;
  bool Cut = false;
  bool Balances = true, UsedBalanced = false;
  std::optional<llvm::SmallVector<std::pair<uint64_t, Number>, 0>> OfSums;
  /// Each variable as a multiple of a product of variables (Lean's
  /// product_expands).
  llvm::DenseMap<unsigned, Scaled> Flat;
  /// A numbered product that does not wrap, and its factors.
  struct Named {
    unsigned N;
    Scaled Is;
  };
  /// What St says each product is at most and at least.
  std::map<std::pair<Monomial, bool>, std::optional<Number>> Ends;
  /// The products that a fact bounds each variable by, from above (true) or
  /// from below.
  std::map<std::pair<unsigned, bool>,
           std::unique_ptr<llvm::SmallVector<Named, 2>>>
      Bounds;
  /// K times the variable W is at most (or at least) the sum Sum plus (or
  /// minus) By.
  struct Multiple {
    unsigned W, Sum;
    Number K, By;
  };
  std::optional<llvm::SmallVector<Multiple, 0>> Multiples[2];
  /// The polynomials that conditions with a sum of several values say are at
  /// most 0.
  std::optional<llvm::SmallVector<Polynomial, 0>> Said;
  /// For each variable that the facts say equals an older one, the oldest.
  llvm::DenseMap<unsigned, unsigned> Same;
  Monomial oldest(const Monomial &M) const {
    const auto It = M.degree() == 1 ? Same.find(M.Of[0]) : Same.end();
    return It == Same.end() ? M : Monomial(It->second);
  }
};

/// A scalar cell of a slot: its offset in bytes, from the slot's start or from
/// as many bytes past it as the variable Index holds, and its type.
struct Cell {
  unsigned Slot;
  unsigned Index;
  int64_t Offset;
  const Type *Ty;
  bool operator<(const Cell &O) const {
    return std::tie(Slot, Index, Offset, Ty) <
           std::tie(O.Slot, O.Index, O.Offset, O.Ty);
  }
  bool operator==(const Cell &O) const {
    return Slot == O.Slot && Index == O.Index && Offset == O.Offset &&
           Ty == O.Ty;
  }
};

/// A scalar place read through a pointer that no slot's address derives:
/// the pointer's variable, a constant offset in bytes from it, the type, and
/// the struct whose _Invariant names the field there, if any.
struct FieldPlace {
  unsigned Base;
  int64_t Offset;
  const Type *Ty;
  const RecordDecl *Parent;
  bool Invariant;
  bool operator<(const FieldPlace &O) const {
    return std::tie(Base, Offset, Ty, Parent, Invariant) <
           std::tie(O.Base, O.Offset, O.Ty, O.Parent, O.Invariant);
  }
  bool operator==(const FieldPlace &O) const {
    return Base == O.Base && Offset == O.Offset && Ty == O.Ty &&
           Parent == O.Parent && Invariant == O.Invariant;
  }
};

/// The length of the null-terminated byte string a pointer variable that no
/// slot's address derives points to.
struct LengthPlace {
  unsigned Base;
  bool operator<(const LengthPlace &O) const { return Base < O.Base; }
  bool operator==(const LengthPlace &O) const { return Base == O.Base; }
};

/// The number of bytes from the address Offset bytes past the one in the
/// variable Origin up to and with one byte that holds 0.
struct ZeroPlace {
  unsigned Origin;
  int64_t Offset = 0;
  bool operator<(const ZeroPlace &O) const {
    return std::tie(Origin, Offset) < std::tie(O.Origin, O.Offset);
  }
  bool operator==(const ZeroPlace &O) const {
    return Origin == O.Origin && Offset == O.Offset;
  }
};

/// A place whose held value the prover keeps (F5's memory part).
using Place = std::variant<Cell, FieldPlace, LengthPlace, ZeroPlace>;

/// Where an effect may write, as the state before its instruction says: the
/// bytes from a cell's start up to End, those from a field place's start up to
/// End, one whole slot, what an argument points to (the slots its address
/// derives from; none where they are not known), a global, or any memory but a
/// slot whose address neither escapes nor is listed. An effect on a slot whose
/// address escapes may change any place that is not a cell of another slot.
struct CellBytes {
  Cell At;
  int64_t End;
};
struct FieldBytes {
  FieldPlace At;
  int64_t End;
};
struct WholeSlot {
  unsigned Slot;
};
struct Target {
  std::optional<unsigned> Slot;
  llvm::ArrayRef<unsigned> Slots;
};
struct GlobalTarget {};
struct Anywhere {
  llvm::SmallVector<unsigned, 1> Slots;
};
/// An effect as the state reads it. A store writes a Type, a scalar, within an
/// object of type Within, null where that is not known; what a call writes
/// through a pointer is an object of type Within. Origin names what the address
/// of a store in bounds counts from.
struct Reach {
  std::variant<CellBytes, FieldBytes, WholeSlot, Target, GlobalTarget, Anywhere>
      Where;
  QualType Type;
  QualType Within;
  bool Zeros = false;
  std::optional<unsigned> Origin;
  /// A call writes only these elements of what it is passed.
  const ElementSpan *Only = nullptr;
  /// A store writes the Bytes bytes from First past Start's address.
  struct Span {
    ZeroPlace Start;
    Linear First;
    llvm::APInt Bytes;
  };
  std::optional<Span> Stored;
};

/// Where an address register points, as a constant offset in bytes from a
/// place's root: a slot's start, or the bytes past it that the variable Index
/// holds, or a pointer variable that no slot's address derives. An offset is at
/// most SafeCLargestObjectBytes either way, so that it and a size never
/// overflow; an address further off has none.
struct SlotAt {
  unsigned Index;
  int64_t Offset;
};
struct FieldAt {
  unsigned Base;
  int64_t Offset;
};
using AddressOf = std::variant<std::monostate, SlotAt, FieldAt>;

/// A fact's bound, or the sum of a few: a signed integer of two words. A state
/// holds many facts and is copied at each block, so a bound is held in place
/// where an APInt of ProofBits is allocated.
class FactBound {
  int64_t High = 0;
  uint64_t Low = 0;

public:
  FactBound() = default;
  explicit FactBound(const llvm::APInt &C)
      : High(int64_t(C.getRawData()[1])), Low(C.getRawData()[0]) {
    assert(C.getSignificantBits() <= 128 && "a bound is at most two words");
  }
  operator llvm::APInt() const {
    const uint64_t Sign = High < 0 ? ~uint64_t(0) : 0;
    return llvm::APInt(ProofBits, {Low, uint64_t(High), Sign, Sign});
  }
  explicit operator Number() const {
    const int64_t Whole = int64_t(Low);
    return High == (Whole < 0 ? -1 : 0)
               ? Number(Whole)
               : Number(llvm::APInt(128, {Low, uint64_t(High)}));
  }
  bool fits() const {
    const int64_t Above = High >> (FactBits - 65);
    return Above == 0 || Above == -1;
  }
  bool isNegative() const { return High < 0; }
  friend FactBound operator+(const FactBound &A, const FactBound &B) {
    FactBound R;
    R.Low = A.Low + B.Low;
    R.High = A.High + B.High + (R.Low < A.Low);
    return R;
  }
  friend bool operator==(const FactBound &A, const FactBound &B) {
    return A.High == B.High && A.Low == B.Low;
  }
  friend bool operator!=(const FactBound &A, const FactBound &B) {
    return !(A == B);
  }
  bool slt(const FactBound &B) const {
    return High != B.High ? High < B.High : Low < B.Low;
  }
  bool sle(const FactBound &B) const { return !B.slt(*this); }
};

/// Difference bounds: the entry for (x, y) is c when x - y <= c.
using Facts = llvm::DenseMap<uint64_t, FactBound>;

static bool fitsFact(const llvm::APInt &C) {
  return C.getSignificantBits() <= FactBits;
}
static bool fitsFact(const FactBound &C) { return C.fits(); }

static uint64_t factKey(unsigned X, unsigned Y) {
  return (uint64_t(X) << 32) | Y;
}
static unsigned factLeft(uint64_t K) { return unsigned(K >> 32); }
static unsigned factRight(uint64_t K) { return unsigned(K & 0xffffffff); }

static std::optional<FactBound> boundOf(const Facts &M, unsigned X,
                                        unsigned Y) {
  if (X == Y)
    return FactBound();
  auto It = M.find(factKey(X, Y));
  if (It == M.end())
    return std::nullopt;
  return It->second;
}

/// Adds x - y <= c to M and closes M again; false if M becomes contradictory.
/// A bound between two other variables through Zero is not kept: their own
/// bounds give it.
static bool addBound(Facts &M, unsigned X, unsigned Y, const FactBound &C) {
  if (X == Y)
    return !C.isNegative();
  if (!fitsFact(C))
    return true;
  if (std::optional<FactBound> Old = boundOf(M, X, Y); Old && Old->sle(C))
    return true;
  llvm::SmallVector<std::pair<unsigned, FactBound>, 8> In{{X, FactBound()}},
      Out{{Y, FactBound()}};
  for (const auto &[K, V] : M) {
    if (factRight(K) == X && (X != Zero || factLeft(K) == Zero))
      In.push_back({factLeft(K), V});
    if (factLeft(K) == Y && (Y != Zero || factRight(K) == Zero))
      Out.push_back({factRight(K), V});
  }
  for (const auto &[U, A] : In)
    for (const auto &[W, B] : Out) {
      if ((X == Zero && U != Zero) || (Y == Zero && W != Zero))
        continue;
      const FactBound R = A + C + B;
      if (U == W) {
        if (R.isNegative())
          return false;
        continue;
      }
      if (!fitsFact(R))
        continue;
      auto [It, New] = M.try_emplace(factKey(U, W), R);
      if (!New && R.slt(It->second))
        It->second = R;
    }
  return true;
}
static bool addBound(Facts &M, unsigned X, unsigned Y, const llvm::APInt &C) {
  return X == Y ? !C.isNegative()
                : !fitsFact(C) || addBound(M, X, Y, FactBound(C));
}

/// Set without the facts Bounds already gives.
static void impliedBy(Facts &Set, const Facts &Bounds) {
  llvm::SmallVector<uint64_t, 8> Given;
  for (const auto &[K, C] : Set)
    if (std::optional<llvm::APInt> B =
            boundOf(Bounds, factLeft(K), factRight(K));
        B && B->sle(C))
      Given.push_back(K);
  for (uint64_t K : Given)
    Set.erase(K);
}

/// M closed, or left as it is and false if it is contradictory: each variable
/// but Zero, for which addBound keeps no bound between two others, as the one
/// between two.
static bool closeFacts(Facts &M) {
  llvm::SmallDenseMap<unsigned, unsigned, 32> Index;
  llvm::SmallVector<unsigned, 32> Vars;
  auto indexOf = [&](unsigned V) {
    auto [It, New] = Index.try_emplace(V, Vars.size());
    if (New)
      Vars.push_back(V);
    return It->second;
  };
  indexOf(Zero);
  for (const auto &Fact : M) {
    indexOf(factLeft(Fact.first));
    indexOf(factRight(Fact.first));
  }
  const unsigned N = Vars.size();
  std::vector<FactBound> Bound(size_t(N) * N);
  std::vector<llvm::BitVector> Known(N, llvm::BitVector(N));
  for (const auto &[K, C] : M) {
    const unsigned X = Index[factLeft(K)], Y = Index[factRight(K)];
    Bound[size_t(X) * N + Y] = C;
    Known[X].set(Y);
  }
  std::vector<std::pair<unsigned, unsigned>> Tightened;
  for (unsigned By = 1; By < N; ++By)
    for (unsigned X = 0; X < N; ++X) {
      if (X == By || !Known[X].test(By))
        continue;
      const FactBound ToBy = Bound[size_t(X) * N + By];
      for (unsigned Y : Known[By].set_bits()) {
        const FactBound C = ToBy + Bound[size_t(By) * N + Y];
        if (X == Y) {
          if (C.isNegative())
            return false;
          continue;
        }
        FactBound &Old = Bound[size_t(X) * N + Y];
        if (!fitsFact(C) || (Known[X].test(Y) && Old.sle(C)))
          continue;
        Old = C;
        Known[X].set(Y);
        Tightened.push_back({X, Y});
      }
    }
  for (const auto &[X, Y] : Tightened)
    M[factKey(Vars[X], Vars[Y])] = Bound[size_t(X) * N + Y];
  return true;
}

/// LHS <= RHS where Guard is non-null (Lean's Cond.when).
struct GuardedLE {
  unsigned Guard;
  Term LHS, RHS;
  bool operator==(const GuardedLE &O) const {
    return Guard == O.Guard && LHS == O.LHS && RHS == O.RHS;
  }
};

/// Base + Shift, as an integer.
struct Measured {
  Term Base;
  llvm::APInt Shift;
  bool operator==(const Measured &O) const {
    return Base == O.Base && Shift == O.Shift;
  }
};

/// An array that is a field: Offset bytes past the pointer variable Base, or,
/// InSlot, past the start of the slot Base.
struct ArrayPlace {
  const FieldDecl *Field;
  bool InSlot;
  unsigned Base;
  int64_t Offset;
  bool operator==(const ArrayPlace &O) const {
    return Field == O.Field && InSlot == O.InSlot && Base == O.Base &&
           Offset == O.Offset;
  }
};

/// Each element of Array from the index Lo to the index Hi compares as Kind
/// with Bound, which are values, not places.
struct SegmentFact {
  ArrayPlace Array;
  Measured Lo, Hi;
  Cmp Kind;
  Measured Bound;
  bool operator==(const SegmentFact &O) const {
    return Array == O.Array && Lo == O.Lo && Hi == O.Hi && Kind == O.Kind &&
           Bound == O.Bound;
  }
};

/// Where the object at Origin holds a 0 that a call wrote: unless Result, the
/// call's result or a value that is 0 where that one says there is none, is
/// below 0 (Lt) or is 0 (Eq).
struct ZeroUnless {
  unsigned Origin;
  Cmp Kind;
  unsigned Result;
  bool operator<(const ZeroUnless &O) const {
    return std::tie(Origin, Kind, Result) <
           std::tie(O.Origin, O.Kind, O.Result);
  }
  bool operator==(const ZeroUnless &O) const {
    return std::tie(Origin, Kind, Result) ==
           std::tie(O.Origin, O.Kind, O.Result);
  }
};

/// The bounds that hold somewhere, and the registers and names that are not 0.
struct Shown {
  Facts Bounds;
  std::set<unsigned> NotZero;
  bool operator==(const Shown &O) const {
    return Bounds == O.Bounds && NotZero == O.NotZero;
  }
};

/// For a register or a name, the facts that hold wherever its value is not 0
/// (Ne) or is 0 (Eq), or none where no state has it so.
using WhereSets = std::map<std::pair<unsigned, Cmp>, std::optional<Shown>>;

/// A pointer's offset is the variable Base, plus C, plus a multiple of K
/// (Lean's Stride).
struct Stride {
  unsigned Base;
  llvm::APInt C, K;
  bool operator==(const Stride &O) const {
    return Base == O.Base && C == O.C && K == O.K;
  }
};

/// What the prover knows where a block is reached: the operand each held cell
/// of a non-escaped slot holds, the facts, the registers a test against 0
/// shows not 0 (c9's non-null pointers, and integers: Lean's Cond.ne r 0),
/// the bytes from an origin that hold a 0 unless a result says not, the terms
/// an assume read through a held cell gave bytes (null or that many, until
/// NotZero shows them non-null), the comparisons that hold and the numbered
/// terms that do not wrap where a guard is non-null, the byte loaded from or
/// stored to the address in a register with no store or call since, and Where.
struct State {
  std::map<Place, Term> Cells;
  Facts Bounds;
  std::set<unsigned> NotZero;
  std::set<unsigned> Fits;
  std::map<ZeroUnless, Term> CallZeros;
  std::map<unsigned, Term> SizedBy;
  std::vector<GuardedLE> Guarded;
  std::set<std::pair<unsigned, unsigned>> GuardedFits;
  std::map<unsigned, Term> Bytes;
  WhereSets Where;
  /// What is known of the elements of arrays, in no order.
  std::vector<SegmentFact> Segments;
  /// By the name of the offset.
  std::map<unsigned, Stride> Strides;
  /// The registers computed on each way here.
  llvm::BitVector Computed;
  /// The facts alone, at the same place.
  State facts() const {
    State Of;
    Of.Bounds = Bounds;
    Of.Strides = Strides;
    Of.Computed = Computed;
    return Of;
  }
  bool operator==(const State &O) const {
    return Cells == O.Cells && Bounds == O.Bounds && NotZero == O.NotZero &&
           Fits == O.Fits && CallZeros == O.CallZeros && SizedBy == O.SizedBy &&
           Guarded == O.Guarded && GuardedFits == O.GuardedFits &&
           Bytes == O.Bytes && Where == O.Where && Strides == O.Strides &&
           Segments.size() == O.Segments.size() &&
           llvm::all_of(Segments,
                        [&](const SegmentFact &F) {
                          return llvm::is_contained(O.Segments, F);
                        }) &&
           Computed == O.Computed;
  }
  bool operator!=(const State &O) const { return !(*this == O); }
};

static std::optional<Reg> result(const Instruction &I) {
  return std::visit(
      [](const auto &X) -> std::optional<Reg> {
        if constexpr (std::is_same_v<std::decay_t<decltype(X)>, Store> ||
                      std::is_same_v<std::decay_t<decltype(X)>, Assume> ||
                      std::is_same_v<std::decay_t<decltype(X)>, Check>)
          return std::nullopt;
        else
          return X.Result;
      },
      I);
}

/// The prover (safe-c-notes/core-language.md): a state per block (cells of
/// non-escaped fixed-size slots and difference bounds over registers and
/// names), joined where blocks meet and widened at loop heads to the bounds
/// the function's comparisons state. A load of a held cell reads as the held
/// operand. A register's value comes from its defining instruction and the
/// facts in force there; a pointer's is its value: a base and an offset.
class Prover {
  const Function &F;
  const ASTContext &Ctx;
  /// The registers after F's that hold the ZeroPlace count each instruction
  /// that shows or asks for a 0 defines.
  const llvm::DenseMap<const void *, unsigned> Ghosts;
  unsigned NumRegs;
  std::vector<Value> Values;
  std::vector<std::optional<unsigned>> DefinedIn;
  std::vector<std::optional<Term>> Reads;
  std::vector<std::optional<Term>> Converted;
  /// The conversions of a value closer to 0 than what they wrap at: each is 0
  /// where that value is, and nowhere else (Lean's wrap_eq_zero).
  llvm::BitVector KeepsNotZero;
  std::vector<std::optional<Product>> Products;
  /// Divided by the constant By, rounded towards 0.
  struct Quotient {
    Term Divided;
    llvm::APInt By;
    QualType Type;
  };
  /// The quotient each register is, stated where a comparison reads it.
  std::vector<std::optional<Quotient>> Quotients;
  /// Divided, not negative, by the variable By, at least 1.
  struct Share {
    Term Divided;
    unsigned By;
    QualType Type;
  };
  std::vector<std::optional<Share>> Shares;
  /// The numbered term an integer `add` or `sub` register is
  /// stated equal to where it is defined, one per operation, type and operand
  /// terms; each term's operands, and the terms over each variable.
  std::vector<std::optional<unsigned>> NumberedOf;
  std::map<std::tuple<unsigned, void *, std::vector<uint64_t>, unsigned>,
           unsigned>
      Numbers;
  llvm::DenseMap<unsigned, Numbered> NumberedOperands;
  llvm::DenseMap<unsigned, llvm::SmallVector<unsigned, 2>> NumberedOver;
  /// The products that each variable is a factor of, or a factor of a factor.
  llvm::DenseMap<unsigned, llvm::SmallVector<unsigned, 2>> ProductsOver;
  /// The registers that hold each term converted to an integer type.
  llvm::DenseMap<unsigned, llvm::SmallSetVector<unsigned, 2>> ConversionsOf;
  std::vector<AddressOf> Address;
  std::vector<llvm::SmallVector<unsigned, 1>> SlotsOf;
  /// The slot each register is an address within: a slot's address, narrowed
  /// or stepped. An integer that slot addresses give, their difference, has
  /// none.
  std::vector<std::optional<unsigned>> SlotIn;
  std::vector<bool> Escaped;
  /// Whether an address of each slot may outlive the instructions that take a
  /// register with it: a call given one without keeping it does not count.
  std::vector<bool> Retained;
  /// Whether an address of each slot may still be in some pointer after such
  /// an instruction, a pointer to const or a call's result included.
  std::vector<bool> Copied;
  /// The block and the instruction of each store and call that may leave a
  /// copy of each slot's address, a pointer to const included.
  struct Keeper {
    unsigned Block;
    const Instruction *At;
  };
  std::vector<llvm::SmallVector<Keeper, 1>> KeptAt;
  const Instruction *CurInst = nullptr;
  /// The cells (Y, X) of each unsigned X - Y: a difference that does not wrap
  /// has Y <= X, so a join keeps that order.
  std::set<std::pair<Cell, Cell>> Subtracted;
  llvm::DenseSet<unsigned> Tracked;
  std::map<std::pair<unsigned, Place>, unsigned> NameIds;
  std::vector<unsigned> NameBlock;
  std::vector<bool> HasNames;
  /// c10: a join name's value, the hull of the values its join's arms
  /// hold: absent while unset, a pointer value while held, and
  /// std::monostate once dropped for the run.
  llvm::DenseMap<unsigned, Value> NameValues;
  bool NameValuesChanged = false;
  /// Whether each loop is entered at its head alone.
  bool Reducible = false;
  llvm::DenseMap<uint64_t, llvm::SmallVector<llvm::APInt, 4>> Thresholds;
  std::vector<std::optional<State>> In;
  std::vector<unsigned> Changes;
  std::map<std::pair<unsigned, unsigned>, std::optional<State>> Out;
  std::vector<llvm::SmallVector<unsigned, 2>> Preds;
  std::vector<bool> LoopHead;
  std::vector<unsigned> Visited;
  /// The registers defined before each block that it or a later block uses.
  std::vector<llvm::SmallVector<unsigned, 8>> LiveIn;
  /// The slots whose contents each block or a later one may read before it
  /// stores to the whole slot.
  std::vector<llvm::BitVector> SlotsLiveIn;
  /// The slots whose contents reach a check, a branch, a call or another
  /// object, not only the values the slots themselves are given.
  llvm::BitVector SlotsUsed;
  std::optional<State> S;
  unsigned Cur = 0;
  bool Recording = false;
  /// The checks not proven when their block last ran before Recording, and
  /// whether Recording assumes them again though its longer search proves them.
  llvm::DenseSet<const Check *> Assumed;
  bool Repeating = false;
  unsigned Steps = LinearBudget;
  /// The values a branch compares with another value: what a join relates an
  /// index to that starts as a constant.
  llvm::SmallDenseSet<unsigned, 8> Limits;
  struct Shift {
    unsigned Result, Source;
    llvm::APInt K;
    QualType Type;
  };
  llvm::SmallVector<Shift, 4> Pending;
  std::map<std::pair<unsigned, Measure>, unsigned> MeasureIds;
  llvm::DenseMap<unsigned, Measure> MeasureKinds;
  /// The place each block's name is what the block's cell there holds, and the
  /// name each measure is of.
  std::map<unsigned, Place> PlaceOf;
  llvm::DenseMap<unsigned, unsigned> MeasureOf;
  /// The variable that is the address of each slot and each global.
  std::map<std::variant<unsigned, const void *>, unsigned> ObjectIds;
  llvm::DenseMap<unsigned, unsigned> SlotOfName;
  /// The name of the address that block's cells count from where its arms'
  /// pointers count from these addresses, and how many arms it joins.
  std::map<std::pair<unsigned, std::vector<unsigned>>, unsigned> JoinedOrigins;
  llvm::DenseMap<unsigned, size_t> JoinedArms;
  /// What a joined origin is at each arm, Zero where it is what it was.
  llvm::DenseMap<unsigned, std::vector<unsigned>> JoinedFrom;
  /// Two variables are two objects; two string literals may be one, and no
  /// write changes one.
  enum class GlobalKind { Variable, Literal, Other };
  llvm::DenseMap<unsigned, GlobalKind> GlobalNames;
  /// The two pointers each register is the difference in bytes of, where they
  /// count from one address and each is within its bounds.
  std::vector<std::optional<std::pair<PointerValue, PointerValue>>> OneAddress;
  /// The shift each register names, for the thresholds of a comparison with it.
  std::vector<std::optional<Shift>> Shifted;
  /// The operand each call that returns its argument returns.
  llvm::DenseMap<unsigned, Operand> ReturnedFrom;
  llvm::DenseMap<unsigned, std::array<unsigned, 3>> CarriedBounds;
  llvm::DenseSet<unsigned> AddressOffsets;
  /// Where each lower bound that a function may have raised is, from where
  /// the pointer's bounds start.
  llvm::DenseMap<unsigned, unsigned> RaisedLower;
  /// The size a pointer that carries its bounds came with, by the name of
  /// where they start.
  llvm::DenseMap<unsigned, unsigned> CarriedSizes;
  bool ReadsBounds = false;
  /// A condition adds to the pointer whose 0 it states.
  bool MovesZeros = false;
  /// In the block being run, facts from before the last call that hold again
  /// where the call's _Post shows Written, the same of what the call wrote.
  struct KeptByPost {
    SegmentFact Fact, Written;
  };
  llvm::SmallVector<KeptByPost, 2> ByPost;
  /// The function states or checks something of the elements of an array.
  bool ReadsElements = false;
  /// The size of the object or the `narrow` each register starts, which is
  /// where its bytes end.
  llvm::DenseMap<unsigned, Term> EndOf;
  /// For each loop head, the pairs its widening kept a bound of that the state
  /// before did not have: once each, so that the visits end.
  std::vector<std::set<uint64_t>> Entered;
  /// The pairs of a stepped name and the product of a counter that steps with
  /// it whose difference a join took from the arms that enter the loop, as a
  /// guess the later visits and Edge confirm or drop; each is guessed once.
  std::vector<llvm::DenseSet<uint64_t>> Guessed;
  /// The pairs of a stepped name and a counter whose guess did not last.
  std::vector<llvm::DenseSet<uint64_t>> Unrelated;
  /// The sums of a stepped name and the product of a counter that steps the
  /// other way, which stay what they are at the loop's entry, by the name.
  llvm::DenseMap<unsigned, llvm::SmallVector<unsigned, 1>> Balanced;
  /// The long searches that found no proof, so that a later pass does not
  /// repeat them: a clash of two hashes loses a proof and makes none.
  mutable std::set<size_t> FailedLinear;
  /// The numbered terms each block's balanced sums start from.
  llvm::DenseMap<unsigned, llvm::SmallSetVector<unsigned, 2>> StartsFrom;
  /// A balanced sum -> the numbered term it is at its loop's entry.
  llvm::DenseMap<unsigned, unsigned> BalancedFrom;
  /// Block -> the differences P - N * I of a name P that the block's loop steps
  /// by a variable N and its counter I.
  llvm::DenseMap<unsigned, llvm::SmallSetVector<unsigned, 2>> VariableSteps;
  /// For each loop head, how often a pair's bound its widening dropped was
  /// stated again in the visit.
  std::vector<llvm::DenseMap<uint64_t, unsigned>> Dropped;
  /// For each loop head, how often each fact on elements was lost there.
  std::vector<llvm::SmallVector<std::pair<SegmentFact, unsigned>, 0>>
      LostSegments;
  /// For each loop head, the offsets that had a stride and did not keep it.
  std::vector<llvm::DenseSet<unsigned>> LostStrides;
  /// The bounds of an offset with a stride that a widening at a loop head took
  /// from its join once instead of the next threshold, since the head was
  /// entered, as they rose by less than the stride: no step did that, but a
  /// stride that lowered the bound at the entry below the one that the loop's
  /// test states.
  std::vector<llvm::DenseSet<uint64_t>> StrideRaised;
  /// A join added to LostStrides: its loop is run again from its entry, so that
  /// the wrong guess leaves nothing behind.
  bool StrideFailed = false;
  /// What each offset's last stride counted from.
  llvm::DenseMap<unsigned, unsigned> StrideBase;
  /// In the block being run, the comparison X Kind Y + By each
  /// register holds the value of, 1 where it holds and 0 where not, while its
  /// operands are unchanged.
  struct Compared {
    Cmp Kind;
    Term X, Y;
    llvm::APInt By;
  };
  llvm::DenseMap<unsigned, Compared> ComparedBy;
  /// The variables a comparison of the function names.
  llvm::DenseSet<unsigned> ComparedNames;
  /// The joined names that have the thresholds of what an arm holds.
  llvm::DenseSet<uint64_t> Renamed;
  /// The operands of the bitwise and or or the block being run computed as a
  /// value: an and that is not 0 has no operand that is 0, and an or that is 0
  /// has no other.
  struct Combined {
    Arith Kind;
    Term X, Y;
  };
  llvm::DenseMap<unsigned, Combined> CombinedOf;
  llvm::DenseMap<const Check *, Outcome> Outcomes;
  /// The sizes that a join found equal to another arm's: its later visits ask
  /// for that again.
  llvm::SmallDenseSet<unsigned, 2> JoinedSizes;
  /// The most bytes a load or a store of a held cell or field had.
  int64_t WidestHeld = 0;
  const Sema &Sem;
  /// The registers a mask, a shift, a division or a remainder gives a constant
  /// range and no relation to a variable.
  const llvm::BitVector RangeOnly;

public:
  Prover(const Function &F, const Sema &Sem, llvm::BitVector RangeOnly)
      : F(F), Ctx(F.D->getASTContext()), Ghosts(ghostsOf(F)),
        NumRegs(F.Regs.size() + Ghosts.size()), Values(NumRegs),
        DefinedIn(NumRegs), Reads(NumRegs), Converted(NumRegs),
        KeepsNotZero(NumRegs), Products(NumRegs), Quotients(NumRegs),
        Shares(NumRegs), NumberedOf(NumRegs), Address(NumRegs),
        SlotsOf(NumRegs), SlotIn(NumRegs), Escaped(F.Slots.size()),
        Retained(F.Slots.size()), Copied(F.Slots.size()),
        KeptAt(F.Slots.size()), HasNames(F.Blocks.size()), In(F.Blocks.size()),
        Changes(F.Blocks.size()), Preds(F.Blocks.size()),
        LoopHead(F.Blocks.size()), LiveIn(F.Blocks.size()),
        SlotsLiveIn(F.Blocks.size(), llvm::BitVector(F.Slots.size())),
        SlotsUsed(F.Slots.size()), OneAddress(NumRegs), Shifted(NumRegs),
        Entered(F.Blocks.size()), Dropped(F.Blocks.size()),
        LostSegments(F.Blocks.size()), LostStrides(F.Blocks.size()),
        StrideRaised(F.Blocks.size()), Guessed(F.Blocks.size()),
        Unrelated(F.Blocks.size()), Sem(Sem), RangeOnly(std::move(RangeOnly)) {
    for (unsigned R = 0; R < F.NumParams && R < NumRegs; ++R)
      DefinedIn[R] = 0;
  }
  /// Gives R, a pointer that carries its bounds, names for where it is in them
  /// and for their size, where the function reads a pointer's bounds or checks
  /// that one is not below them. The names are R's own: they are forgotten
  /// where R is.
  void carryBounds(State &St, Reg R, QualType Ty) {
    if (!ReadsBounds || !Ty->isPointerTypeWithBounds())
      return;
    auto &[Offset, Size, Origin] = CarriedBounds[R.Id];
    if (!Origin)
      for (unsigned *Name : {&Offset, &Size, &Origin}) {
        *Name = NumRegs + 1 + NameBlock.size();
        NameBlock.push_back(~0u);
      }
    CarriedSizes[Origin] = Size;
    const llvm::APInt None(ProofBits, 0), One(ProofBits, 1),
        Most(ProofBits, SafeCLargestObjectBytes),
        Least = -llvm::APInt(ProofBits, IndexablePastBytes);
    PointerValue Start{exactly(None), Least, {}, ScaledTerm{Size, One}, Origin};
    if (Ty->isBidiIndexablePointerType()) {
      Start.Offset = {};
      Start.OffsetTerms = {ScaledTerm{Offset, One}};
      AddressOffsets.insert(Offset);
    }
    Values[R.Id] = std::move(Start);
    le(St, Term(Least), Term(Size), None);
    le(St, Term(Size), Term(Most), None);
  }
  /// The state at the entry. Where the function computes a pointer's bounds, a
  /// parameter that carries its own counts from the start of its bounds: its
  /// offset is how far its address is from there, and its size is theirs.
  State entry() {
    State St;
    St.Computed.resize(NumRegs + 1);
    St.Computed.set(1, F.NumParams + 1);
    ReadsElements = llvm::any_of(F.Blocks, [](const Block &B) {
      return llvm::any_of(B.Insts, [](const Instruction &I) {
        const auto *A = std::get_if<Assume>(&I);
        const auto *C = std::get_if<Check>(&I);
        return (A && std::holds_alternative<Segment>(A->Fact)) ||
               (C && std::holds_alternative<Segment>(C->Fact));
      });
    });
    MovesZeros = llvm::any_of(F.Blocks, [](const Block &B) {
      return llvm::any_of(B.Insts, [](const Instruction &I) {
        const auto *A = std::get_if<Assume>(&I);
        const auto *C = std::get_if<Check>(&I);
        const Cond *Of = A ? &A->Fact : C ? &C->Fact : nullptr;
        const auto *T = Of ? std::get_if<Terminated>(Of) : nullptr;
        return T && T->Before;
      });
    });
    ReadsBounds = llvm::any_of(F.Blocks, [](const Block &B) {
      return llvm::any_of(B.Insts, [](const Instruction &I) {
        const auto *C = std::get_if<Check>(&I);
        return std::holds_alternative<Bound>(I) ||
               (C && std::holds_alternative<NotBelow>(C->Fact));
      });
    });
    for (unsigned R = 0; R < F.NumParams; ++R) {
      const auto *Of = dyn_cast_if_present<const Decl *>(F.Regs[R].Of);
      if (const auto *D = Of ? dyn_cast<ValueDecl>(Of) : nullptr)
        carryBounds(St, Reg{R}, D->getType());
    }
    return St;
  }
  static bool storesZeroByte(const ASTContext &Ctx, const Store &I) {
    const auto *K = std::get_if<llvm::APSInt>(&I.Value);
    return K && K->isZero() && I.Type->isIntegerType() &&
           sizeOfFixed(Ctx, I.Type) == 1;
  }
  /// The bounds C gives a pointer that may be null, if C says that.
  static const InBounds *boundsOrNull(const Cond &C) {
    const auto *G = std::get_if<When>(&C);
    return G && std::holds_alternative<NonNull>(G->Test)
               ? std::get_if<InBounds>(&G->Then)
               : nullptr;
  }
  /// The string C promises where a test of a call's result against 0 holds,
  /// if C says that.
  static const Terminated *terminatedWhen(const Cond &C) {
    const auto *G = std::get_if<When>(&C);
    return G && std::holds_alternative<Compare>(G->Test)
               ? std::get_if<Terminated>(&G->Then)
               : nullptr;
  }
  /// The comparison C promises where a test of a call's result against 0
  /// holds, if C says that.
  static const Compare *comparedWhen(const Cond &C) {
    const auto *G = std::get_if<When>(&C);
    return G && std::holds_alternative<Compare>(G->Test)
               ? std::get_if<Compare>(&G->Then)
               : nullptr;
  }
  static llvm::DenseMap<const void *, unsigned> ghostsOf(const Function &F) {
    llvm::DenseMap<const void *, unsigned> Of;
    for (const Block &B : F.Blocks)
      for (const Instruction &I : B.Insts) {
        const void *At = nullptr;
        if (const auto *St = std::get_if<Store>(&I);
            St && storesZeroByte(F.D->getASTContext(), *St))
          At = St;
        else if (const auto *A = std::get_if<Assume>(&I);
                 A && std::holds_alternative<Terminated>(A->Fact))
          At = &A->Fact;
        else if (const auto *C = std::get_if<Check>(&I);
                 C && (std::holds_alternative<Terminated>(C->Fact) ||
                       terminatedWhen(C->Fact)))
          At = &C->Fact;
        if (At)
          Of.try_emplace(At, unsigned(F.Regs.size() + Of.size()));
      }
    return Of;
  }

  std::vector<Verdict> run() {
    std::vector<unsigned> PostOrder;
    std::vector<bool> Seen(F.Blocks.size());
    std::vector<std::pair<unsigned, unsigned>> Stack;
    if (!F.Blocks.empty()) {
      Seen[0] = true;
      Stack.push_back({0, 0});
    }
    while (!Stack.empty()) {
      auto &[B, Next] = Stack.back();
      llvm::SmallVector<unsigned, 2> Succ = successors(B);
      if (Next == Succ.size()) {
        PostOrder.push_back(B);
        Stack.pop_back();
        continue;
      }
      unsigned Sc = Succ[Next++];
      if (!Seen[Sc]) {
        Seen[Sc] = true;
        Stack.push_back({Sc, 0});
      }
    }
    std::vector<unsigned> Order(PostOrder.rbegin(), PostOrder.rend());
    std::vector<unsigned> Rank(F.Blocks.size(), ~0u);
    for (unsigned I = 0; I < Order.size(); ++I)
      Rank[Order[I]] = I;
    for (unsigned B : Order)
      for (unsigned Sc : successors(B))
        if (!llvm::is_contained(Preds[Sc], B)) {
          Preds[Sc].push_back(B);
          if (Rank[B] >= Rank[Sc])
            LoopHead[Sc] = true;
        }
    findEscapes();
    findSubtracted();
    Visited = Rank;
    bool Ok = dominanceHolds(Order, Rank);
    if (Ok) {
      findLive(PostOrder);
      Ok = fixpoint(Order, Rank);
    }
    auto OutcomeOf = [&](const Check &C) {
      auto It = Outcomes.find(&C);
      return Ok && It != Outcomes.end() ? It->second : Outcome::Unproven;
    };
    std::vector<Verdict> Verdicts;
    for (const Block &B : F.Blocks)
      for (const Instruction &I : B.Insts)
        if (const auto *C = std::get_if<Check>(&I))
          Verdicts.push_back(
              {C->Kind, C->E, OutcomeOf(*C), C->Atom, C->Element, C->Exit});
    return Verdicts;
  }

private:
  llvm::SmallVector<unsigned, 2> successors(unsigned B) const {
    const Terminator &T = F.Blocks[B].Term;
    if (const auto *Jump = std::get_if<Br>(&T))
      return {Jump->Target};
    if (const auto *Branch = std::get_if<CondBr>(&T))
      return {Branch->Then, Branch->Else};
    return {};
  }

  static llvm::SmallVector<const Operand *, 4> uses(const Instruction &I) {
    llvm::SmallVector<const Operand *, 4> U;
    auto ElementUses = [&](const ElementSpan &Of) {
      U.append({&Of.Array, &Of.Lo, &Of.Hi});
    };
    auto CondUses = [&](auto &Self, const Cond &C) -> void {
      if (const auto *Cm = std::get_if<Compare>(&C)) {
        U.push_back(&Cm->LHS);
        U.push_back(&Cm->RHS);
      } else if (const auto *B = std::get_if<InBounds>(&C)) {
        U.push_back(&B->Pointer);
        U.push_back(&B->Size);
      } else if (const auto *Fits = std::get_if<HasRoom>(&C)) {
        U.push_back(&Fits->Pointer);
        U.push_back(&Fits->Size);
      } else if (const auto *Sum = std::get_if<NoWrap>(&C)) {
        U.push_back(&Sum->LHS);
        U.push_back(&Sum->RHS);
      } else if (const auto *Below = std::get_if<NotBelow>(&C)) {
        U.push_back(&Below->Pointer);
      } else if (const auto *G = std::get_if<When>(&C)) {
        if (const auto *P = std::get_if<NonNull>(&G->Test))
          U.push_back(&P->Pointer);
        else
          Self(Self, std::get<Compare>(G->Test));
        std::visit([&](const auto &Then) { Self(Self, Then); }, G->Then);
      } else if (const auto *Two = std::get_if<Apart>(&C)) {
        U.push_back(&Two->P);
        U.push_back(&Two->Q);
      } else if (const auto *All = std::get_if<Segment>(&C)) {
        ElementUses(All->Of);
        U.push_back(&All->Bound);
      } else {
        const Terminated &T = std::get<Terminated>(C);
        U.push_back(&T.Pointer);
        if (T.Before) {
          U.push_back(&T.Before->Pointer);
          U.push_back(&T.Before->Size);
        }
      }
    };
    if (const auto *X = std::get_if<Op>(&I)) {
      U.push_back(&X->LHS);
      U.push_back(&X->RHS);
    } else if (const auto *X = std::get_if<Narrow>(&I)) {
      U.push_back(&X->Pointer);
      U.push_back(&X->Size);
    } else if (const auto *X = std::get_if<Bound>(&I)) {
      U.push_back(&X->Pointer);
    } else if (const auto *X = std::get_if<Load>(&I)) {
      U.push_back(&X->Address);
    } else if (const auto *X = std::get_if<Length>(&I)) {
      U.push_back(&X->Pointer);
    } else if (const auto *X = std::get_if<Store>(&I)) {
      U.push_back(&X->Address);
      U.push_back(&X->Value);
    } else if (const auto *X = std::get_if<Call>(&I)) {
      for (const Operand &A : X->Args)
        U.push_back(&A);
      if (const auto *Only = std::get_if<OnlyEffects>(&X->Row))
        for (const Effect &E : Only->Effects) {
          if (const auto *O = std::get_if<WritesObject>(&E))
            U.push_back(&O->Address);
          if (const auto *Some = std::get_if<WritesElements>(&E))
            ElementUses(Some->Of);
        }
    } else if (const auto *X = std::get_if<Assume>(&I)) {
      CondUses(CondUses, X->Fact);
    } else if (const auto *X = std::get_if<Check>(&I)) {
      CondUses(CondUses, X->Fact);
    }
    return U;
  }

  /// Lean's escape set (BoundsCore.lean, Esc.Closed): the slots each register
  /// may hold an address derived from, through every arithmetic op (Lean's
  /// ops; a comparison's 0 or 1 holds no address) and narrow, and the
  /// slots such an address leaves by a store, a call or a return.
  void findEscapes() {
    auto Join = [&](unsigned R, const Operand &O) {
      bool Changed = false;
      if (const auto *From = std::get_if<Reg>(&O))
        for (unsigned Sl : SlotsOf[From->Id])
          if (!llvm::is_contained(SlotsOf[R], Sl)) {
            SlotsOf[R].push_back(Sl);
            Changed = true;
          }
      return Changed;
    };
    auto StaysIn = [&](unsigned R, const Operand &O) {
      const auto *From = std::get_if<Reg>(&O);
      if (!From || SlotIn[R] == SlotIn[From->Id])
        return false;
      SlotIn[R] = SlotIn[From->Id];
      return true;
    };
    for (bool Changed = true; Changed;) {
      Changed = false;
      for (const Block &B : F.Blocks)
        for (const Instruction &I : B.Insts) {
          if (const auto *X = std::get_if<SlotAddr>(&I)) {
            SlotIn[X->Result.Id] = X->Slot;
            if (!llvm::is_contained(SlotsOf[X->Result.Id], X->Slot)) {
              SlotsOf[X->Result.Id].push_back(X->Slot);
              Changed = true;
            }
          } else if (const auto *X = std::get_if<Op>(&I);
                     X && std::holds_alternative<Arith>(X->Kind)) {
            Changed |= Join(X->Result.Id, X->LHS);
            Changed |= Join(X->Result.Id, X->RHS);
            const Arith Kind = std::get<Arith>(X->Kind);
            if (X->Type->isPointerType() &&
                (Kind == Arith::Add || Kind == Arith::Sub))
              Changed |= StaysIn(X->Result.Id, X->LHS);
          } else if (const auto *X = std::get_if<Narrow>(&I)) {
            Changed |= Join(X->Result.Id, X->Pointer);
            Changed |= StaysIn(X->Result.Id, X->Pointer);
          } else if (const auto *X = std::get_if<Bound>(&I)) {
            Changed |= Join(X->Result.Id, X->Pointer);
            Changed |= StaysIn(X->Result.Id, X->Pointer);
          } else if (const auto *X = std::get_if<Call>(&I)) {
            for (unsigned K = 0; K < X->Kept.size(); ++K)
              if (X->Kept[K] == ArgAddress::Returned)
                Changed |= Join(X->Result.Id, X->Args[K]);
          }
        }
    }
    std::optional<Keeper> Here;
    auto Leaves = [&](const Operand &O, ArgAddress Use = ArgAddress::Kept) {
      if (const auto *R = std::get_if<Reg>(&O))
        for (unsigned Sl : SlotsOf[R->Id]) {
          Escaped[Sl] = true;
          Retained[Sl] = Retained[Sl] || Use == ArgAddress::Kept;
          Copied[Sl] = Copied[Sl] || Use != ArgAddress::Dropped;
          if (Here && (Use == ArgAddress::Kept || Use == ArgAddress::ReadOnly))
            KeptAt[Sl].push_back(*Here);
        }
    };
    for (unsigned BI = 0; BI < F.Blocks.size(); ++BI) {
      const Block &B = F.Blocks[BI];
      for (const Instruction &I : B.Insts) {
        Here = Keeper{BI, &I};
        if (const auto *X = std::get_if<Store>(&I))
          Leaves(X->Value);
        else if (const auto *X = std::get_if<Call>(&I))
          for (unsigned K = 0; K < X->Args.size(); ++K)
            Leaves(X->Args[K],
                   K < X->Kept.size() ? X->Kept[K] : ArgAddress::Kept);
      }
      Here.reset();
      if (const auto *R = std::get_if<Ret>(&B.Term); R && R->Value)
        Leaves(*R->Value);
    }
  }

  void findSubtracted() {
    std::vector<std::optional<Cell>> From(NumRegs);
    auto CellOf = [&](const Operand &O) -> std::optional<Cell> {
      const auto *R = std::get_if<Reg>(&O);
      return R ? From[R->Id] : std::nullopt;
    };
    llvm::DenseMap<unsigned, unsigned> SlotOf;
    for (const Block &B : F.Blocks)
      for (const Instruction &I : B.Insts)
        if (const auto *A = std::get_if<SlotAddr>(&I)) {
          SlotOf[A->Result.Id] = A->Slot;
        } else if (const auto *L = std::get_if<Load>(&I)) {
          const auto *R = std::get_if<Reg>(&L->Address);
          auto At = R ? SlotOf.find(R->Id) : SlotOf.end();
          if (At != SlotOf.end())
            From[L->Result.Id] = Cell{At->second, Zero, 0,
                                      L->Type.getCanonicalType().getTypePtr()};
        } else if (const auto *X = std::get_if<Op>(&I);
                   X && X->Type->isUnsignedIntegerType()) {
          const auto *K = std::get_if<Arith>(&X->Kind);
          if (K && *K == Arith::Add &&
              std::holds_alternative<llvm::APSInt>(X->RHS))
            From[X->Result.Id] = CellOf(X->LHS);
          std::optional<Cell> L = CellOf(X->LHS), R = CellOf(X->RHS);
          if (K && *K == Arith::Sub && L && R)
            Subtracted.insert({*R, *L});
        }
  }

  /// Whether the instruction that defines V has run on each way to St since
  /// what it reads was last given a value: only then is V what that says.
  bool current(const State &St, unsigned V) const {
    return V == Zero || isName(V) ||
           (V < St.Computed.size() && St.Computed.test(V));
  }
  /// Each register's definition dominates its uses in every reachable block.
  bool dominanceHolds(const std::vector<unsigned> &Order,
                      const std::vector<unsigned> &Rank) const {
    std::vector<unsigned> IDom(F.Blocks.size(), ~0u);
    if (Order.empty())
      return true;
    IDom[Order[0]] = Order[0];
    for (bool Changed = true; Changed;) {
      Changed = false;
      for (unsigned I = 1; I < Order.size(); ++I) {
        unsigned B = Order[I], New = ~0u;
        for (unsigned P : Preds[B]) {
          if (IDom[P] == ~0u)
            continue;
          if (New == ~0u) {
            New = P;
            continue;
          }
          unsigned X = P, Y = New;
          while (X != Y) {
            while (Rank[X] > Rank[Y])
              X = IDom[X];
            while (Rank[Y] > Rank[X])
              Y = IDom[Y];
          }
          New = X;
        }
        if (New != IDom[B]) {
          IDom[B] = New;
          Changed = true;
        }
      }
    }
    auto Dominates = [&](unsigned A, unsigned B) {
      while (true) {
        if (A == B)
          return true;
        if (IDom[B] == B || IDom[B] == ~0u)
          return false;
        B = IDom[B];
      }
    };
    std::vector<std::optional<std::pair<unsigned, int64_t>>> Def(NumRegs);
    for (unsigned R = 0; R < F.NumParams && R < NumRegs; ++R)
      Def[R] = {Order[0], -1};
    for (unsigned B : Order)
      for (unsigned I = 0; I < F.Blocks[B].Insts.size(); ++I)
        if (std::optional<Reg> R = result(F.Blocks[B].Insts[I])) {
          if (Def[R->Id])
            return false;
          Def[R->Id] = {B, int64_t(I)};
        }
    auto Defined = [&](const Operand &O, unsigned B, int64_t At) {
      const auto *R = std::get_if<Reg>(&O);
      if (!R)
        return true;
      if (R->Id >= NumRegs || !Def[R->Id])
        return false;
      auto [DB, DI] = *Def[R->Id];
      return DB == B ? DI < At : Dominates(DB, B);
    };
    for (unsigned B : Order) {
      const Block &Bl = F.Blocks[B];
      for (unsigned I = 0; I < Bl.Insts.size(); ++I)
        for (const Operand *O : uses(Bl.Insts[I]))
          if (!Defined(*O, B, I))
            return false;
      int64_t End = Bl.Insts.size();
      if (const auto *T = std::get_if<CondBr>(&Bl.Term)) {
        if (!Defined(T->Condition.LHS, B, End) ||
            !Defined(T->Condition.RHS, B, End))
          return false;
      } else if (const auto *T = std::get_if<Ret>(&Bl.Term); T && T->Value) {
        if (!Defined(*T->Value, B, End))
          return false;
      }
    }
    return true;
  }

  bool fixpoint(const std::vector<unsigned> &Order,
                const std::vector<unsigned> &Rank) {
    const unsigned Budget = 2 * MaxSweeps * Order.size();
    unsigned Runs = 0;
    std::vector<unsigned> Enclosing(F.Blocks.size(), ~0u);
    Reducible = true;
    for (auto H = Order.rbegin(); Reducible && H != Order.rend(); ++H) {
      if (!LoopHead[*H])
        continue;
      llvm::SmallVector<unsigned, 8> Work;
      for (unsigned P : Preds[*H])
        if (Rank[P] >= Rank[*H] && P != *H)
          Work.push_back(P);
      while (Reducible && !Work.empty()) {
        unsigned X = Work.pop_back_val();
        while (Enclosing[X] != ~0u && Enclosing[X] != *H)
          X = Enclosing[X];
        if (X == *H || Enclosing[X] == *H)
          continue;
        if (Rank[X] < Rank[*H]) {
          Reducible = false;
          break;
        }
        Enclosing[X] = *H;
        llvm::append_range(Work, Preds[X]);
      }
    }
    std::vector<llvm::SmallVector<unsigned, 4>> Body(F.Blocks.size());
    llvm::SmallVector<unsigned, 4> Outermost;
    for (unsigned B : Order)
      (Enclosing[B] == ~0u ? Outermost : Body[Enclosing[B]]).push_back(B);
    auto Settle = [&](auto &Self, unsigned B) -> bool {
      if (!LoopHead[B]) {
        std::optional<State> I =
            B == Order[0] ? std::optional<State>(entry()) : join(B, Preds[B]);
        if (I != In[B]) {
          In[B] = std::move(I);
          ++Changes[B];
        }
        runBlock(B);
        return ++Runs <= Budget;
      }
      llvm::SmallVector<unsigned, 2> Entry;
      for (unsigned P : Preds[B])
        if (Rank[P] < Rank[B])
          Entry.push_back(P);
      auto Enter = [&] {
        Dropped[B].clear();
        LostSegments[B].clear();
        StrideRaised[B].clear();
        Guessed[B].clear();
        Unrelated[B].clear();
        VariableSteps.erase(B);
        return join(B, Entry);
      };
      std::optional<State> I = Enter();
      const unsigned RunsBefore = Runs;
      bool NamesMoved = false;
      for (unsigned VisitChanges = 0;;) {
        if (I != In[B]) {
          In[B] = std::move(I);
          ++Changes[B];
          ++VisitChanges;
        }
        runBlock(B);
        if (++Runs > Budget)
          return false;
        for (unsigned M : Body[B])
          if (!Self(Self, M))
            return false;
        NewlyNamed.clear();
        StrideFailed = false;
        I = join(B, Preds[B]);
        if (StrideFailed) {
          Entered[B].clear();
          Runs = RunsBefore;
          I = Enter();
          VisitChanges = 0;
          continue;
        }
        if (I && In[B] && VisitChanges >= 2)
          I = widenAt(B, *In[B], std::move(*I));
        bool Moved = std::exchange(NameValuesChanged, false);
        NamesMoved |= Moved;
        if (!Moved && I == In[B]) {
          NameValuesChanged = NamesMoved;
          return true;
        }
      }
    };
    auto SettleAll = [&] {
      Runs = 0;
      if (Reducible)
        for (unsigned B : Outermost)
          if (!Settle(Settle, B))
            break;
    };
    SettleAll();
    unsigned Rounds = 0;
    for (unsigned Sweep = 0;; ++Sweep) {
      if (Sweep == MaxSweeps)
        return false;
      bool Changed = false;
      for (unsigned B : Order) {
        NewlyNamed.clear();
        std::optional<State> I =
            B == Order[0] ? std::optional<State>(entry()) : join(B, Preds[B]);
        if (I && LoopHead[B] && In[B] && Changes[B] >= 2)
          I = widenAt(B, *In[B], std::move(*I));
        if (I != In[B]) {
          In[B] = std::move(I);
          ++Changes[B];
          Changed = true;
        }
        Changed |= runBlock(B);
      }
      Changed |= std::exchange(NameValuesChanged, false);
      if (Changed)
        continue;
      if (!std::exchange(WantsMore, false) || Rounds++ == WantedRounds)
        break;
      SettleAll();
      Sweep = 0;
    }
    Recording = true;
    if (recorded())
      return true;
    Repeating = true;
    return !Assumed.empty() && recorded();
  }

  /// Runs each block from its state until no edge's state changes, for the
  /// verdicts; whether each edge then holds.
  bool recorded() {
    for (unsigned Pass = 0; Pass < 3; ++Pass) {
      bool Changed = false;
      for (unsigned B = 0; B < F.Blocks.size(); ++B)
        Changed |= runBlock(B);
      if (!Changed)
        return edgesHold();
    }
    return false;
  }

  bool isName(unsigned V) const { return V > NumRegs; }
  bool isNameOf(unsigned B, const Term &T) const {
    const auto *V = std::get_if<unsigned>(&T);
    return V && isName(*V) && NameBlock[*V - NumRegs - 1] == B;
  }
  /// W and every operand W's numbered term reaches, each once.
  llvm::SmallVector<unsigned, 4> reached(unsigned W) const {
    llvm::SmallVector<unsigned, 4> Out{W};
    for (unsigned I = 0; I < Out.size(); ++I)
      if (auto It = NumberedOperands.find(Out[I]); It != NumberedOperands.end())
        for (const Term &T : {It->second.X, Term(It->second.Y)})
          if (const auto *U = std::get_if<unsigned>(&T);
              U && !llvm::is_contained(Out, *U))
            Out.push_back(*U);
    return Out;
  }
  /// V is a name of B, or a numbered term over one.
  bool boundToNameOf(unsigned B, unsigned V) const {
    return llvm::any_of(reached(V),
                        [&](unsigned U) { return isNameOf(B, Term(U)); });
  }
  unsigned measureName(unsigned N, Measure M) {
    auto [It, New] = MeasureIds.try_emplace(
        {N, M}, unsigned(NumRegs + 1 + NameBlock.size()));
    if (New)
      NameBlock.push_back(NameBlock[N - NumRegs - 1]);
    MeasureKinds[It->second] = M;
    return It->second;
  }
  /// Swaps X and Y where K allows it and Y is numbered first.
  static void sortOperands(Arith K, Term &X, unsigned &Y) {
    if (auto *XV = std::get_if<unsigned>(&X); XV && K != Arith::Sub && Y < *XV)
      std::swap(*XV, Y);
  }
  static std::tuple<unsigned, void *, std::vector<uint64_t>, unsigned>
  numberKey(Arith K, QualType Ty, Term X, unsigned Y) {
    sortOperands(K, X, Y);
    std::vector<uint64_t> XKey;
    if (const auto *C = std::get_if<llvm::APInt>(&X)) {
      XKey.push_back(1);
      XKey.insert(XKey.end(), C->getRawData(),
                  C->getRawData() + C->getNumWords());
    } else {
      XKey = {0, std::get<unsigned>(X)};
    }
    return {unsigned(K), Ty.getCanonicalType().getAsOpaquePtr(), XKey, Y};
  }
  /// The numbered term X K Y in type Ty: the same one for Y K X where the order
  /// of the operands does not matter.
  unsigned numbered(Arith K, QualType Ty, Term X, unsigned Y) {
    sortOperands(K, X, Y);
    auto [It, New] = Numbers.try_emplace(
        numberKey(K, Ty, X, Y), unsigned(NumRegs + 1 + NameBlock.size()));
    unsigned N = It->second;
    if (New) {
      NameBlock.push_back(~0u);
      NumberedOperands[N] = {K, Ty, X, Y};
      const auto *XV = std::get_if<unsigned>(&X);
      if (XV)
        NumberedOver[*XV].push_back(N);
      if (!XV || Y != *XV)
        NumberedOver[Y].push_back(N);
      if (K == Arith::Mul) {
        llvm::SmallVector<unsigned, 8> Factors{Y};
        if (XV)
          Factors.push_back(*XV);
        for (unsigned I = 0; I < Factors.size(); ++I) {
          const unsigned V = Factors[I];
          if (llvm::is_contained(ProductsOver[V], N))
            continue;
          ProductsOver[V].push_back(N);
          auto Of = NumberedOperands.find(V);
          if (Of == NumberedOperands.end() || Of->second.Kind != Arith::Mul)
            continue;
          Factors.push_back(Of->second.Y);
          if (const auto *W = std::get_if<unsigned>(&Of->second.X))
            Factors.push_back(*W);
        }
      }
    }
    return N;
  }
  unsigned objectName(std::variant<unsigned, const void *> Object) {
    auto [It, New] =
        ObjectIds.try_emplace(Object, unsigned(NumRegs + 1 + NameBlock.size()));
    if (New) {
      NameBlock.push_back(~0u);
      if (const auto *Sl = std::get_if<unsigned>(&Object))
        SlotOfName[It->second] = *Sl;
    }
    return It->second;
  }
  /// The address the pointers of a cell count from at the start of block B:
  /// Of[I] where B is entered by its arm I, or what it was where Of[I] is Zero.
  unsigned joinedOrigin(unsigned B, std::vector<unsigned> Of) {
    auto [It, New] = JoinedOrigins.try_emplace(
        {B, std::move(Of)}, unsigned(NumRegs + 1 + NameBlock.size()));
    if (New) {
      NameBlock.push_back(B);
      JoinedArms[It->second] = It->first.second.size();
      JoinedFrom[It->second] = It->first.second;
    }
    return It->second;
  }
  static const PointerValue *boundsIn(const Value &V) {
    const auto *M = std::get_if<MaybeNull>(&V);
    return M ? &M->Bounds : std::get_if<PointerValue>(&V);
  }
  static bool startsAt(const Value &V) {
    const auto *P = std::get_if<PointerValue>(&V);
    return P && atStart(*P);
  }
  static bool atStart(const PointerValue &P) {
    return P.OffsetTerms.empty() && P.Offset.Lo && P.Offset.Hi &&
           P.Offset.Lo->isZero() && P.Offset.Hi->isZero();
  }
  /// The variable T's offset counts from: T itself at offset 0.
  static std::optional<unsigned> originOf(const Term &T,
                                          const PointerValue &P) {
    if (P.Origin)
      return P.Origin;
    const auto *V = std::get_if<unsigned>(&T);
    if (V && atStart(P))
      return *V;
    return std::nullopt;
  }
  /// P's offset is how far its address is from where P counts from: it is in
  /// near them, so that its address did not wrap, it is at an end of them, or
  /// it is where a pointer that carries its bounds is.
  bool isAddressOffset(const State &St, const PointerValue &P) const {
    if (atStart(P) || (P.SizeTerm && P.OffsetTerms.size() == 1 &&
                       P.OffsetTerms.front() == *P.SizeTerm))
      return true;
    if (P.OffsetTerms.size() == 1 && P.OffsetTerms.front().K.isOne())
      if (const auto *V = std::get_if<unsigned>(&P.OffsetTerms.front().T);
          V && AddressOffsets.count(*V))
        return true;
    return isNear(St, P);
  }
  /// The values of two pointers that count from one address, each at the
  /// distance its offset says: they are ordered, and as far apart, as their
  /// offsets.
  std::optional<std::pair<PointerValue, PointerValue>>
  fromOneAddress(const State &St, const Term &X, const Term &Y) const {
    Value XV = valueOf(St, X), YV = valueOf(St, Y);
    const PointerValue *XP = boundsIn(XV), *YP = boundsIn(YV);
    if (!XP || !YP)
      return std::nullopt;
    std::optional<unsigned> Origin = originOf(X, *XP);
    if (!Origin || Origin != originOf(Y, *YP) || !isAddressOffset(St, *XP) ||
        !isAddressOffset(St, *YP))
      return std::nullopt;
    return std::pair(*XP, *YP);
  }
  /// Before is a count of bytes from a pointer that is not below its bounds.
  bool startsBefore(const InBounds &Before) const {
    const Value V = value(Before.Pointer);
    const auto *P = std::get_if<PointerValue>(&V);
    const std::optional<Term> Bytes = term(Before.Size);
    const llvm::APInt None(ProofBits, 0);
    return P && Bytes && notBelow(*S, *P) &&
           provesAtMost(*S, Term(None), *Bytes, None);
  }
  /// A byte S holds between Pointer's address and its end is 0 (Lean's
  /// terminated_at).
  bool endsAtHeldZero(const Operand &Pointer) const {
    const std::optional<Term> P = term(Pointer);
    if (!P || std::holds_alternative<MaybeNull>(value(Pointer)))
      return false;
    const llvm::APInt One(ProofBits, 1);
    return llvm::any_of(S->Bytes, [&](const auto &Held) {
      const std::optional<Term> From = term(Reg{Held.first - 1});
      const Interval Is = ends(*S, Held.second);
      if (!Is.Lo || !Is.Hi || !Is.Lo->isZero() || !Is.Hi->isZero() || !From)
        return false;
      auto Of = fromOneAddress(*S, *P, *From);
      if (!Of)
        return false;
      auto &[Start, At] = *Of;
      const std::optional<Measured> SO = measured(*S, Start, Measure::Offset,
                                                  One),
                                    AO = measured(*S, At, Measure::Offset, One);
      if (!SO || !AO)
        return false;
      Linear Before;
      Before.add(SO->Base, One);
      Before.add(AO->Base, -One);
      Before.C += SO->Shift - AO->Shift;
      At.Size = Start.Size;
      At.SizeTerm = Start.SizeTerm;
      At.MayHoldMore = Start.MayHoldMore;
      return notBelow(*S, Start) && provesLinear(*S, Before) &&
             within(*S, At, One);
    });
  }
  /// X K Y, of type Ty, between the integers X and Y, the pointer X and null,
  /// or the offsets of two pointers that count from one address.
  std::optional<Compared> compared(Cmp K, QualType Ty, const Term &X,
                                   const Term &Y) const {
    if (Ty->isIntegralOrEnumerationType() ||
        (Ty->isPointerType() && testedAgainstZero(K, X, Y)))
      return Compared{K, X, Y, llvm::APInt(ProofBits, 0)};
    if (!Ty->isPointerType())
      return std::nullopt;
    auto Of = fromOneAddress(*S, X, Y);
    if (!Of)
      return std::nullopt;
    for (const llvm::APInt &Unit :
         {unitOf(Ty.getTypePtr()), llvm::APInt(ProofBits, 1)}) {
      std::optional<Measured> XO = measured(*S, Of->first, Measure::Offset,
                                            Unit),
                              YO = measured(*S, Of->second, Measure::Offset,
                                            Unit);
      if (XO && YO)
        return Compared{K, XO->Base, YO->Base, YO->Shift - XO->Shift};
    }
    return std::nullopt;
  }
  /// P's offset or size as Measured units of Unit bytes, where its terms state
  /// it: at most one variable, whose bytes are Unit times a term.
  std::optional<Measured> measured(const State &St, const PointerValue &P,
                                   Measure M, const llvm::APInt &Unit) const {
    llvm::SmallVector<ScaledTerm, 2> Terms;
    if (M == Measure::Size) {
      Terms = {P.SizeTerm ? *P.SizeTerm : ScaledTerm{P.Size}};
    } else if (!P.OffsetTerms.empty()) {
      Terms = P.OffsetTerms;
    } else {
      if (!P.Offset.Lo || !P.Offset.Hi || *P.Offset.Lo != *P.Offset.Hi)
        return std::nullopt;
      Terms = {ScaledTerm{*P.Offset.Lo}};
    }
    llvm::APInt Constant(ProofBits, 0);
    std::optional<Term> Base;
    for (const ScaledTerm &T : Terms) {
      if (const auto *K = std::get_if<llvm::APInt>(&T.T)) {
        Constant += *K * T.K;
        continue;
      }
      if (Base)
        return std::nullopt;
      Term Of = T.T;
      llvm::APInt K = T.K;
      while (const Product *By = exactProduct(St, Of)) {
        if (K == Unit && !By->K.isOne())
          break;
        Of = By->Factor;
        K *= By->K;
      }
      if (K != Unit)
        return std::nullopt;
      Base = Of;
    }
    if (!Constant.srem(Unit).isZero())
      return std::nullopt;
    llvm::APInt Shift = Constant.sdiv(Unit);
    if (!Base)
      return Measured{Shift, llvm::APInt(ProofBits, 0)};
    if (const auto *K = std::get_if<llvm::APInt>(&*Base))
      return Measured{*K + Shift, llvm::APInt(ProofBits, 0)};
    return Measured{*Base, Shift};
  }
  /// The range of the product in type Ty of values in X and Y, where it does
  /// not wrap.
  std::optional<Interval> productRange(QualType Ty, const Interval &X,
                                       const Interval &Y) const {
    const std::optional<Interval> Range = typeRange(Ctx, Ty);
    if (!Range || !X.Lo || !X.Hi || !Y.Lo || !Y.Hi || !fitsFact(*X.Lo) ||
        !fitsFact(*X.Hi) || !fitsFact(*Y.Lo) || !fitsFact(*Y.Hi))
      return std::nullopt;
    const auto [Least, Most] = std::minmax(
        {*X.Lo * *Y.Lo, *X.Lo * *Y.Hi, *X.Hi * *Y.Lo, *X.Hi * *Y.Hi},
        [](const auto &A, const auto &B) { return A.slt(B); });
    if (Least.slt(*Range->Lo) || Most.sgt(*Range->Hi))
      return std::nullopt;
    return Interval{Least, Most};
  }
  /// The range of the product Of in St, where it does not wrap in its type.
  std::optional<Interval> productRange(const State &St,
                                       const Numbered &Of) const {
    const Interval Y = ends(St, Term(Of.Y));
    if (!Y.Lo || !Y.Hi)
      return std::nullopt;
    const auto *K = std::get_if<llvm::APInt>(&Of.X);
    if (!K)
      return productRange(Of.Type, ends(St, Of.X), Y);
    const std::optional<Interval> Range = typeRange(Ctx, Of.Type);
    if (!Range || !fitsFact(*K))
      return std::nullopt;
    Interval Is{*K * *Y.Lo, *K * *Y.Hi};
    if (Is.Lo->slt(*Range->Lo) || Is.Hi->sgt(*Range->Hi))
      return std::nullopt;
    return Is;
  }
  /// The range of a value, signed or unsigned, of at most Ty's size that is
  /// From more than By modulo that size, where the range is not below 0 (Lean's
  /// balanced_step).
  std::optional<Interval>
  steppedRange(QualType Ty, const Interval &From,
               const std::optional<Interval> &By) const {
    const std::optional<Interval> Range = typeRange(Ctx, Ty);
    if (!Range || !From.Lo || !From.Hi || !By)
      return std::nullopt;
    const Interval Is = add(From, *By);
    if (Is.Lo->isNegative() || Is.Hi->sgt(*Range->Hi))
      return std::nullopt;
    return Is;
  }
  /// The range in St of the name V, where V steps by a variable.
  std::optional<Interval> steppedRange(const State &St, unsigned V) const {
    const unsigned B = NameBlock[V - NumRegs - 1];
    const auto Steps = B == ~0u ? VariableSteps.end() : VariableSteps.find(B);
    if (Steps == VariableSteps.end())
      return std::nullopt;
    for (unsigned T : Steps->second) {
      const Numbered &Less = NumberedOperands.find(T)->second;
      if (Less.X != Term(V))
        continue;
      if (const std::optional<Interval> Is = steppedRange(
              Less.Type, ends(St, Term(T)),
              productRange(St, NumberedOperands.find(Less.Y)->second)))
        return Is;
    }
    return std::nullopt;
  }
  /// The variable that Is is the name P plus, or minus, in St, where that sum
  /// or difference does not wrap.
  std::optional<unsigned> stepOf(const State &St, const Measured &Is,
                                 unsigned P, Arith Kind) const {
    const auto *V = std::get_if<unsigned>(&Is.Base);
    if (!V || !Is.Shift.isZero())
      return std::nullopt;
    const auto Op = NumberedOperands.find(numberedAs(St, Term(*V)));
    if (Op == NumberedOperands.end() || Op->second.Kind != Kind)
      return std::nullopt;
    const auto *X = std::get_if<unsigned>(&Op->second.X);
    const unsigned Y = Op->second.Y;
    LinearSearch Search;
    if (!X || (*X != P && (Kind == Arith::Sub || Y != P)) ||
        !exact(St, Op->second, SaidSteps, Search))
      return std::nullopt;
    return numberedAs(St, Term(*X == P ? Y : *X));
  }
  /// The variables M is a constant step from in St, each with the step.
  llvm::SmallVector<std::pair<unsigned, llvm::APInt>, 2>
  steps(const State &St, const Measured &M) const {
    const unsigned V = std::get<unsigned>(M.Base);
    llvm::SmallVector<std::pair<unsigned, llvm::APInt>, 2> Out{{V, M.Shift}};
    if (!isName(V) && Shifted[V - 1]) {
      const llvm::APInt &By = Shifted[V - 1]->K;
      Term From = through(Term(Shifted[V - 1]->Source));
      if (const auto *W = std::get_if<unsigned>(&From);
          W && provesLE(St, Term(V), From, By) &&
          provesLE(St, From, Term(V), -By))
        Out.push_back({*W, M.Shift + By});
    }
    if (auto Of = ConversionsOf.find(V); Of != ConversionsOf.end())
      for (unsigned W : Of->second)
        if (equal(St, V, W))
          Out.push_back({W, M.Shift});
    return Out;
  }
  /// X K Y in type Ty as a term St knows plus a constant: from the numbered
  /// term over the operands, or over what each is a constant step from
  /// (Lean's carried_sum, carried_difference).
  std::optional<Measured> carried(const State &St, Arith K, QualType Ty,
                                  const Measured &X, const Measured &Y) const {
    std::optional<Interval> Range = typeRange(Ctx, Ty);
    if (!Range || !Range->Lo || !Range->Hi)
      return std::nullopt;
    auto Fits = [&](const Measured &M) -> std::optional<Measured> {
      if (const auto *C = std::get_if<llvm::APInt>(&M.Base)) {
        llvm::APInt At = *C + M.Shift;
        if (At.slt(*Range->Lo) || At.sgt(*Range->Hi))
          return std::nullopt;
        return Measured{At, llvm::APInt(ProofBits, 0)};
      }
      unsigned V = std::get<unsigned>(M.Base);
      const std::optional<Interval> Is = rangeIn(St, V);
      if (!Is || (*Is->Lo + M.Shift).slt(*Range->Lo) ||
          (*Is->Hi + M.Shift).sgt(*Range->Hi))
        return std::nullopt;
      return M;
    };
    auto Constant = [&](const Measured &M) -> std::optional<llvm::APInt> {
      if (const auto *C = std::get_if<llvm::APInt>(&M.Base))
        return *C + M.Shift;
      std::optional<llvm::APInt> L = lo(St, std::get<unsigned>(M.Base)),
                                 H = hi(St, std::get<unsigned>(M.Base));
      return L && H && *L == *H ? std::optional(*L + M.Shift) : std::nullopt;
    };
    const std::optional<llvm::APInt> CX = Constant(X), CY = Constant(Y);
    if (K == Arith::Mul && (!CX || !fitsFact(*CX)))
      return std::nullopt;
    if (CY && K == Arith::Mul)
      return Fits({*CX * *CY, llvm::APInt(ProofBits, 0)});
    if (CY)
      return Fits({X.Base, K == Arith::Add ? X.Shift + *CY : X.Shift - *CY});
    if (CX && K == Arith::Add)
      return Fits({Y.Base, Y.Shift + *CX});
    if (CX && K != Arith::Mul)
      return std::nullopt;
    if (K == Arith::Mul) {
      for (const auto &[V, By] : steps(St, Y))
        if (auto It = Numbers.find(numberKey(K, Ty, *CX, V));
            It != Numbers.end()) {
          const Measured Is{It->second, *CX * By};
          const std::optional<llvm::APInt> L = lo(St, V), H = hi(St, V);
          auto InRange = [&](const llvm::APInt &At) {
            return At.sge(*Range->Lo) && At.sle(*Range->Hi);
          };
          if (By.isZero() ||
              (L && H && InRange(*CX * *L) && InRange(*CX * *H) &&
               InRange(*CX * (*L + By)) && InRange(*CX * (*H + By))))
            return Is;
        }
      return std::nullopt;
    }
    for (const auto &[XV, XBy] : steps(St, X))
      for (const auto &[YV, YBy] : steps(St, Y))
        if (auto It = Numbers.find(numberKey(K, Ty, Term(XV), YV));
            It != Numbers.end()) {
          Measured Is{It->second, K == Arith::Add ? XBy + YBy : XBy - YBy};
          if (Is.Shift.isZero())
            return Is;
          if (std::optional<Measured> M = Fits(Is))
            return M;
        }
    return std::nullopt;
  }
  /// The size of what a pointer of type Ty points to, 1 where it has none.
  llvm::APInt unitOf(const Type *Ty) const {
    uint64_t Bytes =
        Ty && Ty->isPointerType() ? sizeOfFixed(Ctx, Ty->getPointeeType()) : 0;
    return llvm::APInt(ProofBits, Bytes ? Bytes : 1);
  }
  /// A name's value P with its offset and size read from St's facts on the
  /// terms that state them.
  PointerValue measuredIn(const State &St, PointerValue P) const {
    auto Least = [&](const ScaledTerm &T) -> std::optional<llvm::APInt> {
      std::optional<llvm::APInt> L = lo(St, std::get<unsigned>(T.T));
      return L ? std::optional(*L * T.K) : std::nullopt;
    };
    if (!P.OffsetTerms.empty()) {
      const ScaledTerm &T = P.OffsetTerms.front();
      std::optional<llvm::APInt> H = hi(St, std::get<unsigned>(T.T));
      P.Offset = {Least(T), H ? std::optional(*H * T.K) : std::nullopt};
    }
    if (P.SizeTerm) {
      std::optional<llvm::APInt> L = Least(*P.SizeTerm);
      P.Size = L ? *L : -llvm::APInt(ProofBits, IndexablePastBytes);
    }
    return P;
  }
  unsigned nameFor(unsigned B, const Place &C) {
    auto [It, New] =
        NameIds.try_emplace({B, C}, unsigned(NumRegs + 1 + NameBlock.size()));
    if (New) {
      NameBlock.push_back(B);
      HasNames[B] = true;
    }
    return It->second;
  }

  std::optional<llvm::APInt> hi(const State &St, unsigned V) const {
    if (V == Zero)
      return llvm::APInt(ProofBits, 0);
    std::optional<llvm::APInt> H;
    if (!isName(V))
      if (const auto *I = std::get_if<Interval>(&Values[V - 1]))
        H = I->Hi;
    if (std::optional<llvm::APInt> C = boundOf(St.Bounds, V, Zero)) {
      llvm::APInt Fact = *C;
      if (!H || Fact.slt(*H))
        H = Fact;
    }
    return H;
  }
  std::optional<llvm::APInt> lo(const State &St, unsigned V) const {
    if (V == Zero)
      return llvm::APInt(ProofBits, 0);
    std::optional<llvm::APInt> L;
    if (!isName(V))
      if (const auto *I = std::get_if<Interval>(&Values[V - 1]))
        L = I->Lo;
    if (std::optional<llvm::APInt> C = boundOf(St.Bounds, Zero, V)) {
      llvm::APInt Fact = -*C;
      if (!L || L->slt(Fact))
        L = Fact;
    }
    return L;
  }

  std::optional<Term> term(const Operand &O) const {
    if (const auto *R = std::get_if<Reg>(&O)) {
      if (Reads[R->Id])
        return *Reads[R->Id];
      return R->Id + 1;
    }
    if (std::optional<llvm::APInt> C = widen(std::get<llvm::APSInt>(O)))
      return Term(*C);
    return std::nullopt;
  }
  Value valueOf(const State &St, const Term &T) const {
    if (const auto *K = std::get_if<llvm::APInt>(&T))
      return exactly(*K);
    unsigned V = std::get<unsigned>(T);
    const Value *Known = nullptr;
    if (!isName(V))
      Known = &Values[V - 1];
    else if (auto It = NameValues.find(V); It != NameValues.end())
      Known = &It->second;
    if (Known)
      if (const auto *P = std::get_if<PointerValue>(Known))
        return isName(V) ? measuredIn(St, *P) : *P;
    if (Known)
      if (const auto *M = std::get_if<MaybeNull>(Known)) {
        PointerValue P = isName(V) ? measuredIn(St, M->Bounds) : M->Bounds;
        for (unsigned G : M->Guards)
          if (St.NotZero.count(G))
            return P;
        return MaybeNull{std::move(P), M->Guards, M->FromNull};
      }
    std::optional<llvm::APInt> L = lo(St, V), H = hi(St, V);
    bool Null = L && H && L->isZero() && H->isZero();
    if (auto It = St.SizedBy.find(V); It != St.SizedBy.end() && !Null)
      if (std::optional<PointerValue> P = boundsOf(St, It->second)) {
        if (St.NotZero.count(V))
          return *P;
        return MaybeNull{
            std::move(*P), {V}, exactly(llvm::APInt(ProofBits, 0))};
      }
    if (!L && !H &&
        (isName(V) || !std::holds_alternative<Interval>(Values[V - 1])))
      return {};
    return Interval{L, H};
  }
  Value value(const Operand &O) const {
    std::optional<Term> T = term(O);
    return T && S ? valueOf(*S, *T) : Value();
  }

  /// Adds V's own bounds to St's facts; false if they contradict them.
  bool seed(State &St, unsigned V) {
    Tracked.insert(V);
    if (V == Zero || isName(V))
      return true;
    const auto *I = std::get_if<Interval>(&Values[V - 1]);
    if (!I)
      return true;
    if (I->Hi && fitsFact(*I->Hi) && !addBound(St.Bounds, V, Zero, *I->Hi))
      return false;
    if (I->Lo && fitsFact(*I->Lo) && !addBound(St.Bounds, Zero, V, -*I->Lo))
      return false;
    return true;
  }

  /// Adds X - Y <= C to St; false if St becomes contradictory.
  bool le(State &St, const Term &X, const Term &Y, const llvm::APInt &C) {
    const auto *KX = std::get_if<llvm::APInt>(&X);
    const auto *KY = std::get_if<llvm::APInt>(&Y);
    if (KX && KY)
      return (*KX - *KY).sle(C);
    unsigned VX = KX ? Zero : std::get<unsigned>(X);
    unsigned VY = KY ? Zero : std::get<unsigned>(Y);
    llvm::APInt N = C;
    if (KY)
      N += *KY;
    if (KX)
      N -= *KX;
    if (VX == VY)
      return !N.isNegative();
    if (VY == Zero) {
      std::optional<llvm::APInt> L = lo(St, VX), H = hi(St, VX);
      if (L && N.slt(*L))
        return false;
      if (H && H->sle(N))
        return true;
    } else if (VX == Zero) {
      std::optional<llvm::APInt> L = lo(St, VY), H = hi(St, VY);
      if (H && (-N).sgt(*H))
        return false;
      if (L && (-N).sle(*L))
        return true;
    } else if (!seed(St, VX) || !seed(St, VY)) {
      return false;
    }
    if (!fitsFact(N))
      return true;
    Tracked.insert(VX);
    Tracked.insert(VY);
    return addBound(St.Bounds, VX, VY, N);
  }
  /// What V converts, where that is 0 only where V is.
  std::optional<unsigned> convertedNotZero(const State &St, unsigned V) const {
    if (V == Zero || isName(V) || !KeepsNotZero.test(V - 1) || !current(St, V))
      return std::nullopt;
    const auto *From = std::get_if<unsigned>(&*Converted[V - 1]);
    return From ? std::optional(*From) : std::nullopt;
  }
  bool isNotZero(const State &St, unsigned V) const {
    const llvm::APInt None(ProofBits, 0);
    const std::optional<llvm::APInt> L = lo(St, V), H = hi(St, V);
    return St.NotZero.count(V) || (L && L->sgt(None)) || (H && H->slt(None));
  }
  /// What a bound that keeps T from 0 says of the value T converts; false if it
  /// contradicts St.
  bool notZeroConverted(State &St, const Term &T) {
    const auto *V = std::get_if<unsigned>(&T);
    const std::optional<unsigned> From =
        V ? convertedNotZero(St, *V) : std::nullopt;
    return !From || St.NotZero.count(*From) || !isNotZero(St, *V) ||
           notZero(St, *V);
  }
  /// St with V tested not 0: V and, where V may be null or in bounds, its
  /// guards join NotZero, and the comparisons guarded by any of them hold
  /// (Cond.when_test, Test.nonnull_of_ne, Test.nonnull_of_bounds); false if
  /// they contradict St.
  bool notZero(State &St, unsigned V) {
    llvm::SmallVector<unsigned, 2> Shown{V};
    Value Before = valueOf(St, Term(V));
    if (const auto *M = std::get_if<MaybeNull>(&Before);
        M && M->nullOrInBounds() && current(St, V))
      Shown.append(M->Guards.begin(), M->Guards.end());
    for (std::optional<unsigned> From = convertedNotZero(St, V); From;
         From = convertedNotZero(St, *From))
      Shown.push_back(*From);
    St.NotZero.insert(Shown.begin(), Shown.end());
    for (const auto &[Guard, N] : St.GuardedFits)
      if (llvm::is_contained(Shown, Guard) && !fits(St, N))
        return false;
    for (const GuardedLE &G : St.Guarded)
      if (llvm::is_contained(Shown, G.Guard) &&
          !compare(St, Cmp::Le, G.LHS, G.RHS))
        return false;
    return true;
  }
  /// The numbered term N does not wrap in St; false if St becomes
  /// contradictory.
  bool fits(State &St, unsigned N) {
    St.Fits.insert(N);
    return NumberedOperands.find(N)->second.Kind != Arith::Mul ||
           positive(St, N);
  }
  /// What a quotient D's divisor times D is, against what was divided, stated
  /// in St; false if St becomes contradictory.
  bool divides(State &St, const Term &D) {
    const auto *V = std::get_if<unsigned>(&D);
    if (!V || *V == Zero || isName(*V) || !Quotients[*V - 1] ||
        !current(St, *V))
      return true;
    const Quotient &Of = *Quotients[*V - 1];
    const Term Whole(numbered(Arith::Mul, Of.Type, Of.By, *V));
    const llvm::APInt None(ProofBits, 0), One(ProofBits, 1);
    const bool RoundsDown = provesLE(St, Term(None), Of.Divided, None) ||
                            provesLE(St, Term(One), D, None);
    return le(St, Whole, Of.Divided, RoundsDown ? None : Of.By - 1) &&
           le(St, Of.Divided, Whole, Of.By - 1);
  }
  /// Where Q is what the variable W divides and 0 <= X <= Q in St, X * W is at
  /// most what was divided, so it does not wrap (Lean's quotient_fits); false
  /// if St becomes contradictory.
  bool shares(State &St, const Term &X, const Term &Q) {
    const auto *V = std::get_if<unsigned>(&Q);
    const auto *Of = std::get_if<unsigned>(&X);
    const llvm::APInt None(ProofBits, 0);
    if (!V || !Of || *Of == Zero || *V == Zero || isName(*V) ||
        !Shares[*V - 1] || !current(St, *V) || !provesLE(St, X, Q, None) ||
        !provesLE(St, Term(None), X, None))
      return true;
    const Share &By = *Shares[*V - 1];
    const unsigned N = numbered(Arith::Mul, By.Type, Term(numberedAs(St, X)),
                                numberedAs(St, Term(By.By)));
    St.Fits.insert(N);
    return le(St, Term(N), By.Divided, None) && positive(St, N);
  }
  /// X K Y holds in St, and what it says of the operands of the numbered terms
  /// that X, Y or what one of them is a quotient of names, is an operand of, or
  /// is bounded against; false if St becomes contradictory.
  bool compare(State &St, Cmp K, const Term &X, const Term &Y,
               const llvm::APInt &By = llvm::APInt(ProofBits, 0)) {
    if (!divides(St, X) || !divides(St, Y))
      return false;
    if (!order(St, K, X, Y, By) || !divides(St, X) || !divides(St, Y) ||
        !shares(St, X, Y) || !shares(St, Y, X) || !reachesStrides(St))
      return false;
    llvm::SmallSetVector<unsigned, 8> Touched;
    auto Touch = [&](unsigned V) {
      if (V == Zero)
        return;
      if (isName(V))
        Touched.insert(V);
      else if (NumberedOf[V - 1] && equal(St, V, *NumberedOf[V - 1]))
        Touched.insert(*NumberedOf[V - 1]);
    };
    llvm::SmallVector<Term, 4> Asked{X, Y};
    for (const Term &T : {X, Y})
      if (const auto *V = std::get_if<unsigned>(&T);
          V && *V != Zero && !isName(*V) && Quotients[*V - 1])
        Asked.push_back(Quotients[*V - 1]->Divided);
    for (const Term &T : Asked) {
      const auto *V = std::get_if<unsigned>(&T);
      if (!V || *V == Zero)
        continue;
      Touch(*V);
      for (const auto &[Key, C] : St.Bounds)
        if (factLeft(Key) == *V || factRight(Key) == *V)
          Touch(factLeft(Key) == *V ? factRight(Key) : factLeft(Key));
      if (auto It = NumberedOver.find(*V); It != NumberedOver.end())
        Touched.insert(It->second.begin(), It->second.end());
    }
    return llvm::all_of(Touched,
                        [&](unsigned N) {
                          if (!operands(St, N) || !factor(St, Term(N)))
                            return false;
                          auto Of = NumberedOperands.find(N);
                          return Of == NumberedOperands.end() ||
                                 (factor(St, Of->second.X) &&
                                  factor(St, Term(Of->second.Y)));
                        }) &&
           factor(St, X) && factor(St, Y) && notZeroConverted(St, X) &&
           notZeroConverted(St, Y);
  }
  /// Lowers what each offset with a stride is at most to the last number it can
  /// be (Lean's Stride.upper); false if St becomes contradictory.
  static bool reachesStrides(State &St) {
    return llvm::all_of(St.Strides, [&](const auto &Of) {
      const auto &[N, Is] = Of;
      const std::optional<FactBound> Most = boundOf(St.Bounds, N, Is.Base);
      if (!Most)
        return true;
      const llvm::APInt By = *Most;
      return addBound(St.Bounds, N, Is.Base,
                      By - pastMultiple(By - Is.C, Is.K));
    });
  }
  /// How far X is after the last multiple of K up to it.
  static llvm::APInt pastMultiple(const llvm::APInt &X, const llvm::APInt &K) {
    const llvm::APInt Past = X.srem(K);
    return Past.isNegative() ? Past + K : Past;
  }
  /// X - Y where St's facts state one number for it.
  static std::optional<llvm::APInt> distance(const State &St, const Measured &X,
                                             unsigned Y) {
    const auto *V = std::get_if<unsigned>(&X.Base);
    const llvm::APInt By =
        V ? X.Shift : X.Shift + std::get<llvm::APInt>(X.Base);
    const std::optional<FactBound> Most = boundOf(St.Bounds, V ? *V : Zero, Y),
                                   Least = boundOf(St.Bounds, Y, V ? *V : Zero);
    if (!Most || !Least || !(*Most + *Least == FactBound()))
      return std::nullopt;
    return By + llvm::APInt(*Most);
  }
  /// X has the stride Is in St: it is a constant from Is's base (Lean's
  /// Stride.enters), or from an offset with that stride (Stride.steps and
  /// Stride.weaken).
  static bool hasStride(const State &St, const Measured &X, const Stride &Is) {
    if (std::optional<llvm::APInt> D = distance(St, X, Is.Base))
      return (*D - Is.C).srem(Is.K).isZero();
    return llvm::any_of(St.Strides, [&](const auto &Of) {
      const Stride &From = Of.second;
      if (From.Base != Is.Base || !From.K.srem(Is.K).isZero() ||
          !(From.C - Is.C).srem(Is.K).isZero())
        return false;
      std::optional<llvm::APInt> D = distance(St, X, Of.first);
      return D && D->srem(Is.K).isZero();
    });
  }
  bool equal(const State &St, unsigned V, unsigned W) const {
    llvm::APInt Equal(ProofBits, 0);
    return provesLE(St, Term(V), Term(W), Equal) &&
           provesLE(St, Term(W), Term(V), Equal);
  }
  /// What the bounds of the product N of a variable by a constant above 0,
  /// which does not wrap, say of the variable (Lean's factor_bounds); false if
  /// St becomes contradictory.
  bool factor(State &St, const Term &T) {
    const auto *N = std::get_if<unsigned>(&T);
    const auto It = N ? NumberedOperands.find(*N) : NumberedOperands.end();
    if (It == NumberedOperands.end() || It->second.Kind != Arith::Mul)
      return true;
    const Numbered &Op = It->second;
    const auto *K = std::get_if<llvm::APInt>(&Op.X);
    if (!K || !K->isStrictlyPositive() ||
        (!St.Fits.count(*N) && !productRange(St, Op)))
      return true;
    const Term None(llvm::APInt(ProofBits, 0)), Y(Op.Y);
    const std::optional<llvm::APInt> L = lo(St, *N), H = hi(St, *N),
                                     YL = lo(St, Op.Y), YH = hi(St, Op.Y);
    using llvm::APIntOps::RoundingSDiv;
    bool Learned = false;
    if (H) {
      const llvm::APInt Most =
          RoundingSDiv(*H, *K, llvm::APInt::Rounding::DOWN);
      if (!YH || Most.slt(*YH)) {
        Learned = true;
        if (!le(St, Y, None, Most))
          return false;
      }
    }
    if (L) {
      const llvm::APInt Least = RoundingSDiv(*L, *K, llvm::APInt::Rounding::UP);
      if (!YL || Least.sgt(*YL)) {
        Learned = true;
        if (!le(St, None, Y, -Least))
          return false;
      }
    }
    return !Learned || operands(St, *N);
  }
  /// What the bounds of a numbered term that does not wrap, and of its
  /// operands, say of one operand against the other or against the term, where
  /// St does not prove it (Lean's sum_operand); false if St becomes
  /// contradictory.
  bool operands(State &St, unsigned N) {
    auto It = NumberedOperands.find(N);
    if (It == NumberedOperands.end())
      return true;
    const Numbered &Op = It->second;
    const auto *X = std::get_if<unsigned>(&Op.X);
    if (!X && Op.Kind == Arith::Add)
      return true;
    auto State = [&](const Term &A, const Term &B,
                     const std::optional<llvm::APInt> &C) {
      return !C || provesLE(St, A, B, *C) || le(St, A, B, *C);
    };
    if (Op.Kind == Arith::Mul) {
      const std::optional<Interval> Is = productRange(St, Op);
      const Term None(llvm::APInt(ProofBits, 0));
      if (!Is)
        return true;
      if (!State(Term(N), None, Is->Hi) || !State(None, Term(N), -*Is->Lo))
        return false;
      auto Over = NumberedOver.find(N);
      return Over == NumberedOver.end() ||
             llvm::all_of(Over->second,
                          [&](unsigned M) { return operands(St, M); });
    }
    auto Below = [](std::optional<llvm::APInt> Least) {
      if (Least)
        Least = -*Least;
      return Least;
    };
    LinearSearch Search;
    if (!exact(St, Op, 0, Search))
      return true;
    auto Least = [&](const Term &A, const std::optional<llvm::APInt> &Other) {
      const std::optional<llvm::APInt> Sum = lo(St, N);
      return !Sum || !Other ||
             State(Term(llvm::APInt(ProofBits, 0)), A, *Other - *Sum);
    };
    if (Op.Kind == Arith::Add)
      return State(Term(*X), Term(N), Below(lo(St, Op.Y))) &&
             State(Term(Op.Y), Term(N), Below(lo(St, *X))) &&
             Least(Term(*X), hi(St, Op.Y)) && Least(Term(Op.Y), hi(St, *X));
    if (!State(Term(Op.Y), Op.X, Below(lo(St, N))) ||
        !State(Op.X, Term(Op.Y), hi(St, N)))
      return false;
    const Term None(llvm::APInt(ProofBits, 0));
    return !X || (State(Term(N), None, boundOf(St.Bounds, *X, Op.Y)) &&
                  State(None, Term(N), boundOf(St.Bounds, Op.Y, *X)));
  }
  /// X K Y + By stated in St; false if St becomes contradictory.
  bool order(State &St, Cmp K, const Term &X, const Term &Y,
             const llvm::APInt &By) {
    const llvm::APInt One(ProofBits, 1);
    switch (K) {
    case Cmp::Lt:
      return le(St, X, Y, By - One);
    case Cmp::Le:
      return le(St, X, Y, By);
    case Cmp::Gt:
      return le(St, Y, X, -By - One);
    case Cmp::Ge:
      return le(St, Y, X, -By);
    case Cmp::Eq:
      return le(St, X, Y, By) && le(St, Y, X, -By);
    case Cmp::Ne:
      if (provesLE(St, X, Y, By) && provesLE(St, Y, X, -By))
        return false;
      if (provesLE(St, X, Y, By) && !le(St, X, Y, By - One))
        return false;
      return !provesLE(St, Y, X, -By) || le(St, Y, X, -By - One);
    }
    llvm_unreachable("every comparison is handled");
  }
  static Cmp negation(Cmp K) {
    static const Cmp Not[] = {Cmp::Ge, Cmp::Gt, Cmp::Le,
                              Cmp::Lt, Cmp::Ne, Cmp::Eq};
    return Not[static_cast<unsigned>(K)];
  }

  /// X - Y <= C holds in St.
  bool provesLE(const State &St, const Term &X, const Term &Y,
                const llvm::APInt &C) const {
    const auto *KX = std::get_if<llvm::APInt>(&X);
    const auto *KY = std::get_if<llvm::APInt>(&Y);
    unsigned VX = KX ? Zero : std::get<unsigned>(X);
    unsigned VY = KY ? Zero : std::get<unsigned>(Y);
    llvm::APInt N = C;
    if (KY)
      N += *KY;
    if (KX)
      N -= *KX;
    if (VX == VY)
      return !N.isNegative();
    if (std::optional<llvm::APInt> B = boundOf(St.Bounds, VX, VY);
        B && B->sle(N))
      return true;
    std::optional<llvm::APInt> H = hi(St, VX), L = lo(St, VY);
    return H && L && (*H - *L).sle(N);
  }

  /// St's facts and each of its sets.
  static llvm::SmallVector<Facts *, 4> factSets(State &St) {
    llvm::SmallVector<Facts *, 4> Sets{&St.Bounds};
    for (auto &[Key, Set] : St.Where)
      if (Set)
        Sets.push_back(&Set->Bounds);
    return Sets;
  }
  /// The register a comparison K of X and Y tests against 0, if it is one.
  static std::optional<unsigned> testedAgainstZero(Cmp K, Term X, Term Y) {
    if (const auto *Left = std::get_if<llvm::APInt>(&X); Left && Left->isZero())
      std::swap(X, Y);
    const auto *Zero = std::get_if<llvm::APInt>(&Y);
    const auto *Held = std::get_if<unsigned>(&X);
    if (!Zero || !Zero->isZero() || !Held || (K != Cmp::Eq && K != Cmp::Ne))
      return std::nullopt;
    return *Held;
  }
  /// Whether assume follows the comparisons the block being run holds: a
  /// join's arms were run before it, in other blocks.
  enum class BlockComparisons { Followed, Ignored };
  /// E's facts with the comparison K of X and Y assumed, for an edge or a
  /// stored value: where it tests a value against 0, that value's set in Sets
  /// where it is not 0 and, in the block being run, the comparison the value
  /// holds (E1); false if E becomes contradictory.
  bool assume(State &E, const WhereSets &Sets, Cmp K, Term X, Term Y,
              BlockComparisons Block) {
    for (;;) {
      std::optional<unsigned> Held = testedAgainstZero(K, X, Y);
      if (!Held)
        return true;
      if (auto It = Sets.find({*Held, K}); It != Sets.end()) {
        if (!It->second)
          return false;
        for (const auto &[Key, C] : It->second->Bounds)
          if (!addBound(E.Bounds, factLeft(Key), factRight(Key), C))
            return false;
        for (unsigned V : It->second->NotZero)
          if (!notZero(E, V))
            return false;
      }
      if (auto Of = Block == BlockComparisons::Followed ? CombinedOf.find(*Held)
                                                        : CombinedOf.end();
          Of != CombinedOf.end() &&
          (Of->second.Kind == Arith::And) == (K == Cmp::Ne))
        for (const Term &Operand : {Of->second.X, Of->second.Y})
          if (!compare(E, K, Operand, Y) ||
              !assume(E, Sets, K, Operand, Y, Block))
            return false;
      auto It = Block == BlockComparisons::Followed ? ComparedBy.find(*Held)
                                                    : ComparedBy.end();
      if (It == ComparedBy.end()) {
        const std::optional<unsigned> From = convertedNotZero(E, *Held);
        if (!From)
          return true;
        X = Term(*From);
        Y = Term(llvm::APInt(ProofBits, 0));
        if (!compare(E, K, X, Y))
          return false;
        continue;
      }
      K = K == Cmp::Ne ? It->second.Kind : negation(It->second.Kind);
      X = It->second.X;
      Y = It->second.Y;
      if (!compare(E, K, X, Y, It->second.By))
        return false;
      if (!It->second.By.isZero())
        return true;
      if (std::optional<unsigned> Var = testedAgainstZero(K, X, Y);
          Var && K == Cmp::Ne && !notZero(E, *Var))
        return false;
    }
  }

  /// Drops what the state holds of Defined, variables about to be defined, from
  /// an earlier visit: once for a block, since a register has one definition.
  void forget(llvm::ArrayRef<unsigned> Defined) {
    llvm::DenseSet<unsigned> Of(Defined.begin(), Defined.end());
    auto Is = [&](const Term &T) {
      const auto *V = std::get_if<unsigned>(&T);
      return V && Of.count(*V);
    };
    auto EraseIf = [](auto &From, auto Drop) {
      for (auto It = From.begin(); It != From.end();)
        It = Drop(*It) ? From.erase(It) : std::next(It);
    };
    EraseIf(S->NotZero, [&](unsigned V) { return Of.count(V); });
    EraseIf(S->Fits, [&](unsigned V) {
      return llvm::any_of(reached(V), [&](unsigned U) { return Of.count(U); });
    });
    EraseIf(S->Bytes, [&](const auto &Byte) {
      return Of.count(Byte.first) || Is(Byte.second);
    });
    EraseIf(S->CallZeros, [&](const auto &Z) {
      return Of.count(Z.first.Origin) || Of.count(Z.first.Result) ||
             Is(Z.second);
    });
    llvm::erase_if(S->Guarded, [&](const GuardedLE &G) {
      return Of.count(G.Guard) || Is(G.LHS) || Is(G.RHS);
    });
    EraseIf(S->GuardedFits, [&](const auto &G) {
      return Of.count(G.first) ||
             llvm::any_of(reached(G.second),
                          [&](unsigned U) { return Of.count(U); });
    });
    EraseIf(S->SizedBy, [&](const auto &Sized) {
      return Of.count(Sized.first) || Is(Sized.second);
    });
    EraseIf(S->Cells, [&](const auto &Held) { return Is(Held.second); });
    EraseIf(S->Where,
            [&](const auto &Set) { return Of.count(Set.first.first); });
    for (auto &[Key, Set] : S->Where)
      if (Set)
        EraseIf(Set->NotZero, [&](unsigned V) { return Of.count(V); });
    llvm::SmallVector<unsigned, 16> Over(Defined);
    while (!Over.empty())
      if (auto It = NumberedOver.find(Over.pop_back_val());
          It != NumberedOver.end())
        for (unsigned N : It->second)
          if (Of.insert(N).second)
            Over.push_back(N);
    EraseIf(S->Cells, [&](const auto &Held) {
      std::optional<unsigned> Base = baseOf(Held.first);
      return Base && Of.count(*Base);
    });
    llvm::erase_if(S->Segments, [&](const SegmentFact &G) {
      return (!G.Array.InSlot && Of.count(G.Array.Base)) || Is(G.Lo.Base) ||
             Is(G.Hi.Base) || Is(G.Bound.Base);
    });
    EraseIf(S->Strides, [&](const auto &Is) {
      return Of.count(Is.first) || Of.count(Is.second.Base);
    });
    for (Facts *M : factSets(*S)) {
      llvm::SmallVector<uint64_t, 8> Gone;
      for (const auto &[K, C] : *M)
        if (Of.count(factLeft(K)) || Of.count(factRight(K)))
          Gone.push_back(K);
      for (uint64_t K : Gone)
        M->erase(K);
    }
  }
  /// The numbered term a register's value is equal to, else its variable. A
  /// conversion that keeps the value is what it converts.
  unsigned numberedAs(const Term &T) const { return numberedAs(*S, T); }
  unsigned numberedAs(const State &St, const Term &T) const {
    unsigned V = std::get<unsigned>(T);
    while (V != Zero && !isName(V) && Converted[V - 1]) {
      const auto *From = std::get_if<unsigned>(&*Converted[V - 1]);
      if (!From || *From == Zero || *From == V || !equal(St, V, *From))
        break;
      V = *From;
    }
    if (V == Zero || isName(V) || !NumberedOf[V - 1] ||
        !equal(St, V, *NumberedOf[V - 1]))
      return V;
    return *NumberedOf[V - 1];
  }
  void define(Reg R, Value V) {
    Values[R.Id] = std::move(V);
    DefinedIn[R.Id] = Cur;
    Reads[R.Id].reset();
    Converted[R.Id].reset();
    KeepsNotZero.reset(R.Id);
    Products[R.Id].reset();
    Quotients[R.Id].reset();
    Shares[R.Id].reset();
    NumberedOf[R.Id].reset();
    Shifted[R.Id].reset();
    OneAddress[R.Id].reset();
    Address[R.Id] = std::monostate();
    if (S)
      S->Computed.set(R.Id + 1);
  }
  Value object(uint64_t Bytes, unsigned Origin) const {
    if (Bytes == 0)
      return {};
    return PointerValue{exactly(llvm::APInt(ProofBits, 0)),
                        llvm::APInt(ProofBits, Bytes),
                        {},
                        std::nullopt,
                        Origin};
  }

  /// The cell a scalar access of type T at A reaches: A derived from one slot
  /// of a fixed size at a known place in it.
  std::optional<Cell> cellAt(const Operand &A, QualType T) const {
    const auto *R = std::get_if<Reg>(&A);
    const auto *At = R ? std::get_if<SlotAt>(&Address[R->Id]) : nullptr;
    if (!At || SlotsOf[R->Id].size() != 1)
      return std::nullopt;
    unsigned Sl = SlotsOf[R->Id][0];
    if (!std::holds_alternative<FixedSize>(F.Slots[Sl].Size))
      return std::nullopt;
    return Cell{Sl, At->Index, At->Offset, T.getCanonicalType().getTypePtr()};
  }
  /// The place a scalar access of type T at A reaches: a cell, or a field
  /// place when no slot's address derives A.
  std::optional<Place> placeAt(const Operand &A, QualType T) const {
    if (std::optional<Cell> C = cellAt(A, T))
      return *C;
    const auto *R = std::get_if<Reg>(&A);
    if (!R || !SlotsOf[R->Id].empty())
      return std::nullopt;
    const Type *Ty = T.getCanonicalType().getTypePtr();
    const RegInfo &Info = F.Regs[R->Id];
    if (const auto *At = std::get_if<FieldAt>(&Address[R->Id]))
      return FieldPlace{At->Base, At->Offset, Ty, Info.Parent, Info.Invariant};
    std::optional<Term> Base = term(*R);
    const auto *Var = Base ? std::get_if<unsigned>(&*Base) : nullptr;
    if (!Var)
      return std::nullopt;
    return FieldPlace{*Var, 0, Ty, Info.Parent, Info.Invariant};
  }
  static std::optional<unsigned> baseOf(const Place &P) {
    if (const auto *C = std::get_if<Cell>(&P))
      return C->Index == Zero ? std::nullopt : std::optional(C->Index);
    if (const auto *F = std::get_if<FieldPlace>(&P))
      return F->Base;
    if (const auto *L = std::get_if<LengthPlace>(&P))
      return L->Base;
    if (const auto *Z = std::get_if<ZeroPlace>(&P))
      return Z->Origin;
    return std::nullopt;
  }
  /// The first place in the order of Cells that Slot and Index may be of.
  static Cell cellsOf(unsigned Slot, unsigned Index) {
    return {Slot, Index, std::numeric_limits<int64_t>::min(), nullptr};
  }
  /// The first place in the order of Cells that Base may be the base of.
  static FieldPlace fieldsOf(unsigned Base) {
    return {Base, std::numeric_limits<int64_t>::min(), nullptr, nullptr, false};
  }
  std::optional<unsigned> slotNamed(unsigned Origin) const {
    auto It = SlotOfName.find(Origin);
    return It == SlotOfName.end() ? std::nullopt : std::optional(It->second);
  }
  /// The type written shows that E changes no part of P (the typed write
  /// premise): a pointer or an invariant's member only where the written object
  /// may hold it, and no integer by a store of a pointer.
  bool typeKeeps(const Reach &E, const Place &P) const {
    const auto *G = std::get_if<FieldPlace>(&P);
    const auto *Of = std::get_if<Cell>(&P);
    if (!G && !Of)
      return false;
    if (!E.Type.isNull() && E.Type->isPointerType() && !E.Within.isNull() &&
        !E.Within->isVoidType() &&
        (G ? G->Ty : Of->Ty)->isIntegralOrEnumerationType())
      return true;
    if (!G)
      return false;
    if (G->Ty->isPointerType() &&
        llvm::any_of(std::array{E.Type, E.Within}, [&](QualType T) {
          return !T.isNull() && !safec::mayWrite(Ctx, T, G->Parent);
        }))
      return true;
    return G->Invariant && !E.Within.isNull() &&
           !safec::mayHold(Ctx, E.Within, G->Parent);
  }
  /// E may write to Slot: it says that slot, or its address left it.
  bool reaches(const Reach &E, unsigned Slot) const {
    if (const auto *Bytes = std::get_if<CellBytes>(&E.Where))
      return Slot == Bytes->At.Slot;
    if (const auto *Whole = std::get_if<WholeSlot>(&E.Where))
      return Slot == Whole->Slot;
    const auto *Any = std::get_if<Anywhere>(&E.Where);
    return Escaped[Slot] || (Any && llvm::is_contained(Any->Slots, Slot));
  }
  /// V is what a parameter held at the call, which was before this call's
  /// slots: if a pointer, it leads to none of them (Lean's Row.bytes_apart).
  bool isParameter(unsigned V) const { return V != Zero && V <= F.NumParams; }
  /// The frame rule for the value a place holds (Lean's Row.keeps_cell and
  /// Row.keeps_length).
  bool preserves(const Reach &E, const Place &P) const {
    auto Overlaps = [&](int64_t From, int64_t End, int64_t At, const Type *Ty) {
      if (At >= End || From - At >= WidestHeld)
        return false;
      if (At >= From)
        return true;
      const int64_t Bytes = sizeOfFixed(Ctx, QualType(Ty, 0));
      return Bytes == 0 || From < At + Bytes;
    };
    const auto *Bytes = std::get_if<CellBytes>(&E.Where);
    const auto *Whole = std::get_if<WholeSlot>(&E.Where);
    const auto *Fields = std::get_if<FieldBytes>(&E.Where);
    if (const auto *C = std::get_if<Cell>(&P)) {
      if (!reaches(E, C->Slot))
        return true;
      if (Bytes && Bytes->At.Index == C->Index)
        return !Overlaps(Bytes->At.Offset, Bytes->End, C->Offset, C->Ty);
    } else if (Bytes || Whole) {
      const auto Base = baseOf(P);
      if (!Escaped[Bytes ? Bytes->At.Slot : Whole->Slot] ||
          (Base && isParameter(*Base)))
        return true;
    } else if (const auto *G = std::get_if<FieldPlace>(&P);
               G && Fields && G->Base == Fields->At.Base) {
      return !Overlaps(Fields->At.Offset, Fields->End, G->Offset, G->Ty);
    }
    return typeKeeps(E, P);
  }
  /// The frame rule for a 0 in the object Origin names (Lean's
  /// Row.keeps_terminated). OnlyPassed says that no pointer to the object
  /// outlives a call it is passed to.
  bool preservesZero(const Reach &E, unsigned Origin, bool OnlyPassed) const {
    if (E.Zeros || isGlobal(Origin, GlobalKind::Literal) ||
        (E.Origin && restrictApart(Origin, *E.Origin)))
      return true;
    const std::optional<unsigned> Of = slotNamed(Origin);
    std::optional<unsigned> To;
    if (const auto *Bytes = std::get_if<CellBytes>(&E.Where))
      To = Bytes->At.Slot;
    else if (const auto *Whole = std::get_if<WholeSlot>(&E.Where))
      To = Whole->Slot;
    else if (const auto *T = std::get_if<Target>(&E.Where))
      To = T->Slot;
    else if (E.Origin)
      To = slotNamed(*E.Origin);
    if (To)
      return Of ? *Of != *To : !Copied[*To];
    if (std::holds_alternative<GlobalTarget>(E.Where))
      return Of.has_value();
    const auto *Any = std::get_if<Anywhere>(&E.Where);
    const auto *T = std::get_if<Target>(&E.Where);
    return Of && (!Retained[*Of] || OnlyPassed) &&
           !(Any && llvm::is_contained(Any->Slots, *Of)) &&
           !(T && llvm::is_contained(T->Slots, *Of));
  }
  /// Where the places from P on that E's place alone shows it preserves end, if
  /// P is one: the rest of a slot E does not reach, and the fields of the
  /// struct E writes that lie apart from what it writes.
  std::optional<Place> pastKept(const Reach &E, const Place &P) const {
    if (const auto *C = std::get_if<Cell>(&P))
      return reaches(E, C->Slot)
                 ? std::nullopt
                 : std::optional<Place>(cellsOf(C->Slot + 1, Zero));
    const auto *Fields = std::get_if<FieldBytes>(&E.Where);
    const auto *G = Fields ? std::get_if<FieldPlace>(&P) : nullptr;
    if (!G || G->Base != Fields->At.Base)
      return std::nullopt;
    if (G->Offset >= Fields->End)
      return fieldsOf(G->Base + 1);
    FieldPlace First = fieldsOf(G->Base);
    First.Offset = Fields->At.Offset - WidestHeld + 1;
    return G->Offset < First.Offset ? std::optional<Place>(First)
                                    : std::nullopt;
  }
  /// E does not store to the byte that holds the 0 at Z, which ends End bytes
  /// past Z's address (Lean's Cond.terminated_apart).
  bool storesApart(const Reach &E, const ZeroPlace &Z, const Term &End) const {
    if (!E.Stored || E.Stored->Start.Origin != Z.Origin)
      return false;
    const llvm::APInt One(ProofBits, 1);
    Linear Before = E.Stored->First, Past;
    Before.C += llvm::APInt(ProofBits, E.Stored->Start.Offset - Z.Offset,
                            /*isSigned=*/true);
    Past.C -= Before.C;
    Before.add(End, -One);
    Before.C += E.Stored->Bytes + One;
    for (const auto &[V, K] : E.Stored->First.T)
      Past.add(V, -K);
    Past.add(End, One);
    return provesLinear(*S, Before) || provesLinear(*S, Past);
  }
  /// The bytes of an object that I writes, where the state holds a 0 that the
  /// store may keep.
  std::optional<Reach::Span> spanOf(const Store &I) const {
    const llvm::APInt Bytes(ProofBits, sizeOfFixed(Ctx, I.Type));
    const std::optional<Term> Address = term(I.Address);
    if (Bytes.isZero() || !Address ||
        S->Cells.lower_bound(ZeroPlace{0}) == S->Cells.end())
      return std::nullopt;
    const Value At = valueOf(*S, *Address);
    const auto *Ptr = std::get_if<PointerValue>(&At);
    const std::optional<unsigned> Object =
        Ptr ? originOf(*Address, *Ptr) : std::nullopt;
    if (!Object || !within(*S, *Ptr, Bytes))
      return std::nullopt;
    Reach::Span Is{zeroPlace(*Object), {}, Bytes};
    for (const ScaledTerm &T : Ptr->OffsetTerms)
      Is.First.add(T.T, T.K);
    if (Ptr->OffsetTerms.empty()) {
      if (!Ptr->Offset.Lo || Ptr->Offset.Lo != Ptr->Offset.Hi)
        return std::nullopt;
      Is.First.C = *Ptr->Offset.Lo;
    }
    return Is;
  }
  /// Ends every fact on memory that E does not preserve.
  void apply(const Reach &E) {
    S->Bytes.clear();
    for (auto It = S->CallZeros.begin(); It != S->CallZeros.end();)
      It = preservesZero(E, It->first.Origin,
                         /*OnlyPassed=*/It->first.Kind != Cmp::Eq)
               ? std::next(It)
               : S->CallZeros.erase(It);
    auto Drop = [&](std::map<Place, Term>::iterator It,
                    std::map<Place, Term>::iterator End) {
      while (It != End) {
        if (std::optional<Place> Next = pastKept(E, It->first)) {
          It = S->Cells.lower_bound(*Next);
          continue;
        }
        const auto *Z = std::get_if<ZeroPlace>(&It->first);
        It = (Z ? preservesZero(E, Z->Origin, /*OnlyPassed=*/false) ||
                      storesApart(E, *Z, It->second)
                : preserves(E, It->first))
                 ? std::next(It)
                 : S->Cells.erase(It);
      }
    };
    if (const auto *Bytes = std::get_if<CellBytes>(&E.Where)) {
      const auto [Slot, Index, Offset, Ty] = Bytes->At;
      const Cell First{Slot, Index, Offset - WidestHeld, nullptr},
          Past{Slot, Index, Bytes->End, nullptr};
      Drop(S->Cells.lower_bound(cellsOf(Slot, Zero)),
           S->Cells.lower_bound(cellsOf(Slot, Index)));
      Drop(S->Cells.lower_bound(First), S->Cells.lower_bound(Past));
      Drop(S->Cells.lower_bound(cellsOf(Slot, Index + 1)),
           S->Cells.lower_bound(cellsOf(Slot + 1, Zero)));
      Drop(S->Cells.lower_bound(fieldsOf(0)), S->Cells.end());
      return;
    }
    Drop(S->Cells.begin(), S->Cells.end());
  }

  void inst(const GlobalAddr &I) {
    QualType T;
    if (!I.Of.isNull()) {
      if (const auto *D = dyn_cast<const Decl *>(I.Of)) {
        if (const auto *VD = dyn_cast<ValueDecl>(D))
          T = VD->getType();
      } else if (const auto *E = dyn_cast<Expr>(cast<const Stmt *>(I.Of))) {
        T = E->getType();
      }
    }
    if (T.isNull()) {
      define(I.Result, {});
      return;
    }
    const auto *D = dyn_cast<const Decl *>(I.Of);
    const void *Object = D ? static_cast<const void *>(D->getCanonicalDecl())
                           : cast<const Stmt *>(I.Of);
    const uint64_t Bytes = sizeOfFixed(Ctx, T);
    const unsigned Name = objectName(Object);
    GlobalNames[Name] = D && isa<VarDecl>(D) && !D->hasAttr<AliasAttr>()
                            ? GlobalKind::Variable
                        : !D && !Ctx.getLangOpts().WritableStrings &&
                                isa<StringLiteral>(cast<const Stmt *>(I.Of))
                            ? GlobalKind::Literal
                            : GlobalKind::Other;
    if (Bytes)
      setNameValue(Name, object(Bytes, Name));
    define(I.Result, object(Bytes, Name));
    if (Bytes)
      Reads[I.Result.Id] = Term(Name);
    if (Bytes && !Ghosts.empty())
      EndOf.insert_or_assign(I.Result.Id, Term(llvm::APInt(ProofBits, Bytes)));
  }
  void inst(const SlotAddr &I) {
    const auto *Size = std::get_if<FixedSize>(&F.Slots[I.Slot].Size);
    define(I.Result, Size ? object(Size->Bytes, objectName(I.Slot)) : Value());
    Address[I.Result.Id] = SlotAt{Zero, 0};
  }
  void inst(const Op &I) {
    const auto *K = std::get_if<Arith>(&I.Kind);
    Value L = value(I.LHS), R = value(I.RHS);
    const auto *A = std::get_if<Interval>(&L);
    const auto *B = std::get_if<Interval>(&R);
    const auto *M = std::get_if<MaybeNull>(&L);
    const auto *P = M ? &M->Bounds : std::get_if<PointerValue>(&L);
    AddressOf At;
    if (const auto *Base = std::get_if<Reg>(&I.LHS);
        K && (*K == Arith::Add || *K == Arith::Sub) && Base && B && B->Lo &&
        B->Hi && *B->Lo == *B->Hi &&
        B->Lo->abs().ule(SafeCLargestObjectBytes)) {
      int64_t Step = (*K == Arith::Add ? 1 : -1) * B->Lo->getSExtValue();
      auto InAnObject = [](int64_t Offset) {
        return Offset >= -int64_t(SafeCLargestObjectBytes) &&
               Offset <= int64_t(SafeCLargestObjectBytes);
      };
      if (const auto *Sa = std::get_if<SlotAt>(&Address[Base->Id]);
          Sa && SlotsOf[I.Result.Id].size() == 1) {
        if (InAnObject(Sa->Offset + Step))
          At = SlotAt{Sa->Index, Sa->Offset + Step};
      } else if (SlotsOf[I.Result.Id].empty() && I.Type->isPointerType()) {
        std::optional<Term> Root = term(*Base);
        const auto *RootVar = Root ? std::get_if<unsigned>(&*Root) : nullptr;
        if (const auto *Fa = std::get_if<FieldAt>(&Address[Base->Id])) {
          if (InAnObject(Fa->Offset + Step))
            At = FieldAt{Fa->Base, Fa->Offset + Step};
        } else if (RootVar) {
          At = FieldAt{*RootVar, Step};
        }
      }
    } else if (const auto *By = std::get_if<Reg>(&I.RHS);
               K && *K == Arith::Add && Base && By && S &&
               I.Type->isPointerType()) {
      const std::optional<Term> Root = term(*Base), Bytes = term(*By);
      const auto *Sa = std::get_if<SlotAt>(&Address[Base->Id]);
      const auto *Fa = std::get_if<FieldAt>(&Address[Base->Id]);
      const auto *RootVar = Root ? std::get_if<unsigned>(&*Root) : nullptr;
      auto Past = [&](unsigned From) {
        return numbered(Arith::Add, Ctx.VoidPtrTy, Term(From),
                        numberedAs(*Bytes));
      };
      const bool Varies = Bytes && std::holds_alternative<unsigned>(*Bytes);
      if (Varies && Sa && SlotsOf[I.Result.Id].size() == 1)
        At = SlotAt{Sa->Index == Zero ? numberedAs(*Bytes) : Past(Sa->Index),
                    Sa->Offset};
      else if (Varies && SlotsOf[I.Result.Id].empty() && (Fa || RootVar))
        At = FieldAt{Past(Fa ? Fa->Base : *RootVar), Fa ? Fa->Offset : 0};
    }
    std::optional<Term> Source;
    llvm::APInt Step(ProofBits, 0);
    if (K && (*K == Arith::Add || *K == Arith::Sub)) {
      auto Constant = [&](const Operand &O) -> std::optional<llvm::APInt> {
        if (std::holds_alternative<Reg>(O) && !typeRange(Ctx, I.Type))
          return std::nullopt;
        std::optional<Term> T = term(O);
        const auto *Is = T ? std::get_if<llvm::APInt>(&*T) : nullptr;
        return Is ? std::optional(*Is) : std::nullopt;
      };
      const std::optional<llvm::APInt> CL = Constant(I.LHS),
                                       CR = Constant(I.RHS);
      std::optional<llvm::APInt> C;
      if (CR && !CL) {
        Source = term(I.LHS);
        C = CR;
      } else if (CL && !CR && *K == Arith::Add) {
        Source = term(I.RHS);
        C = CL;
      }
      if (!C || (Source && !std::holds_alternative<unsigned>(*Source)))
        Source.reset();
      else
        Step = *K == Arith::Add ? *C : -*C;
    }
    std::optional<Term> Through;
    if (K && *K == Arith::Add && Source && Step.isZero())
      Through = *Source;
    Value V;
    if (K && P && B &&
        (*K == Arith::Add || (*K == Arith::Sub && I.Type->isPointerType()))) {
      bool Forward = *K == Arith::Add;
      PointerValue Sum{Forward ? add(P->Offset, *B) : subtract(P->Offset, *B),
                       P->Size,
                       {},
                       P->SizeTerm,
                       std::nullopt,
                       P->MayHoldMore};
      if (std::optional<Term> Base = term(I.LHS))
        Sum.Origin = originOf(*Base, *P);
      bool StepZero = B->Lo && B->Hi && B->Lo->isZero() && B->Hi->isZero();
      bool AtZero = P->Offset.Lo && P->Offset.Hi && P->Offset.Lo->isZero() &&
                    P->Offset.Hi->isZero();
      std::optional<Term> T;
      if (B->Lo && B->Hi && *B->Lo == *B->Hi)
        T = Term(Forward ? *B->Lo : -*B->Lo);
      else if (Forward)
        T = term(I.RHS);
      bool Variable = T && std::holds_alternative<unsigned>(*T);
      if (AtZero && Variable) {
        Sum.OffsetTerms = {ScaledTerm{*T}};
      } else if (StepZero) {
        Sum.OffsetTerms = P->OffsetTerms;
      } else if (T && !P->OffsetTerms.empty()) {
        Sum.OffsetTerms = P->OffsetTerms;
        Sum.OffsetTerms.push_back(ScaledTerm{*T});
      } else if (std::optional<Term> Back = term(I.RHS);
                 !Forward && !T && Back &&
                 std::holds_alternative<unsigned>(*Back) &&
                 (!P->OffsetTerms.empty() ||
                  (P->Offset.Lo && P->Offset.Hi &&
                   *P->Offset.Lo == *P->Offset.Hi))) {
        Sum.OffsetTerms = P->OffsetTerms;
        if (Sum.OffsetTerms.empty())
          Sum.OffsetTerms = {ScaledTerm{*P->Offset.Lo}};
        Sum.OffsetTerms.push_back(
            ScaledTerm{*Back, -llvm::APInt(ProofBits, 1)});
      }
      if (S && !StepZero && !(AtZero && Forward))
        if (auto Named =
                steppedOffset(*P, *K, I.RHS, *B, unitOf(I.Type.getTypePtr())))
          Sum.OffsetTerms = std::move(*Named);
      if (M) {
        V = MaybeNull{std::move(Sum), M->Guards,
                      Forward ? add(M->FromNull, *B)
                              : subtract(M->FromNull, *B)};
      } else {
        V = std::move(Sum);
      }
    } else if (std::optional<Interval> Range = typeRange(Ctx, I.Type);
               K && A && B && Range &&
               (*K == Arith::Add || *K == Arith::Sub || *K == Arith::Mul ||
                *K == Arith::Div || *K == Arith::Shl || *K == Arith::Shr ||
                *K == Arith::Or)) {
      bool Left = *K == Arith::Shl, Right = *K == Arith::Shr;
      Interval Scale =
          Left || Right ? powersOfTwo(*B, Ctx.getIntWidth(I.Type), Right) : *B;
      bool Counts = A->Lo && !A->Lo->isNegative();
      Interval Exact;
      if (*K == Arith::Add) {
        Exact = add(*A, *B);
      } else if (*K == Arith::Sub) {
        Exact = subtract(*A, *B);
      } else if (*K == Arith::Or) {
        if (A->Lo && A->Hi && B->Lo && B->Hi) {
          const llvm::APInt None(ProofBits, 0);
          const llvm::APInt Most =
              llvm::APIntOps::smax(None, llvm::APIntOps::smax(*A->Hi, *B->Hi));
          Exact = {llvm::APIntOps::smin(*A->Lo, *B->Lo),
                   llvm::APInt::getLowBitsSet(ProofBits, Most.getActiveBits())};
        }
      } else if (*K == Arith::Div || Right) {
        if (Counts && A->Hi && Scale.Lo && Scale.Hi &&
            Scale.Lo->isStrictlyPositive())
          Exact = {A->Lo->sdiv(*Scale.Hi), A->Hi->sdiv(*Scale.Lo)};
      } else if ((!Left || Counts) && A->Lo && A->Hi && Scale.Lo && Scale.Hi) {
        std::optional<llvm::APInt> Least, Greatest;
        bool Overflow = false;
        for (const llvm::APInt *X : {&*A->Lo, &*A->Hi})
          for (const llvm::APInt *Y : {&*Scale.Lo, &*Scale.Hi}) {
            bool ProductOverflow = false;
            llvm::APInt Product = X->smul_ov(*Y, ProductOverflow);
            Overflow = Overflow || ProductOverflow;
            if (!Least || Product.slt(*Least))
              Least = Product;
            if (!Greatest || Product.sgt(*Greatest))
              Greatest = Product;
          }
        if (!Overflow)
          Exact = {Least, Greatest};
      }
      bool Fits = Exact.Lo && Exact.Hi && Range->Lo->sle(*Exact.Lo) &&
                  Exact.Hi->sle(*Range->Hi);
      V = Fits ? Exact : *Range;
    } else if (const auto *C = std::get_if<Cmp>(&I.Kind);
               C && A && B && A->Lo && A->Hi && B->Lo && B->Hi &&
               *A->Lo == *A->Hi && *B->Lo == *B->Hi) {
      const llvm::APInt &X = *A->Lo, &Y = *B->Lo;
      bool Holds[] = {X.slt(Y), X.sle(Y), X.sgt(Y), X.sge(Y), X == Y, X != Y};
      V = exactly(llvm::APInt(ProofBits, Holds[static_cast<unsigned>(*C)]));
    }
    if (std::holds_alternative<std::monostate>(V)) {
      if (std::holds_alternative<Cmp>(I.Kind))
        V = Interval{llvm::APInt(ProofBits, 0), llvm::APInt(ProofBits, 1)};
      else if (std::optional<Interval> Range = typeRange(Ctx, I.Type))
        V = *Range;
    }
    define(I.Result, std::move(V));
    Address[I.Result.Id] = At;
    Converted[I.Result.Id] = Through;
    const bool FromLeft =
        B && B->Lo && B->Hi && B->Lo->isZero() && B->Hi->isZero();
    if (const Interval *From = FromLeft ? A : B;
        Through && From && From->Lo && From->Hi)
      if (const std::optional<Interval> Range = typeRange(Ctx, I.Type)) {
        const llvm::APInt WrapsAt =
            *Range->Hi - *Range->Lo + llvm::APInt(ProofBits, 1);
        if (From->Hi->slt(WrapsAt) && From->Lo->sgt(-WrapsAt))
          KeepsNotZero.set(I.Result.Id);
      }
    if (const auto *From = Through ? std::get_if<unsigned>(&*Through) : nullptr)
      if (auto It = ComparedBy.find(*From); It != ComparedBy.end()) {
        Compared Value = It->second;
        ComparedBy.insert_or_assign(I.Result.Id + 1, Value);
      }
    if (const auto *From = Through ? std::get_if<unsigned>(&*Through) : nullptr)
      if (auto It = CombinedOf.find(*From);
          It != CombinedOf.end() &&
          (It->second.Kind == Arith::And || KeepsNotZero.test(I.Result.Id))) {
        Combined Value = It->second;
        CombinedOf.insert_or_assign(I.Result.Id + 1, Value);
      }
    if (K && (*K == Arith::And || *K == Arith::Or) &&
        I.Type->isIntegralOrEnumerationType())
      if (std::optional<Term> X = term(I.LHS), Y = term(I.RHS);
          X && Y && *X != Term(I.Result.Id + 1) && *Y != Term(I.Result.Id + 1))
        CombinedOf.insert_or_assign(I.Result.Id + 1, Combined{*K, *X, *Y});
    if (const auto *C = std::get_if<Cmp>(&I.Kind); C && S)
      if (std::optional<Term> X = term(I.LHS), Y = term(I.RHS);
          X && Y && *X != Term(I.Result.Id + 1) && *Y != Term(I.Result.Id + 1))
        if (std::optional<Compared> Is = compared(*C, I.Type, *X, *Y))
          ComparedBy.insert_or_assign(I.Result.Id + 1, std::move(*Is));
    if (S && K && *K == Arith::Mul && typeRange(Ctx, I.Type) &&
        std::holds_alternative<Reg>(I.LHS) &&
        std::holds_alternative<Reg>(I.RHS))
      if (std::optional<Term> X = term(I.LHS), Y = term(I.RHS);
          X && Y && std::holds_alternative<unsigned>(*X) &&
          std::holds_alternative<unsigned>(*Y)) {
        const unsigned N =
            numbered(Arith::Mul, I.Type, Term(numberedAs(*X)), numberedAs(*Y));
        NumberedOf[I.Result.Id] = N;
        const llvm::APInt None(ProofBits, 0);
        const Term ZeroTerm(None), Result(I.Result.Id + 1);
        if (!le(*S, Result, Term(N), None) || !le(*S, Term(N), Result, None) ||
            !positive(*S, N))
          S.reset();
      }
    if (K && *K == Arith::Mul) {
      const auto *CL = std::get_if<llvm::APSInt>(&I.LHS);
      const auto *CR = std::get_if<llvm::APSInt>(&I.RHS);
      std::optional<Term> Factor;
      std::optional<llvm::APInt> Scale;
      if (CR && !CL) {
        Factor = term(I.LHS);
        Scale = widen(*CR);
      } else if (CL && !CR) {
        Factor = term(I.RHS);
        Scale = widen(*CL);
      }
      if (Factor && std::holds_alternative<unsigned>(*Factor) && Scale &&
          Scale->isStrictlyPositive())
        Products[I.Result.Id] = Product{*Factor, *Scale, I.Type};
      if (S && Products[I.Result.Id] && Scale->sgt(1) &&
          typeRange(Ctx, I.Type)) {
        const unsigned N =
            numbered(Arith::Mul, I.Type, *Scale, numberedAs(*Factor));
        NumberedOf[I.Result.Id] = N;
        const llvm::APInt Equal(ProofBits, 0);
        if (!le(*S, Term(I.Result.Id + 1), Term(N), Equal) ||
            !le(*S, Term(N), Term(I.Result.Id + 1), Equal))
          S.reset();
      }
      if (S && Factor && std::holds_alternative<unsigned>(*Factor) && Scale &&
          Scale->sge(1)) {
        unsigned F = std::get<unsigned>(*Factor);
        std::optional<Interval> Range = typeRange(Ctx, I.Type);
        std::optional<llvm::APInt> L = lo(*S, F), H = hi(*S, F);
        bool Overflow = false;
        llvm::APInt Top = H ? H->smul_ov(*Scale, Overflow) : llvm::APInt();
        if (Range && L && H && !L->isNegative() && !Overflow &&
            Top.sle(*Range->Hi) &&
            !le(*S, Term(F), Term(I.Result.Id + 1), llvm::APInt(ProofBits, 0)))
          S.reset();
      }
    }
    auto AtMost = [&](const Term &X, const Term &Y, const llvm::APInt &C) {
      const auto *V = std::get_if<unsigned>(&Y);
      if (!V || !RangeOnly.test(I.Result.Id))
        return le(*S, X, Y, C);
      const std::optional<llvm::APInt> Most = hi(*S, *V);
      return !Most || le(*S, X, Term(*Most), C);
    };
    if (S && K && *K == Arith::Rem && typeRange(Ctx, I.Type))
      if (std::optional<Term> X = term(I.LHS), Y = term(I.RHS);
          X && Y &&
          provesLE(*S, Term(llvm::APInt(ProofBits, 1)), *Y,
                   llvm::APInt(ProofBits, 0))) {
        Term Rem(I.Result.Id + 1);
        llvm::APInt ZeroBits(ProofBits, 0);
        Term ZeroTerm(ZeroBits);
        if (!AtMost(Rem, *Y, -llvm::APInt(ProofBits, 1)) ||
            (provesLE(*S, ZeroTerm, *X, ZeroBits) &&
             (!le(*S, ZeroTerm, Rem, ZeroBits) || !AtMost(Rem, *X, ZeroBits))))
          S.reset();
      }
    if (S && K && (*K == Arith::Div || *K == Arith::Shr) &&
        typeRange(Ctx, I.Type)) {
      llvm::APInt ZeroBits(ProofBits, 0);
      Term Least(llvm::APInt(ProofBits, *K == Arith::Div));
      if (std::optional<Term> X = term(I.LHS), Y = term(I.RHS);
          X && Y && provesLE(*S, Least, *Y, ZeroBits)) {
        const bool RoundsDown = provesLE(*S, Term(ZeroBits), *X, ZeroBits);
        std::optional<llvm::APInt> By;
        if (const auto *C = std::get_if<llvm::APInt>(&*Y))
          By = *K == Arith::Div ? *C
               : C->ult(Ctx.getIntWidth(I.Type))
                   ? llvm::APInt(ProofBits, 1).shl(*C)
                   : ZeroBits;
        if (RoundsDown && !AtMost(Term(I.Result.Id + 1), *X, ZeroBits)) {
          S.reset();
        } else if (const auto *W = std::get_if<unsigned>(&*Y);
                   W && RoundsDown && *K == Arith::Div) {
          Shares[I.Result.Id] = Share{*X, *W, I.Type};
        } else if (By && By->sgt(1) && fitsFact(*By) &&
                   (RoundsDown || *K == Arith::Div)) {
          Quotients[I.Result.Id] = Quotient{*X, *By, I.Type};
          const std::optional<Interval> Range = typeRange(Ctx, I.Type);
          const Term Result(I.Result.Id + 1), ZeroTerm(ZeroBits);
          if (!le(*S, Result, ZeroTerm, Range->Hi->sdiv(*By)) ||
              !le(*S, ZeroTerm, Result, -Range->Lo->sdiv(*By)))
            S.reset();
        }
      }
    }
    if (S && K && *K == Arith::And && typeRange(Ctx, I.Type))
      if (std::optional<Term> X = term(I.LHS), Y = term(I.RHS); X && Y) {
        Term And(I.Result.Id + 1);
        llvm::APInt ZeroBits(ProofBits, 0);
        Term ZeroTerm(ZeroBits);
        for (const Term &Mask : {*Y, *X})
          if (S && provesLE(*S, ZeroTerm, Mask, ZeroBits) &&
              (!le(*S, ZeroTerm, And, ZeroBits) ||
               !AtMost(And, Mask, ZeroBits)))
            S.reset();
      }
    if (S && K && *K == Arith::Add && std::holds_alternative<Reg>(I.LHS) &&
        std::holds_alternative<Reg>(I.RHS)) {
      std::optional<Term> X = term(I.LHS), Y = term(I.RHS);
      std::optional<Interval> Range = typeRange(Ctx, I.Type);
      if (X && Y && std::holds_alternative<unsigned>(*X) &&
          std::holds_alternative<unsigned>(*Y) && Range && Range->Lo &&
          Range->Hi) {
        unsigned XV = std::get<unsigned>(*X), YV = std::get<unsigned>(*Y);
        std::optional<llvm::APInt> LX = lo(*S, XV), HX = hi(*S, XV),
                                   LY = lo(*S, YV), HY = hi(*S, YV);
        bool LoOverflow = false, HiOverflow = false;
        if (LX && HX && LY && HY) {
          llvm::APInt Least = LX->sadd_ov(*LY, LoOverflow);
          llvm::APInt Greatest = HX->sadd_ov(*HY, HiOverflow);
          Term Sum(I.Result.Id + 1);
          bool Fits = !LoOverflow && !HiOverflow && Range->Lo->sle(Least) &&
                      Greatest.sle(*Range->Hi);
          if (!Fits) {
            llvm::APInt One(ProofBits, 1);
            Linear Below, Above;
            Below.add(XV, -One);
            Below.add(YV, -One);
            Below.C = *Range->Lo;
            Above.add(XV, One);
            Above.add(YV, One);
            Above.C = -*Range->Hi;
            Fits = provesLinear(*S, Below) && provesLinear(*S, Above);
          }
          if (Fits &&
              (!le(*S, Sum, Term(XV), *HY) || !le(*S, Term(XV), Sum, -*LY) ||
               !le(*S, Sum, Term(YV), *HX) || !le(*S, Term(YV), Sum, -*LX)))
            S.reset();
        }
      }
    }
    if (S && !P && K && (*K == Arith::Add || *K == Arith::Sub) &&
        typeRange(Ctx, I.Type) &&
        (std::holds_alternative<Reg>(I.LHS) || *K == Arith::Sub) &&
        std::holds_alternative<Reg>(I.RHS)) {
      auto Numbered = [&](const Operand &O) -> std::optional<unsigned> {
        std::optional<Term> T = term(O);
        const auto *V = T ? std::get_if<unsigned>(&*T) : nullptr;
        if (!V || *V == Zero)
          return std::nullopt;
        return numberedAs(*T);
      };
      std::optional<Term> X;
      if (std::optional<Term> T = term(I.LHS);
          T && std::holds_alternative<llvm::APInt>(*T))
        X = T;
      else if (std::optional<unsigned> V = Numbered(I.LHS))
        X = Term(*V);
      std::optional<unsigned> Y = Numbered(I.RHS);
      if (X && Y) {
        unsigned N = numbered(*K, I.Type, *X, *Y);
        NumberedOf[I.Result.Id] = N;
        Term Result(I.Result.Id + 1);
        if (!le(*S, Result, Term(N), llvm::APInt(ProofBits, 0)) ||
            !le(*S, Term(N), Result, llvm::APInt(ProofBits, 0)))
          S.reset();
        if (S && *K == Arith::Add && !belowEnds(*S, Result, *X, *Y))
          S.reset();
        if (S && *K == Arith::Sub) {
          const std::optional<llvm::APInt> Most = ends(*S, *X).Hi,
                                           Least = lo(*S, *Y);
          LinearSearch Search;
          if (Most && Least &&
              exact(*S, NumberedOperands.find(N)->second, 0, Search) &&
              !le(*S, Term(N), Term(llvm::APInt(ProofBits, 0)), *Most - *Least))
            S.reset();
        }
      }
    }
    if (S && K && *K == Arith::Sub && P && !B && !I.Type->isPointerType())
      if (std::optional<Term> X = term(I.LHS), Y = term(I.RHS); X && Y)
        OneAddress[I.Result.Id] = fromOneAddress(*S, *X, *Y);
    if (const auto *Bytes = std::get_if<Reg>(&I.LHS);
        S && K && *K == Arith::Div && Bytes && OneAddress[Bytes->Id])
      if (std::optional<Term> Unit = term(I.RHS))
        if (const auto *By = std::get_if<llvm::APInt>(&*Unit))
          if (!difference(I.Result, I.Type, *OneAddress[Bytes->Id], *By))
            difference(*Bytes, I.Type, *OneAddress[Bytes->Id],
                       llvm::APInt(ProofBits, 1));
    if (!Source || !S)
      return;
    Shift Sh{I.Result.Id + 1, std::get<unsigned>(*Source), Step, I.Type};
    Shifted[I.Result.Id] = Sh;
    if (Sh.K.isZero())
      ConversionsOf[Sh.Source].insert(Sh.Result);
    std::optional<bool> Added = shift(*S, Sh);
    if (Added && !*Added)
      S.reset();
    if (Added)
      return;
    Pending.push_back(Sh);
    if (I.Type->isPointerType())
      return;
    for (std::optional<Shift> Is = beforeWrap(*S, Sh); Is;
         Is = beforeWrap(*S, *Is)) {
      if (std::optional<bool> Holds = shift(*S, *Is); !Holds) {
        Pending.push_back(*Is);
      } else {
        if (!*Holds)
          S.reset();
        break;
      }
    }
    if (!S)
      return;
    const llvm::APInt None(ProofBits, 0);
    const unsigned N =
        numbered(Arith::Add, I.Type, Term(Step), numberedAs(*Source));
    NumberedOf[I.Result.Id] = N;
    if (!le(*S, Term(Sh.Result), Term(N), None) ||
        !le(*S, Term(N), Term(Sh.Result), None))
      S.reset();
  }
  Interval ends(const State &St, const Term &T) const {
    if (const auto *K = std::get_if<llvm::APInt>(&T))
      return exactly(*K);
    return {lo(St, std::get<unsigned>(T)), hi(St, std::get<unsigned>(T))};
  }
  /// The least C with X - Y <= C that St states, by one fact or by intervals.
  std::optional<llvm::APInt> atMost(const State &St, const Term &X,
                                    const Term &Y) const {
    std::optional<llvm::APInt> Out;
    if (Interval XE = ends(St, X), YE = ends(St, Y); XE.Hi && YE.Lo)
      Out = *XE.Hi - *YE.Lo;
    const auto *XV = std::get_if<unsigned>(&X);
    const auto *YV = std::get_if<unsigned>(&Y);
    if (XV && YV)
      if (std::optional<llvm::APInt> D = boundOf(St.Bounds, *XV, *YV);
          D && (!Out || D->slt(*Out)))
        Out = D;
    return Out;
  }
  /// Result is the distance in units of Unit bytes of two pointers that count
  /// from one address: the difference of their offsets. False if
  /// those are not stated as such units.
  bool difference(Reg Result, QualType Ty,
                  const std::pair<PointerValue, PointerValue> &Of,
                  const llvm::APInt &Unit) {
    std::optional<Measured> X = measured(*S, Of.first, Measure::Offset, Unit),
                            Y = measured(*S, Of.second, Measure::Offset, Unit);
    if (!X || !Y)
      return false;
    const unsigned V = Result.Id + 1;
    llvm::APInt By = X->Shift - Y->Shift;
    const auto *XV = std::get_if<unsigned>(&X->Base);
    const auto *YV = std::get_if<unsigned>(&Y->Base);
    addThreshold(factKey(YV ? *YV : Zero, XV ? *XV : Zero), By);
    const Term None(llvm::APInt(ProofBits, 0));
    std::optional<llvm::APInt> Most = atMost(*S, X->Base, Y->Base),
                               Least = atMost(*S, Y->Base, X->Base);
    if ((Most && !le(*S, Term(V), None, *Most + By)) ||
        (Least && !le(*S, None, Term(V), *Least - By))) {
      S.reset();
      return true;
    }
    if (XV && YV && *XV == *YV)
      return true;
    if (!YV) {
      By -= std::get<llvm::APInt>(Y->Base);
      if (!le(*S, Term(V), X->Base, By) || !le(*S, X->Base, Term(V), -By))
        S.reset();
      if (XV) {
        Shifted[Result.Id] = Shift{V, *XV, By, Ty};
        if (By.isZero())
          Converted[Result.Id] = X->Base;
      }
      return true;
    }
    const unsigned N = numbered(Arith::Sub, Ty, X->Base, *YV);
    LinearSearch Search;
    if (!By.isZero() && !exact(*S, NumberedOperands.find(N)->second, 0, Search))
      return true;
    if (By.isZero())
      NumberedOf[Result.Id] = N;
    if (!le(*S, Term(V), Term(N), By) || !le(*S, Term(N), Term(V), -By))
      S.reset();
    return true;
  }
  /// Whether D is an End less Offset, or, where Offset is a constant, an End.
  bool isPastEnd(const Term &Offset, unsigned D) const {
    auto Op = NumberedOperands.find(D);
    if (std::holds_alternative<llvm::APInt>(Offset))
      return Op == NumberedOperands.end();
    return Op != NumberedOperands.end() && Op->second.Kind == Arith::Sub &&
           Term(Op->second.Y) == Offset &&
           std::holds_alternative<unsigned>(Op->second.X);
  }
  /// Sum, which is X + Y, against each End where St bounds one operand by a
  /// numbered End less the other, or where one operand is End less a Start that
  /// the other is at or below; false if St becomes contradictory.
  bool belowEnds(State &St, const Term &Sum, const Term &X, unsigned Y) {
    const auto *XV = std::get_if<unsigned>(&X);
    if (!XV)
      return true;
    for (auto [Other, Bounded] : {std::pair(*XV, Y), std::pair(Y, *XV)}) {
      llvm::SmallVector<std::pair<unsigned, llvm::APInt>, 4> Ends;
      for (const auto &[Key, D] : St.Bounds)
        if (auto It = NumberedOperands.find(factRight(Key));
            factLeft(Key) == Bounded && It != NumberedOperands.end() &&
            It->second.Kind == Arith::Sub && It->second.Y == Other)
          if (const auto *End = std::get_if<unsigned>(&It->second.X))
            Ends.push_back({*End, D});
      if (auto It = NumberedOperands.find(Bounded);
          It != NumberedOperands.end() && It->second.Kind == Arith::Sub)
        if (const auto *End = std::get_if<unsigned>(&It->second.X))
          if (const std::optional<llvm::APInt> D =
                  boundOf(St.Bounds, Other, It->second.Y);
              D && !D->isStrictlyPositive())
            Ends.push_back({*End, *D});
      for (const auto &[End, D] : Ends) {
        Linear L;
        L.add(Sum, llvm::APInt(ProofBits, 1));
        L.add(End, -llvm::APInt(ProofBits, 1));
        L.C = -D;
        if (provesLinear(St, L) && !le(St, Sum, Term(End), D))
          return false;
      }
    }
    return true;
  }
  /// Left, which is X - Y, against each Start where St bounds Y by a numbered X
  /// less the Start; false if St becomes contradictory.
  bool aboveStarts(State &St, const Term &Left, const Term &X, unsigned Y) {
    llvm::SmallVector<std::pair<unsigned, llvm::APInt>, 4> Starts;
    for (const auto &[Key, D] : St.Bounds)
      if (auto It = NumberedOperands.find(factRight(Key));
          factLeft(Key) == Y && It != NumberedOperands.end() &&
          It->second.Kind == Arith::Sub && It->second.X == X)
        Starts.push_back({It->second.Y, D});
    for (const auto &[Start, D] : Starts) {
      Linear L;
      L.add(Start, llvm::APInt(ProofBits, 1));
      L.add(Left, -llvm::APInt(ProofBits, 1));
      L.C = -D;
      if (provesLinear(St, L) && !le(St, Term(Start), Left, D))
        return false;
    }
    return true;
  }
  /// The offset P has after a step K by Step bytes, where P's offset and the
  /// step are each one variable of Unit bytes: a numbered term that S shows
  /// does not wrap.
  std::optional<llvm::SmallVector<ScaledTerm, 2>>
  steppedOffset(const PointerValue &P, Arith K, const Operand &Bytes,
                const Interval &Step, const llvm::APInt &Unit) {
    std::optional<Term> T = term(Bytes);
    if (!T || !std::holds_alternative<unsigned>(*T) ||
        (Step.Lo && Step.Hi && *Step.Lo == *Step.Hi))
      return std::nullopt;
    std::optional<Measured> X = measured(*S, P, Measure::Offset, Unit),
                            Y = measured(
                                *S,
                                PointerValue{
                                    Step, P.Size, {ScaledTerm{*T}}, {}, {}},
                                Measure::Offset, Unit);
    if (!X || !Y)
      return std::nullopt;
    const auto *YV = std::get_if<unsigned>(&Y->Base);
    if (!YV)
      return std::nullopt;
    auto Sum = [&](unsigned V, const llvm::APInt &By) {
      llvm::SmallVector<ScaledTerm, 2> Out{ScaledTerm{Term(V), Unit}};
      if (!By.isZero())
        Out.push_back(ScaledTerm{Term(By * Unit)});
      return Out;
    };
    const bool Forward = K == Arith::Add;
    if (const auto *From = std::get_if<llvm::APInt>(&X->Base); From && Forward)
      return Sum(*YV, *From + Y->Shift);
    const QualType Ty = Ctx.getPointerDiffType();
    Interval At = ends(*S, X->Base);
    const Interval By = ends(*S, Y->Base);
    if (const auto *V = std::get_if<unsigned>(&X->Base);
        V && *V != Zero && isName(*V) && (!At.Lo || !At.Hi))
      if (const std::optional<Interval> Is = steppedRange(*S, *V)) {
        const Term None(llvm::APInt(ProofBits, 0));
        At = *Is;
        if (!le(*S, X->Base, None, *At.Hi) || !le(*S, None, X->Base, -*At.Lo)) {
          S.reset();
          return std::nullopt;
        }
      }
    const Interval To = Forward ? add(At, By) : subtract(At, By);
    const std::optional<Interval> Range = typeRange(Ctx, Ty);
    if (!Range || !To.Lo || !To.Hi || To.Lo->slt(*Range->Lo) ||
        To.Hi->sgt(*Range->Hi))
      return std::nullopt;
    const unsigned N = numbered(K, Ty, X->Base, *YV);
    Tracked.insert(N);
    if (!le(*S, Term(N), X->Base, Forward ? *By.Hi : -*By.Lo) ||
        !le(*S, X->Base, Term(N), Forward ? -*By.Lo : *By.Hi) ||
        !operands(*S, N) ||
        !(Forward ? belowEnds(*S, Term(N), X->Base, *YV)
                  : aboveStarts(*S, Term(N), X->Base, *YV))) {
      S.reset();
      return std::nullopt;
    }
    if (const auto *XV = std::get_if<unsigned>(&X->Base)) {
      const llvm::SmallVector<unsigned, 2> Over(NumberedOver[*XV]);
      for (unsigned M : Over) {
        const Numbered &Of = NumberedOperands.find(M)->second;
        const auto *OfX = std::get_if<unsigned>(&Of.X);
        if (M == N || !OfX || Of.Kind != K || !Ctx.hasSameType(Of.Type, Ty) ||
            !((*OfX == *XV && equal(*S, *YV, Of.Y)) ||
              (Forward && Of.Y == *XV && equal(*S, *YV, *OfX))))
          continue;
        if (!order(*S, Cmp::Eq, Term(N), Term(M), llvm::APInt(ProofBits, 0))) {
          S.reset();
          return std::nullopt;
        }
      }
    }
    return Sum(N, Forward ? X->Shift + Y->Shift : X->Shift - Y->Shift);
  }
  /// Sh with its source replaced by what that source is a sum of, wrapped to
  /// at least as many bits as Sh's result has: wrapping twice is wrapping once.
  std::optional<Shift> beforeWrap(const State &St, const Shift &Sh) const {
    if (Sh.Source == Zero || isName(Sh.Source) || !Shifted[Sh.Source - 1] ||
        !current(St, Sh.Source))
      return std::nullopt;
    const Shift &From = *Shifted[Sh.Source - 1];
    if (!current(St, From.Source) || Sh.Type->isBooleanType() ||
        From.Type->isBooleanType() || !typeRange(Ctx, Sh.Type) ||
        !typeRange(Ctx, From.Type) ||
        Ctx.getIntWidth(From.Type) < Ctx.getIntWidth(Sh.Type))
      return std::nullopt;
    return Shift{Sh.Result, From.Source, Sh.K + From.K, Sh.Type};
  }
  /// Sh's equality added to St where St shows its sum does not wrap, by
  /// intervals or by two linear proofs: none when St does
  /// not show that, false when the equality contradicts St.
  std::optional<bool> shift(State &St, const Shift &Sh) {
    std::optional<Interval> Range = typeRange(Ctx, Sh.Type);
    std::optional<llvm::APInt> L = lo(St, Sh.Source), H = hi(St, Sh.Source);
    if (!Range || !L || !H)
      return std::nullopt;
    if (!keepsRange(St, Sh)) {
      llvm::APInt One(ProofBits, 1);
      Linear Below, Above;
      Below.add(Sh.Source, -One);
      Below.C = *Range->Lo - Sh.K;
      Above.add(Sh.Source, One);
      Above.C = Sh.K - *Range->Hi;
      if (!provesLinear(St, Below) || !provesLinear(St, Above))
        return std::nullopt;
    }
    if (!fitsFact(Sh.K))
      return true;
    return le(St, Sh.Result, Sh.Source, Sh.K) &&
           le(St, Sh.Source, Sh.Result, -Sh.K);
  }
  void inst(const Narrow &I) {
    narrowTo(I);
    const auto *From = std::get_if<Reg>(&I.Pointer);
    if (!From)
      return;
    Address[I.Result.Id] = Address[From->Id];
    const std::optional<Term> Root = term(*From);
    const auto *Var = Root ? std::get_if<unsigned>(&*Root) : nullptr;
    if (Var && SlotsOf[From->Id].empty() &&
        std::holds_alternative<std::monostate>(Address[From->Id]))
      Address[I.Result.Id] = FieldAt{*Var, 0};
  }
  void narrowTo(const Narrow &I) {
    Value P = value(I.Pointer), N = value(I.Size);
    if (const auto *Null = std::get_if<Interval>(&P);
        Null && Null->Lo && Null->Hi && Null->Lo->isZero() &&
        Null->Hi->isZero()) {
      define(I.Result, exactly(llvm::APInt(ProofBits, 0)));
      return;
    }
    const auto *M = std::get_if<MaybeNull>(&P);
    if (M && !M->nullOrInBounds()) {
      define(I.Result, {});
      return;
    }
    const auto *Ptr = M ? &M->Bounds : std::get_if<PointerValue>(&P);
    const auto *Count = std::get_if<Interval>(&N);
    std::optional<Term> Size = term(I.Size);
    if (Count && Count->Lo && Count->Hi && *Count->Lo == *Count->Hi)
      Size = *Count->Lo;
    if (Size && !Ghosts.empty())
      EndOf.insert_or_assign(I.Result.Id, *Size);
    std::optional<Term> Source = term(I.Pointer);
    const auto *Var = Source ? std::get_if<unsigned>(&*Source) : nullptr;
    auto Held = Var && Size ? S->SizedBy.find(*Var) : S->SizedBy.end();
    bool HeldSize = Held != S->SizedBy.end() && Held->second == *Size &&
                    Count && Count->Lo && !Count->Lo->isNegative();
    if (!Ptr || !Count || !Count->Lo || !Size ||
        !(HeldSize || within(*S, *Ptr, *Size))) {
      define(I.Result, {});
      return;
    }
    const auto *K = std::get_if<llvm::APInt>(&*Size);
    bool Unchanged =
        atStart(*Ptr) &&
        (K ? Ptr->Size == *K && !Ptr->SizeTerm
           : Ptr->Size == *Count->Lo && Ptr->SizeTerm == ScaledTerm{*Size});
    if (Unchanged) {
      define(I.Result, {});
      Reads[I.Result.Id] = std::move(Source);
      return;
    }
    PointerValue Narrowed =
        K ? PointerValue{exactly(llvm::APInt(ProofBits, 0)), *K}
          : PointerValue{exactly(llvm::APInt(ProofBits, 0)),
                         *Count->Lo,
                         {},
                         ScaledTerm{*Size}};
    if (atStart(*Ptr))
      Narrowed.Origin = originOf(*Source, *Ptr);
    else if (Var)
      Narrowed.Origin = *Var;
    if (!M) {
      define(I.Result, std::move(Narrowed));
      return;
    }
    MaybeNull Guarded{std::move(Narrowed), M->Guards, M->FromNull};
    Guarded.Guards.push_back(I.Result.Id + 1);
    define(I.Result, std::move(Guarded));
  }
  void inst(const Bound &I) {
    const Value V = value(I.Pointer);
    const auto *P = std::get_if<PointerValue>(&V);
    const std::optional<Term> T = term(I.Pointer);
    const std::optional<unsigned> Origin =
        P && T ? originOf(*T, *P) : std::nullopt;
    if (!Origin) {
      define(I.Result, {});
      return;
    }
    PointerValue At{
        exactly(llvm::APInt(ProofBits, 0)), P->Size, {}, P->SizeTerm, Origin};
    At.MayHoldMore = P->MayHoldMore;
    if (I.Which == BoundOf::Lower && F.RaisesLower) {
      unsigned &Raised = RaisedLower[I.Result.Id];
      if (!Raised) {
        Raised = NumRegs + 1 + NameBlock.size();
        NameBlock.push_back(~0u);
      }
      const llvm::APInt None(ProofBits, 0);
      At.Offset = {};
      At.OffsetTerms = {ScaledTerm{Raised, llvm::APInt(ProofBits, 1)}};
      define(I.Result, std::move(At));
      isAtMostPast(*P, {Term(Raised), None}, IndexablePastBytes);
      return;
    }
    if (I.Which == BoundOf::Upper && P->MayHoldMore)
      At.Offset = {P->Size, std::nullopt};
    else if (I.Which == BoundOf::Upper) {
      At.Offset = {P->Size, P->Size};
      if (P->SizeTerm) {
        At.Offset.Hi.reset();
        At.OffsetTerms = {*P->SizeTerm};
      }
    }
    define(I.Result, std::move(At));
  }
  void inst(const Load &I) {
    std::optional<Term> Held;
    std::optional<Place> P = placeAt(I.Address, I.Type);
    if (P) {
      if (auto It = S->Cells.find(*P); It != S->Cells.end())
        Held = It->second;
    }
    define(I.Result, {});
    Reads[I.Result.Id] = Held;
    if (!Held)
      carryBounds(*S, I.Result, I.Type);
    if (P && !Held) {
      Tracked.insert(I.Result.Id + 1);
      WidestHeld = std::max(WidestHeld, int64_t(sizeOfFixed(Ctx, I.Type)));
      S->Cells[*P] = I.Result.Id + 1;
    }
    holdsByte(I.Address, I.Type, I.Result);
    holdsAsElement(I);
  }
  /// The byte at Address is V until a store or a call.
  void holdsByte(const Operand &Address, QualType T, const Operand &V) {
    const auto *A = std::get_if<Reg>(&Address);
    const std::optional<Term> Byte = term(V);
    if (!A || !Byte || Ghosts.empty() || !T->isIntegerType() ||
        sizeOfFixed(Ctx, T) != 1 ||
        !std::holds_alternative<PointerValue>(value(Address)))
      return;
    if (const auto *Var = std::get_if<unsigned>(&*Byte))
      Tracked.insert(*Var);
    S->Bytes.insert_or_assign(A->Id + 1, *Byte);
  }
  bool provesAtMost(const State &St, const Term &A, const Term &B,
                    const llvm::APInt &C) const {
    if (provesLE(St, A, B, C))
      return true;
    Linear L;
    L.add(A, llvm::APInt(ProofBits, 1));
    L.add(B, -llvm::APInt(ProofBits, 1));
    L.C -= C;
    return provesLinear(St, L);
  }
  /// The place of a 0 after the address in the variable Origin: each address of
  /// one field names the same one.
  ZeroPlace zeroPlace(unsigned Origin) const {
    if (Origin == Zero || Origin > F.Regs.size())
      return {Origin};
    if (const auto *At = std::get_if<FieldAt>(&Address[Origin - 1]))
      return {At->Base, At->Offset};
    const auto *In = std::get_if<SlotAt>(&Address[Origin - 1]);
    const auto &Slots = SlotsOf[Origin - 1];
    if (In && In->Index == Zero && Slots.size() == 1)
      if (auto Name = ObjectIds.find(Slots.front()); Name != ObjectIds.end())
        return {Name->second, In->Offset};
    return {Origin};
  }
  /// What a pointer in bounds counts from, how far it is from there, and the
  /// place of a 0 after that address.
  struct Position {
    PointerValue Bounds;
    unsigned Origin;
    ZeroPlace Zero;
    Measured Offset;
  };
  std::optional<Position> positionOf(const State &St, const Term &P) const {
    Value V = valueOf(St, P);
    const auto *Ptr = std::get_if<PointerValue>(&V);
    const std::optional<unsigned> Origin =
        Ptr ? originOf(P, *Ptr) : std::nullopt;
    if (!Origin)
      return std::nullopt;
    std::optional<Measured> Offset =
        measured(St, *Ptr, Measure::Offset, llvm::APInt(ProofBits, 1));
    if (!Offset)
      return std::nullopt;
    return Position{*Ptr, *Origin, zeroPlace(*Origin), std::move(*Offset)};
  }
  /// The parameter whose value Origin names.
  const ParmVarDecl *parameterNamed(unsigned Origin) const {
    if (Origin == Zero || Origin > F.NumParams)
      return nullptr;
    const auto *Of = dyn_cast<const Decl *>(F.Regs[Origin - 1].Of);
    return dyn_cast_or_null<ParmVarDecl>(Of);
  }
  /// A and B name the values of two parameters, and Sema checks at each call
  /// that they point into different objects: one's first declaration is
  /// 'restrict'.
  bool restrictApart(unsigned A, unsigned B) const {
    const ParmVarDecl *P = parameterNamed(A), *Q = parameterNamed(B);
    const auto *FD = dyn_cast<FunctionDecl>(F.D);
    if (!P || !Q || P == Q || !FD)
      return false;
    return llvm::any_of(std::array{P, Q}, [&](const ParmVarDecl *One) {
      const unsigned I = One->getFunctionScopeIndex();
      const FunctionDecl *First = FD->getFirstDecl();
      return I < First->getNumParams() &&
             First->getParamDecl(I)->getType().isRestrictQualified();
    });
  }
  /// What a pointer may point into: a slot, or what Origin names.
  struct Pointee {
    std::optional<unsigned> Slot;
    unsigned Origin = Zero;
  };
  void addPointees(unsigned Origin, llvm::DenseSet<unsigned> &Seen,
                   llvm::SmallVectorImpl<Pointee> &Out) const {
    if (Origin == Zero || !Seen.insert(Origin).second)
      return;
    auto Arms = JoinedFrom.find(Origin);
    if (Arms == JoinedFrom.end()) {
      Out.push_back({slotNamed(Origin), Origin});
      return;
    }
    for (unsigned Arm : Arms->second)
      addPointees(Arm, Seen, Out);
  }
  /// None for a null pointer; one of no slot and no origin where the state
  /// does not know.
  llvm::SmallVector<Pointee, 2> pointees(const Operand &P) const {
    const auto *R = std::get_if<Reg>(&P);
    if (R && SlotIn[R->Id])
      return {Pointee{SlotIn[R->Id], Zero}};
    const Value V = value(P);
    if (const auto *Null = std::get_if<Interval>(&V);
        Null && Null->Lo && Null->Hi && Null->Lo->isZero() &&
        Null->Hi->isZero())
      return {};
    const PointerValue *Bounds = boundsIn(V);
    const std::optional<Term> T = term(P);
    if (const std::optional<unsigned> Origin =
            Bounds && T ? originOf(*T, *Bounds) : std::nullopt) {
      llvm::SmallVector<Pointee, 2> Out;
      llvm::DenseSet<unsigned> Seen;
      addPointees(*Origin, Seen, Out);
      return Out;
    }
    return {Pointee{}};
  }
  /// Memory may hold an address of Slot where the current instruction runs.
  bool heldInMemory(unsigned Slot) const {
    llvm::BitVector Seen(F.Blocks.size());
    llvm::SmallVector<unsigned, 8> Work;
    for (const Keeper &K : KeptAt[Slot]) {
      if (K.Block == Cur && K.At < CurInst)
        return true;
      Work.push_back(K.Block);
    }
    while (!Work.empty())
      for (unsigned Next : successors(Work.pop_back_val())) {
        if (Next == Cur)
          return true;
        if (!Seen.test(Next)) {
          Seen.set(Next);
          Work.push_back(Next);
        }
      }
    return false;
  }
  /// P and Q point into no common object: two slots, two global variables, a
  /// slot and what a parameter or a global names, a slot whose address no
  /// memory holds yet and any pointer not made from it, or two parameters that
  /// 'restrict' keeps apart.
  bool pointApart(const Operand &P, const Operand &Q) const {
    auto OutsideSlot = [&](unsigned Slot, const Pointee &Of,
                           const Operand &Pointer) {
      if (parameterNamed(Of.Origin) || GlobalNames.count(Of.Origin))
        return true;
      const auto *R = std::get_if<Reg>(&Pointer);
      return !heldInMemory(Slot) && R &&
             !llvm::is_contained(SlotsOf[R->Id], Slot);
    };
    for (const Pointee &A : pointees(P))
      for (const Pointee &B : pointees(Q)) {
        const bool Differ =
            A.Slot && B.Slot ? *A.Slot != *B.Slot
            : A.Slot         ? OutsideSlot(*A.Slot, B, Q)
            : B.Slot         ? OutsideSlot(*B.Slot, A, P)
                             : restrictApart(A.Origin, B.Origin) ||
                                   (A.Origin != B.Origin &&
                                    isGlobal(A.Origin, GlobalKind::Variable) &&
                                    isGlobal(B.Origin, GlobalKind::Variable));
        if (!Differ)
          return false;
      }
    return true;
  }
  bool isGlobal(unsigned Origin, GlobalKind Kind) const {
    auto It = GlobalNames.find(Origin);
    return It != GlobalNames.end() && It->second == Kind;
  }
  /// The effect of a store.
  Reach reachOf(const Store &I) const {
    const uint64_t Bytes = sizeOfFixed(Ctx, I.Type);
    const auto *K = std::get_if<llvm::APSInt>(&I.Value);
    Reach E{Anywhere{}, I.Type, I.Within, /*Zeros=*/K && K->isZero(),
            std::nullopt};
    const auto *A = std::get_if<Reg>(&I.Address);
    if (!A)
      return E;
    const llvm::APInt Size(ProofBits, Bytes);
    if (std::optional<Cell> C = cellAt(I.Address, I.Type)) {
      const Value At = value(I.Address);
      const auto *Ptr = std::get_if<PointerValue>(&At);
      if (C->Index == Zero || (Ptr && within(*S, *Ptr, Size))) {
        E.Where = CellBytes{*C, C->Offset + int64_t(Bytes)};
        return E;
      }
    }
    std::optional<Place> P = placeAt(I.Address, I.Type);
    if (const auto *F = P && Bytes ? std::get_if<FieldPlace>(&*P) : nullptr) {
      E.Where = FieldBytes{*F, F->Offset + int64_t(Bytes)};
    } else {
      const Value At = value(I.Address);
      const auto *Ptr = std::get_if<PointerValue>(&At);
      if (Bytes && Ptr && SlotIn[A->Id] && within(*S, *Ptr, Size))
        E.Where = WholeSlot{*SlotIn[A->Id]};
      else
        E.Where = Anywhere{SlotsOf[A->Id]};
    }
    if (!Bytes || E.Zeros ||
        (S->CallZeros.empty() &&
         S->Cells.lower_bound(ZeroPlace{0}) == S->Cells.end()))
      return E;
    const std::optional<Term> Address = term(I.Address);
    const std::optional<Position> At =
        Address ? positionOf(*S, *Address) : std::nullopt;
    if (At && within(*S, At->Bounds, Size))
      E.Origin = At->Origin;
    return E;
  }
  /// The effects of a call. An effect on an object that no memory holds the
  /// address of, where it asks for one, is none.
  llvm::SmallVector<Reach, 2> reachesOf(const Call &I) const {
    if (const auto *Any = std::get_if<AnyEffect>(&I.Row)) {
      Anywhere Where;
      for (unsigned K = 0; K < I.Args.size(); ++K)
        if (const auto *R = std::get_if<Reg>(&I.Args[K]);
            R && !llvm::is_contained(Any->Except, K))
          Where.Slots.append(SlotsOf[R->Id].begin(), SlotsOf[R->Id].end());
      return {Reach{std::move(Where), {}, {}, false, std::nullopt}};
    }
    llvm::SmallVector<Reach, 2> Out;
    for (const Effect &E : std::get<OnlyEffects>(I.Row).Effects) {
      if (const auto *T = std::get_if<WritesTarget>(&E)) {
        const auto *P = std::get_if<Operand>(&T->Pointer);
        const auto *R = P ? std::get_if<Reg>(P) : nullptr;
        if (!P)
          Out.push_back({GlobalTarget{}, {}, T->Type, T->Zeros, std::nullopt});
        else
          Out.push_back({Target{R ? SlotIn[R->Id] : std::nullopt,
                                R ? llvm::ArrayRef(SlotsOf[R->Id])
                                  : llvm::ArrayRef<unsigned>()},
                         {},
                         T->Type,
                         T->Zeros,
                         std::nullopt});
        continue;
      }
      if (const auto *Only = std::get_if<WritesElements>(&E)) {
        const auto *R = std::get_if<Reg>(&Only->Pointer);
        const auto At = arrayAt(Only->Of.Array, Only->Of.Field);
        const int64_t End =
            At ? At->Offset +
                     int64_t(sizeOfFixed(Ctx, Only->Of.Field->getType()))
               : 0;
        decltype(Reach::Where) Where = Target{R ? SlotIn[R->Id] : std::nullopt,
                                              R ? llvm::ArrayRef(SlotsOf[R->Id])
                                                : llvm::ArrayRef<unsigned>()};
        if (At && At->InSlot)
          Where = CellBytes{Cell{At->Base, Zero, At->Offset, nullptr}, End};
        else if (At)
          Where = FieldBytes{
              FieldPlace{At->Base, At->Offset, nullptr, nullptr, false}, End};
        Out.push_back(
            {std::move(Where),
             {},
             QualType(
                 Only->Of.Field->getType()->getArrayElementTypeNoTypeQual(), 0),
             /*Zeros=*/false,
             std::nullopt,
             &Only->Of});
        continue;
      }
      const WritesObject &O = std::get<WritesObject>(E);
      const auto *R = std::get_if<Reg>(&O.Address);
      const std::optional<unsigned> Sl = R ? SlotIn[R->Id] : std::nullopt;
      if (!Sl)
        Out.push_back({Anywhere{}, {}, {}, false, std::nullopt});
      else if (O.When == ObjectWrite::Always || Escaped[*Sl])
        Out.push_back({WholeSlot{*Sl}, {}, {}, false, std::nullopt});
    }
    return Out;
  }
  /// Ghost is a new count of bytes of one object.
  void defineCount(unsigned Ghost) {
    const llvm::APInt Least(ProofBits, 1),
        Most(ProofBits, SafeCLargestObjectBytes);
    forget({Ghost + 1});
    define(Reg{Ghost}, Interval{Least, Most});
    Tracked.insert(Ghost + 1);
    S->Bounds[factKey(Zero, Ghost + 1)] = FactBound(-Least);
    S->Bounds[factKey(Ghost + 1, Zero)] = FactBound(Most);
  }
  /// The byte at Address is 0. A count the state holds that reaches past the
  /// byte is kept. Where the byte's offset is not known, the 0 is somewhere in
  /// its slot.
  void holdsZeroAt(const Operand &Address, unsigned Ghost) {
    const llvm::APInt One(ProofBits, 1);
    const Value V = value(Address);
    const auto *Ptr = std::get_if<PointerValue>(&V);
    if (!Ptr || !within(*S, *Ptr, One))
      return;
    const Reg A = std::get<Reg>(Address);
    const Term E(Ghost + 1);
    const std::optional<Term> P = term(Address);
    const std::optional<Position> At = positionOf(*S, *P);
    if (!At) {
      const auto *Size =
          SlotIn[A.Id] ? std::get_if<FixedSize>(&F.Slots[*SlotIn[A.Id]].Size)
                       : nullptr;
      auto Name =
          SlotIn[A.Id] ? ObjectIds.find(*SlotIn[A.Id]) : ObjectIds.end();
      if (!Size || Name == ObjectIds.end() ||
          S->Cells.count(ZeroPlace{Name->second}))
        return;
      defineCount(Ghost);
      if (le(*S, E, Term(llvm::APInt(ProofBits, Size->Bytes)),
             llvm::APInt(ProofBits, 0)))
        S->Cells[ZeroPlace{Name->second}] = E;
      return;
    }
    const llvm::APInt Past = At->Offset.Shift + One;
    auto Held = S->Cells.find(At->Zero);
    if (Held != S->Cells.end() &&
        provesAtMost(*S, At->Offset.Base, Held->second, -Past))
      return;
    if (const auto *K = std::get_if<llvm::APInt>(&At->Offset.Base)) {
      S->Cells[At->Zero] = Term(*K + Past);
      return;
    }
    defineCount(Ghost);
    if (!le(*S, E, At->Offset.Base, Past) ||
        !le(*S, At->Offset.Base, E, -Past)) {
      S.reset();
      return;
    }
    S->Cells[At->Zero] = E;
  }
  /// Whether the state has a 0 from where Pointer's bounds start.
  bool holdsZero(const Operand &Pointer) const {
    const std::optional<Term> P = term(Pointer);
    const std::optional<Position> At = P ? positionOf(*S, *P) : std::nullopt;
    return At && S->Cells.count(At->Zero);
  }
  /// The cells from Pointer up to its end hold a 0. Its end is known where it
  /// is an object's or a narrow's; a pointer of unknown bounds is given the
  /// bytes up to and with the 0.
  void holdsZeroFrom(const Terminated &Is, unsigned Ghost) {
    const Operand &Start = Is.Before ? Is.Before->Pointer : Is.Pointer;
    const auto *R = std::get_if<Reg>(&Start);
    const std::optional<Term> P = term(Start);
    const std::optional<Term> Bytes =
        Is.Before ? term(Is.Before->Size) : Term(llvm::APInt(ProofBits, 0));
    if (!R || !P || !S || !Bytes)
      return;
    const llvm::APInt None(ProofBits, 0), One(ProofBits, 1);
    const Term E(Ghost + 1);
    if (std::holds_alternative<std::monostate>(valueOf(*S, *P))) {
      const auto *Var = std::get_if<unsigned>(&*P);
      if (!Var)
        return;
      defineCount(Ghost);
      Tracked.insert(*Var);
      if (!le(*S, Term(None), *Bytes, None) || !le(*S, *Bytes, E, -One)) {
        S.reset();
        return;
      }
      if (MovesZeros && R->Id < F.NumParams && *Var == R->Id + 1)
        Values[R->Id] = ownSize(*Var, E);
      else if (*Var == R->Id + 1 && DefinedIn[R->Id] == Cur)
        Values[R->Id] =
            PointerValue{exactly(None), One, {}, ScaledTerm{E}, std::nullopt};
      else
        S->SizedBy.insert_or_assign(*Var, E);
      S->NotZero.insert(*Var);
      S->Cells[zeroPlace(*Var)] = E;
      return;
    }
    if (Is.Before && !le(*S, Term(None), *Bytes, None)) {
      S.reset();
      return;
    }
    if (endsAtZero(Is.Pointer))
      return;
    const std::optional<Term> From = term(Is.Pointer);
    const std::optional<Position> At =
        From ? positionOf(*S, *From) : std::nullopt;
    if (!At)
      return;
    std::optional<Measured> End;
    if (const std::optional<Term> Of = narrowedTo(*R, *P)) {
      End = Measured{*Of, None};
    } else if (std::optional<unsigned> Sl = slotNamed(At->Origin)) {
      if (const auto *Size = std::get_if<FixedSize>(&F.Slots[*Sl].Size))
        End = Measured{Term(llvm::APInt(ProofBits, Size->Bytes)), None};
    }
    defineCount(Ghost);
    if (auto Of = CarriedSizes.find(At->Origin);
        Of != CarriedSizes.end() &&
        (!le(*S, Term(None), At->Offset.Base, At->Offset.Shift) ||
         !le(*S, E, Term(Of->second), None))) {
      S.reset();
      return;
    }
    if (!le(*S, At->Offset.Base, E, -(At->Offset.Shift + One)) ||
        (End && !le(*S, E, End->Base, End->Shift))) {
      S.reset();
      return;
    }
    S->Cells[At->Zero] = E;
  }
  /// The bytes a narrow gave the pointer P that R reads, where P is still at
  /// their start.
  std::optional<Term> narrowedTo(Reg R, const Term &P) const {
    const Value V = valueOf(*S, P);
    const auto *Is = std::get_if<PointerValue>(&V);
    if (!Is || !atStart(*Is))
      return std::nullopt;
    if (auto It = EndOf.find(R.Id); It != EndOf.end())
      return It->second;
    const auto *Var = std::get_if<unsigned>(&P);
    auto It = Var && !isName(*Var) ? EndOf.find(*Var - 1) : EndOf.end();
    if (It == EndOf.end())
      return std::nullopt;
    const auto *K = std::get_if<llvm::APInt>(&It->second);
    const bool Same = K ? !Is->SizeTerm && Is->Size == *K
                        : Is->SizeTerm == ScaledTerm{It->second};
    return Same ? std::optional(It->second) : std::nullopt;
  }
  /// The bounds of the parameter Param from its address on, with a name for
  /// their size. Each 0 a condition gives it ends within them: E bytes do.
  PointerValue ownSize(unsigned Param, const Term &E) {
    auto [It, New] = CarriedSizes.try_emplace(
        Param, unsigned(NumRegs + 1 + NameBlock.size()));
    if (New)
      NameBlock.push_back(~0u);
    const llvm::APInt None(ProofBits, 0), One(ProofBits, 1),
        Most(ProofBits, SafeCLargestObjectBytes);
    le(*S, E, Term(It->second), None);
    le(*S, Term(It->second), Term(Most), None);
    return PointerValue{
        exactly(None), One, {}, ScaledTerm{It->second}, std::nullopt};
  }
  /// A held byte that is not 0 is not the 0 its ZeroPlace counts to.
  bool passNonzeroBytes(State &St) {
    const llvm::APInt One(ProofBits, 1), Two(ProofBits, 2);
    for (const auto &[Address, Byte] : St.Bytes) {
      const Interval Is = ends(St, Byte);
      const auto *Var = std::get_if<unsigned>(&Byte);
      if (!(Is.Lo && Is.Lo->isStrictlyPositive()) &&
          !(Is.Hi && Is.Hi->isNegative()) && !(Var && St.NotZero.count(*Var)))
        continue;
      const std::optional<Term> P = term(Reg{Address - 1});
      const std::optional<Position> At = P ? positionOf(St, *P) : std::nullopt;
      auto Held = At ? St.Cells.find(At->Zero) : St.Cells.end();
      if (Held == St.Cells.end())
        continue;
      const Term &O = At->Offset.Base, &E = Held->second;
      if (!provesAtMost(St, O, E, -(At->Offset.Shift + One)))
        continue;
      addThresholds(Cmp::Le, O, E, -(At->Offset.Shift + Two));
      if (!le(St, O, E, -(At->Offset.Shift + Two)))
        return false;
    }
    return true;
  }
  /// Pointer's bytes from its offset up to its end hold the 0 its ZeroPlace
  /// counts to.
  bool endsAtZero(const Operand &Pointer) const {
    const std::optional<Term> P = term(Pointer);
    const std::optional<Position> At = P ? positionOf(*S, *P) : std::nullopt;
    auto Held = At ? S->Cells.find(At->Zero) : S->Cells.end();
    if (Held == S->Cells.end() ||
        !within(*S, At->Bounds, llvm::APInt(ProofBits, 0)))
      return false;
    const llvm::APInt One(ProofBits, 1);
    const std::optional<Measured> Size =
        measured(*S, At->Bounds, Measure::Size, One);
    return Size &&
           provesAtMost(*S, At->Offset.Base, Held->second,
                        -(At->Offset.Shift + One)) &&
           provesAtMost(*S, Held->second, Size->Base, Size->Shift);
  }
  void inst(const Store &I) {
    Reach E = reachOf(I);
    E.Stored = spanOf(I);
    storedByComparison(I);
    storesElement(I, E);
    apply(E);
    holdsByte(I.Address, I.Type, I.Value);
    const uint64_t Bytes = sizeOfFixed(Ctx, I.Type);
    WidestHeld = std::max(WidestHeld, int64_t(Bytes));
    if (std::optional<Term> V = term(I.Value)) {
      std::optional<Place> At;
      if (const auto *C = std::get_if<CellBytes>(&E.Where))
        At = C->At;
      else if (const auto *F = std::get_if<FieldBytes>(&E.Where))
        At = F->At;
      if (At) {
        if (const auto *Var = std::get_if<unsigned>(&*V))
          Tracked.insert(*Var);
        S->Cells[*At] = *V;
      }
    }
    if (auto G = Ghosts.find(&I); G != Ghosts.end())
      holdsZeroAt(I.Address, G->second);
  }
  /// A call that wrote a 0 wherever V is not 0 leaves V to say so too.
  void zerosUnless(unsigned V) {
    if (S->CallZeros.empty())
      return;
    const std::optional<State> E = stateWhere(Cmp::Ne, Term(V));
    llvm::SmallVector<std::pair<ZeroUnless, Term>, 2> Said;
    for (const auto &[Z, End] : S->CallZeros)
      if (!E || wrote(*E, Z))
        Said.push_back({{Z.Origin, Cmp::Eq, V}, End});
    S->CallZeros.insert(Said.begin(), Said.end());
  }
  static Shown shownIn(State E) {
    return {std::move(E.Bounds), std::move(E.NotZero)};
  }
  /// The state here where V K 0, or none where it cannot be.
  std::optional<State> stateWhere(Cmp K, const Term &V) {
    State E = *S;
    const Term None(llvm::APInt(ProofBits, 0));
    if (!compare(E, K, V, None) ||
        !assume(E, S->Where, K, V, None, BlockComparisons::Followed))
      return std::nullopt;
    if (const auto *Var = std::get_if<unsigned>(&V);
        Var && K == Cmp::Ne && !notZero(E, *Var))
      return std::nullopt;
    return E;
  }
  /// A stored comparison's result gets the facts each of its outcomes gives.
  void storedByComparison(const Store &I) {
    if (std::optional<Term> V = term(I.Value))
      if (const auto *Var = std::get_if<unsigned>(&*V);
          Var && ComparedBy.count(*Var)) {
        addThresholds(ComparedBy.find(*Var)->second);
        for (Cmp K : {Cmp::Ne, Cmp::Eq}) {
          State E = S->facts();
          std::optional<Shown> Set =
              assume(E, S->Where, K, *V, Term(llvm::APInt(ProofBits, 0)),
                     BlockComparisons::Followed)
                  ? std::optional(shownIn(std::move(E)))
                  : std::nullopt;
          S->Where[{*Var, K}] = std::move(Set);
        }
        zerosUnless(*Var);
      }
  }
  void inst(const Havoc &I) { define(I.Result, {}); }
  void inst(const Length &I) {
    std::optional<Place> P;
    if (const auto *R = std::get_if<Reg>(&I.Pointer);
        R && SlotsOf[R->Id].empty())
      if (std::optional<Term> Base = term(*R))
        if (const auto *Var = std::get_if<unsigned>(&*Base))
          P = LengthPlace{*Var};
    std::optional<Term> Held;
    if (P)
      if (auto It = S->Cells.find(*P); It != S->Cells.end())
        Held = It->second;
    define(I.Result, {});
    Reads[I.Result.Id] = Held;
    if (P && !Held) {
      Tracked.insert(I.Result.Id + 1);
      S->Cells[*P] = I.Result.Id + 1;
    }
    endsBeforeZero(I);
  }
  /// The length is that of the first 0, so its end is at or before the 0 the
  /// ZeroPlace of the string's object counts to.
  void endsBeforeZero(const Length &I) {
    const auto *R = std::get_if<Reg>(&I.Pointer);
    auto From = R ? ReturnedFrom.find(R->Id) : ReturnedFrom.end();
    const std::optional<Term> T =
        term(From == ReturnedFrom.end() ? I.Pointer : From->second);
    const std::optional<Position> At = T ? positionOf(*S, *T) : std::nullopt;
    auto Held = At ? S->Cells.find(At->Zero) : S->Cells.end();
    const auto *K = At ? std::get_if<llvm::APInt>(&At->Offset.Base) : nullptr;
    if (Held == S->Cells.end() || !K)
      return;
    Tracked.insert(I.Result.Id + 1);
    if (!le(*S, Term(I.Result.Id + 1), Held->second,
            -(*K + At->Offset.Shift + llvm::APInt(ProofBits, 1))))
      S.reset();
  }
  void inst(const Call &I) {
    const llvm::SmallVector<Reach, 2> Reaches = reachesOf(I);
    ByPost.clear();
    for (const Reach &E : Reaches)
      if (E.Only)
        keepByPost(E, Reaches);
    for (const Reach &E : Reaches) {
      writesElements(E);
      apply(E);
    }
    define(I.Result, {});
    if (const auto *Of =
            dyn_cast_if_present<const Stmt *>(F.Regs[I.Result.Id].Of))
      if (const auto *Made = dyn_cast<CallExpr>(Of))
        carryBounds(*S, I.Result, Made->getType());
    if (!I.Kept.empty() && I.Kept.front() == ArgAddress::Returned)
      ReturnedFrom.insert_or_assign(I.Result.Id, I.Args.front());
  }
  /// The sum or product C does not wrap here, or not where the pointer Guard is
  /// not null: its operand's range where the other is a constant, else a fact
  /// of the numbered term.
  void holdsNoWrap(const NoWrap &C, std::optional<unsigned> Guard) {
    const std::optional<Term> X = term(C.LHS), Y = term(C.RHS);
    const std::optional<Interval> Range = typeRange(Ctx, C.Type);
    if (!S || !X || !Y || !Range)
      return;
    if (Guard && S->NotZero.count(*Guard))
      Guard = std::nullopt;
    const auto *XV = std::get_if<unsigned>(&*X),
               *YV = std::get_if<unsigned>(&*Y);
    if (XV && YV) {
      if (*XV == Zero || *YV == Zero)
        return;
      const unsigned N =
          numbered(C.Kind, C.Type, Term(numberedAs(*X)), numberedAs(*Y));
      if (Guard)
        S->GuardedFits.insert({*Guard, N});
      else if (!fits(*S, N))
        S.reset();
      return;
    }
    if (!XV && !YV)
      return;
    const Term &V = XV ? *X : *Y;
    const llvm::APInt &K = std::get<llvm::APInt>(XV ? *Y : *X);
    if (!fitsFact(K) || (C.Kind == Arith::Mul && !K.isStrictlyPositive()))
      return;
    const Term Most(C.Kind == Arith::Mul ? Range->Hi->sdiv(K) : *Range->Hi - K);
    const Term Least(C.Kind == Arith::Mul ? Range->Lo->sdiv(K)
                                          : *Range->Lo - K);
    for (const auto &[L, R] : {std::pair(V, Most), std::pair(Least, V)})
      if (Guard)
        guard({*Guard, L, R});
      else if (S && !compare(*S, Cmp::Le, L, R))
        S.reset();
  }
  void guard(const GuardedLE &Record) {
    if (!llvm::is_contained(S->Guarded, Record))
      S->Guarded.push_back(Record);
  }
  /// The array Field at the address A, where it is a constant way from a slot's
  /// start or from a pointer variable.
  std::optional<ArrayPlace> arrayAt(const Operand &A,
                                    const FieldDecl *Field) const {
    const auto *R = std::get_if<Reg>(&A);
    if (!R)
      return std::nullopt;
    if (!SlotsOf[R->Id].empty()) {
      const auto *At = std::get_if<SlotAt>(&Address[R->Id]);
      if (!At || At->Index != Zero || SlotsOf[R->Id].size() != 1)
        return std::nullopt;
      return ArrayPlace{Field, true, SlotsOf[R->Id].front(), At->Offset};
    }
    if (const auto *At = std::get_if<FieldAt>(&Address[R->Id]))
      return ArrayPlace{Field, false, At->Base, At->Offset};
    const std::optional<Term> Base = term(*R);
    const auto *Var = Base ? std::get_if<unsigned>(&*Base) : nullptr;
    if (!Var || *Var == Zero)
      return std::nullopt;
    return ArrayPlace{Field, false, *Var, 0};
  }
  /// T as a variable that T is a constant step from in St, by the numbered
  /// terms, conversions and constant steps that made it.
  Measured rooted(const State &St, const Term &T) const {
    const llvm::APInt None(ProofBits, 0);
    Measured At{T, None};
    for (unsigned Steps = 0; Steps < 8; ++Steps) {
      const auto *V = std::get_if<unsigned>(&At.Base);
      if (!V)
        return {Term(std::get<llvm::APInt>(At.Base) + At.Shift), None};
      if (*V == Zero)
        return {Term(At.Shift), None};
      const unsigned N = numberedAs(St, Term(*V));
      if (N != *V) {
        At.Base = N;
        continue;
      }
      if (isName(*V) || !Shifted[*V - 1])
        break;
      const llvm::APInt &By = Shifted[*V - 1]->K;
      const Term From = Shifted[*V - 1]->Source;
      if (!provesLE(St, Term(*V), From, By) ||
          !provesLE(St, From, Term(*V), -By))
        break;
      At = {From, At.Shift + By};
    }
    return At;
  }
  std::optional<Measured> rooted(const Operand &O) const {
    const std::optional<Term> T = term(O);
    return T ? std::optional(rooted(*S, *T)) : std::nullopt;
  }
  /// X - Y <= C in St.
  bool atMost(const State &St, const Measured &X, const Measured &Y,
              int64_t C) const {
    return provesAtMost(St, X.Base, Y.Base,
                        llvm::APInt(ProofBits, C, /*isSigned=*/true) - X.Shift +
                            Y.Shift);
  }
  static Measured after(const Measured &X, int64_t By) {
    return {X.Base, X.Shift + llvm::APInt(ProofBits, By, /*isSigned=*/true)};
  }
  /// A value that compares as Is with X compares as K with Y in St.
  bool comparesToo(const State &St, Cmp Is, const Measured &X, Cmp K,
                   const Measured &Y) const {
    auto Below = [&](int64_t C) {
      return Is == Cmp::Lt                    ? atMost(St, X, Y, C + 1)
             : Is == Cmp::Le || Is == Cmp::Eq ? atMost(St, X, Y, C)
                                              : false;
    };
    auto Above = [&](int64_t C) {
      return Is == Cmp::Gt                    ? atMost(St, Y, X, C + 1)
             : Is == Cmp::Ge || Is == Cmp::Eq ? atMost(St, Y, X, C)
                                              : false;
    };
    switch (K) {
    case Cmp::Lt:
      return Below(-1);
    case Cmp::Le:
      return Below(0);
    case Cmp::Gt:
      return Above(-1);
    case Cmp::Ge:
      return Above(0);
    case Cmp::Eq:
      return Is == Cmp::Eq && Below(0) && Above(0);
    case Cmp::Ne:
      return Below(-1) || Above(-1) ||
             (Is == Cmp::Ne && atMost(St, X, Y, 0) && atMost(St, Y, X, 0));
    }
    llvm_unreachable("every comparison is handled");
  }
  /// The facts of St show G: its elements are none, or lie in the elements of
  /// facts that each end where the next one starts or later (Lean's
  /// SegHolds.join, shrink and empty).
  bool provesSegment(const State &St, const SegmentFact &G) const {
    if (atMost(St, G.Hi, G.Lo, -1))
      return true;
    llvm::SmallVector<const SegmentFact *, 4> Of;
    for (const SegmentFact &F : St.Segments)
      if (F.Array == G.Array &&
          comparesToo(St, F.Kind, F.Bound, G.Kind, G.Bound))
        Of.push_back(&F);
    llvm::SmallVector<bool, 4> Used(Of.size());
    auto CoversFrom = [&](auto &Self, const Measured &Lo,
                          unsigned Depth) -> bool {
      for (unsigned I = 0; I < Of.size(); ++I) {
        if (Used[I] || !atMost(St, Of[I]->Lo, Lo, 0))
          continue;
        if (atMost(St, G.Hi, Of[I]->Hi, 0))
          return true;
        if (Depth == MostSegmentsJoined)
          continue;
        Used[I] = true;
        const bool Rest = Self(Self, after(Of[I]->Hi, 1), Depth + 1);
        Used[I] = false;
        if (Rest)
          return true;
      }
      return false;
    };
    return CoversFrom(CoversFrom, G.Lo, 1);
  }
  /// One fact alone shows G.
  bool showsSegment(const State &St, const SegmentFact &F,
                    const SegmentFact &G) const {
    return F.Array == G.Array && atMost(St, F.Lo, G.Lo, 0) &&
           atMost(St, G.Hi, F.Hi, 0) &&
           comparesToo(St, F.Kind, F.Bound, G.Kind, G.Bound);
  }
  void addSegment(State &St, const SegmentFact &G) {
    if (atMost(St, G.Hi, G.Lo, -1) ||
        llvm::any_of(St.Segments, [&](const SegmentFact &F) {
          return showsSegment(St, F, G);
        }))
      return;
    llvm::erase_if(St.Segments, [&](const SegmentFact &F) {
      return showsSegment(St, G, F);
    });
    if (St.Segments.size() == MostSegments)
      St.Segments.erase(St.Segments.begin());
    St.Segments.push_back(G);
    for (const Measured *M : {&G.Lo, &G.Hi, &G.Bound})
      if (const auto *V = std::get_if<unsigned>(&M->Base); V && *V != Zero)
        Tracked.insert(*V);
  }
  std::optional<SegmentFact> segmentFact(const Segment &All) const {
    const std::optional<ArrayPlace> Array = arrayAt(All.Of.Array, All.Of.Field);
    const std::optional<Measured> Lo = rooted(All.Of.Lo),
                                  Hi = rooted(All.Of.Hi),
                                  Bound = rooted(All.Bound);
    if (!Array || !Lo || !Hi || !Bound)
      return std::nullopt;
    return SegmentFact{*Array, *Lo, *Hi, All.Kind, *Bound};
  }
  /// What is left of F where the elements from Lo to Hi may change (Lean's
  /// SegHolds.outside).
  llvm::SmallVector<SegmentFact, 2> apartFrom(const SegmentFact &F,
                                              const Measured &Lo,
                                              const Measured &Hi) const {
    if (atMost(*S, F.Hi, Lo, -1) || atMost(*S, Hi, F.Lo, -1))
      return {F};
    llvm::SmallVector<SegmentFact, 2> Left;
    if (atMost(*S, Lo, F.Hi, 1)) {
      Left.push_back(F);
      Left.back().Hi = after(Lo, -1);
    }
    if (atMost(*S, F.Lo, Hi, 1)) {
      Left.push_back(F);
      Left.back().Lo = after(Hi, 1);
    }
    return Left;
  }
  /// G with the element at Index, which has G's property, where that is next to
  /// G's (Lean's SegHolds.grow_up and grow_down).
  SegmentFact grownBy(SegmentFact G, const Measured &Index) const {
    if (atMost(*S, Index, G.Lo, 0) && atMost(*S, G.Lo, Index, 1))
      G.Lo = Index;
    else if (atMost(*S, G.Hi, Index, 0) && atMost(*S, Index, G.Hi, 1))
      G.Hi = Index;
    return G;
  }
  /// E changes no element of the array At (the typed write premise): an element
  /// has no address of its own, so only a write to the struct reaches one.
  bool keepsElements(const Reach &E, const ArrayPlace &At) const {
    if (At.InSlot) {
      if (!reaches(E, At.Base))
        return true;
    } else {
      const auto *Bytes = std::get_if<CellBytes>(&E.Where);
      const auto *Whole = std::get_if<WholeSlot>(&E.Where);
      if ((Bytes || Whole) && (!Escaped[Bytes ? Bytes->At.Slot : Whole->Slot] ||
                               isParameter(At.Base)))
        return true;
    }
    return !E.Within.isNull() &&
           !safec::mayHold(Ctx, E.Within, At.Field->getParent());
  }
  /// The facts that hold after the call of Reaches where its _Post says of each
  /// element E lists what the fact does (Lean's SegHolds.call_post).
  void keepByPost(const Reach &E, llvm::ArrayRef<Reach> Reaches) {
    const std::optional<ArrayPlace> Array =
        arrayAt(E.Only->Array, E.Only->Field);
    const std::optional<Measured> Lo = rooted(E.Only->Lo),
                                  Hi = rooted(E.Only->Hi);
    if (!Array || !Lo || !Hi)
      return;
    for (const SegmentFact &G : S->Segments)
      if (G.Array.Field == E.Only->Field &&
          llvm::all_of(Reaches, [&](const Reach &Other) {
            return &Other == &E ||
                   (Other.Only ? Other.Only->Field != E.Only->Field
                               : keepsElements(Other, G.Array));
          }))
        ByPost.push_back({G, {*Array, *Lo, *Hi, G.Kind, G.Bound}});
  }
  void writesElements(const Reach &E) {
    std::vector<SegmentFact> Kept;
    for (const SegmentFact &F : S->Segments) {
      if (!E.Only) {
        if (keepsElements(E, F.Array))
          Kept.push_back(F);
        continue;
      }
      const std::optional<Measured> Lo = rooted(E.Only->Lo),
                                    Hi = rooted(E.Only->Hi);
      if (F.Array.Field != E.Only->Field)
        Kept.push_back(F);
      else if (Lo && Hi)
        llvm::append_range(Kept, apartFrom(F, *Lo, *Hi));
    }
    S->Segments = std::move(Kept);
  }
  /// The element or field a store writes, and what the store leaves of the
  /// facts on elements: of an array that may be the one written, those whose
  /// comparison the value satisfies, or that do not hold the element.
  void storesElement(const Store &I, const Reach &E) {
    if (!ReadsElements)
      return;
    ByPost.clear();
    const auto *A = std::get_if<Reg>(&I.Address);
    const RegInfo *At = A ? &F.Regs[A->Id] : nullptr;
    if (At && At->Element && !I.Within.isNull() && !I.Within->isVoidType()) {
      const ElementOf &Of = *At->Element;
      const std::optional<Measured> Index = rooted(Of.Index),
                                    V = rooted(I.Value);
      std::vector<SegmentFact> Kept;
      for (const SegmentFact &G : S->Segments)
        if (G.Array.Field != Of.Field ||
            (V && comparesToo(*S, Cmp::Eq, *V, G.Kind, G.Bound)))
          Kept.push_back(G);
        else if (Index)
          llvm::append_range(Kept, apartFrom(G, *Index, *Index));
      S->Segments = std::move(Kept);
      const auto Array = arrayAt(Of.Array, Of.Field);
      if (!Array || !Index || !V)
        return;
      for (SegmentFact G : std::vector<SegmentFact>(S->Segments))
        if (G.Array == *Array && comparesToo(*S, Cmp::Eq, *V, G.Kind, G.Bound))
          addSegment(*S, grownBy(std::move(G), *Index));
      addSegment(*S, {*Array, *Index, *Index, Cmp::Eq, *V});
      return;
    }
    const FieldDecl *Field = At ? At->Field : nullptr;
    llvm::erase_if(S->Segments, [&](const SegmentFact &G) {
      const bool Sibling = Field && Field != G.Array.Field &&
                           !Field->getParent()->isUnion() &&
                           Field->getParent()->getCanonicalDecl() ==
                               G.Array.Field->getParent()->getCanonicalDecl();
      return !Sibling && !keepsElements(E, G.Array);
    });
  }
  /// What the facts on elements say of the one I loads.
  void holdsAsElement(const Load &I) {
    const auto *A = std::get_if<Reg>(&I.Address);
    if (!A || S->Segments.empty() || !F.Regs[A->Id].Element)
      return;
    const ElementOf &Of = *F.Regs[A->Id].Element;
    const std::optional<ArrayPlace> Array = arrayAt(Of.Array, Of.Field);
    const std::optional<Measured> Index = rooted(Of.Index);
    const std::optional<Term> V = term(I.Result);
    if (!Array || !Index || !V)
      return;
    for (const SegmentFact &G : std::vector<SegmentFact>(S->Segments)) {
      if (!(G.Array == *Array) || !atMost(*S, G.Lo, *Index, 0) ||
          !atMost(*S, *Index, G.Hi, 0))
        continue;
      if (!compare(*S, G.Kind, *V, G.Bound.Base, G.Bound.Shift)) {
        S.reset();
        return;
      }
    }
  }
  /// A fact other than a comparison that holds here.
  void holds(const Cond &Fact) {
    if (const auto *All = std::get_if<Segment>(&Fact)) {
      if (const std::optional<SegmentFact> G = segmentFact(*All)) {
        addSegment(*S, *G);
        llvm::erase_if(ByPost, [&](const KeptByPost &K) {
          if (!provesSegment(*S, K.Written))
            return false;
          addSegment(*S, K.Fact);
          return true;
        });
      }
      return;
    }
    if (const Compare *C = comparedWhen(Fact)) {
      const Compare &Test = std::get<Compare>(std::get<When>(Fact).Test);
      const std::optional<Term> Result = term(Test.LHS);
      const std::optional<Term> X = term(C->LHS), Y = term(C->RHS);
      const auto *Var = Result ? std::get_if<unsigned>(&*Result) : nullptr;
      if (!Var || !X || !Y || !S)
        return;
      std::optional<State> E = stateWhere(Test.Kind, *Result);
      const std::optional<unsigned> Tested =
          C->Kind == Cmp::Ne ? nullTested(*X, *Y) : std::nullopt;
      const bool Holds = E && compare(*E, C->Kind, *X, *Y) &&
                         (!Tested || notZero(*E, *Tested));
      S->Where[{*Var, Test.Kind}] =
          Holds ? std::optional(shownIn(std::move(*E))) : std::nullopt;
      return;
    }
    if (const Terminated *T = terminatedWhen(Fact)) {
      const Compare &Test = std::get<Compare>(std::get<When>(Fact).Test);
      const auto *P = std::get_if<Reg>(&T->Pointer);
      std::optional<Term> Result = term(Test.LHS);
      const auto *Var = Result ? std::get_if<unsigned>(&*Result) : nullptr;
      const std::optional<Term> At = P && S ? term(*P) : std::nullopt;
      const std::optional<Position> Pos =
          At ? positionOf(*S, *At) : std::nullopt;
      auto End = P ? EndOf.find(P->Id) : EndOf.end();
      if (Var && Pos && atStart(Pos->Bounds) && End != EndOf.end())
        S->CallZeros.insert_or_assign(
            ZeroUnless{Pos->Origin, negation(Test.Kind), *Var}, End->second);
      return;
    }
    if (const auto *T = std::get_if<Terminated>(&Fact)) {
      holdsZeroFrom(*T, Ghosts.at(&Fact));
      return;
    }
    if (const auto *B = std::get_if<NotBelow>(&Fact)) {
      if (const auto Is = offsetOf(B->Pointer))
        isAtMostPast(Is->first, Is->second, IndexablePastBytes);
      return;
    }
    if (const auto *B = std::get_if<InBounds>(&Fact)) {
      std::optional<Term> T = term(B->Pointer);
      if (const auto *Var = T ? std::get_if<unsigned>(&*T) : nullptr;
          Var && S) {
        if (!notZero(*S, *Var))
          S.reset();
      }
      if (carriedHolds(*B))
        return;
      if (std::optional<PointerValue> P = assumedBounds(B->Pointer, B->Size))
        Values[std::get<Reg>(B->Pointer).Id] = std::move(*P);
      else
        sizeHeld(B->Pointer, B->Size);
      return;
    }
    if (const InBounds *B = boundsOrNull(Fact)) {
      if (std::optional<PointerValue> P = assumedBounds(B->Pointer, B->Size)) {
        unsigned R = std::get<Reg>(B->Pointer).Id;
        if (std::holds_alternative<PointerValue>(Values[R]))
          Values[R] = std::move(*P);
        else
          Values[R] = MaybeNull{
              std::move(*P), {R + 1}, exactly(llvm::APInt(ProofBits, 0))};
      } else
        sizeHeld(B->Pointer, B->Size);
      return;
    }
    if (const auto *R = std::get_if<HasRoom>(&Fact)) {
      const llvm::APSInt One = Ctx.MakeIntValue(1, Ctx.getSizeType());
      if (std::holds_alternative<PointerValue>(value(R->Pointer)) ||
          proves(Compare{Cmp::Ge, Ctx.getSizeType(), R->Size, One}))
        holds(InBounds{R->Pointer, R->Size});
      else
        holds(When{NonNull{R->Pointer}, InBounds{R->Pointer, R->Size}});
      return;
    }
    if (const auto *Sum = std::get_if<NoWrap>(&Fact))
      return holdsNoWrap(*Sum, std::nullopt);
    const auto *G = std::get_if<When>(&Fact);
    const auto *Test = G ? std::get_if<NonNull>(&G->Test) : nullptr;
    if (const auto *Sum = Test ? std::get_if<NoWrap>(&G->Then) : nullptr) {
      const std::optional<Term> P = term(Test->Pointer);
      const auto *Var = P ? std::get_if<unsigned>(&*P) : nullptr;
      if (Var)
        holdsNoWrap(*Sum, *Var);
      return;
    }
    if (const auto *C = Test ? std::get_if<Compare>(&G->Then) : nullptr;
        C && C->Kind == Cmp::Le) {
      std::optional<Term> P = term(Test->Pointer);
      const auto *Var = P ? std::get_if<unsigned>(&*P) : nullptr;
      std::optional<Term> X = term(C->LHS), Y = term(C->RHS);
      if (!Var || !X || !Y || !S)
        return;
      guard({*Var, *X, *Y});
      if (S->NotZero.count(*Var) && !compare(*S, Cmp::Le, *X, *Y))
        S.reset();
      return;
    }
  }
  /// The pointer a string is converted to has exactly the bytes that Is states.
  void endsAfterString(const Cond &Is) {
    const auto *In = std::get_if<InBounds>(&Is);
    if (!MovesZeros || !In || !std::holds_alternative<Reg>(In->Size))
      return;
    if (const std::optional<Term> Bytes = term(In->Size))
      EndOf.insert_or_assign(std::get<Reg>(In->Pointer).Id, *Bytes);
  }
  void inst(const Assume &I) {
    const auto *C = std::get_if<Compare>(&I.Fact);
    if (!C) {
      if (I.Why == AssumeSource::StringLength)
        endsAfterString(I.Fact);
      return holds(I.Fact);
    }
    std::optional<Term> X = term(C->LHS), Y = term(C->RHS);
    if (!C->Type->isIntegralOrEnumerationType()) {
      std::optional<unsigned> Var =
          C->Kind == Cmp::Ne && X && Y ? nullTested(*X, *Y) : std::nullopt;
      if (Var && !notZero(*S, *Var))
        S.reset();
      return;
    }
    if (I.Why == AssumeSource::TypeRange)
      narrowDefinition(*C);
    if (I.Why == AssumeSource::LoopInvariant && X && Y) {
      addThresholds({C->Kind, *X, *Y, llvm::APInt(ProofBits, 0)});
      want(C->Kind, *X, *Y);
    }
    if (X && Y && !compare(*S, C->Kind, *X, *Y))
      S.reset();
    if (I.Why == AssumeSource::TypeRange)
      return;
    narrowDefinition(*C);
    for (const std::optional<Term> *Of : {&X, &Y})
      if (const auto *V = S && *Of ? std::get_if<unsigned>(&**Of) : nullptr;
          V && *V != Zero && !isName(*V) && !seed(*S, *V))
        S.reset();
  }
  /// Increment 3's source rule: an assume that a pointer register has a
  /// constant number of bytes gives it that many from offset zero, within the
  /// block that defines it, in place of any bounds it had: a flexible array
  /// member's count reaches past the bounds of the struct it is reached from.
  /// None where the rule does not apply.
  std::optional<PointerValue> assumedBounds(const Operand &Pointer,
                                            const Operand &Bytes) const {
    const auto *R = std::get_if<Reg>(&Pointer);
    if (!R || DefinedIn[R->Id] != Cur || Reads[R->Id] ||
        std::holds_alternative<Interval>(Values[R->Id]))
      return std::nullopt;
    std::optional<Term> Size = term(Bytes);
    return S && Size ? boundsOf(*S, *Size) : std::nullopt;
  }
  /// The bytes from offset zero a pointer has when an assume gives it Size
  /// bytes, read in St: none unless Size is known non-negative.
  std::optional<PointerValue> boundsOf(const State &St,
                                       const Term &Size) const {
    Value N = valueOf(St, Size);
    const auto *Count = std::get_if<Interval>(&N);
    if (!Count || !Count->Lo || Count->Lo->isNegative())
      return std::nullopt;
    if (Count->Hi && *Count->Lo == *Count->Hi)
      return PointerValue{exactly(llvm::APInt(ProofBits, 0)), *Count->Lo};
    if (std::holds_alternative<unsigned>(Size))
      return PointerValue{
          exactly(llvm::APInt(ProofBits, 0)), *Count->Lo, {}, ScaledTerm{Size}};
    return std::nullopt;
  }
  /// The same rule for a pointer that carries its bounds and a constant size:
  /// it states where the pointer is in them. False where the rule does not
  /// apply.
  bool carriedHolds(const InBounds &B) {
    const std::optional<Term> P = term(B.Pointer), N = term(B.Size);
    const auto *Bytes = N ? std::get_if<llvm::APInt>(&*N) : nullptr;
    const std::optional<Position> At =
        S && P && Bytes ? positionOf(*S, *P) : std::nullopt;
    const auto Of = At ? CarriedSizes.find(At->Origin) : CarriedSizes.end();
    if (Of == CarriedSizes.end())
      return false;
    if (!le(*S, Term(llvm::APInt(ProofBits, 0)), At->Offset.Base,
            At->Offset.Shift) ||
        !le(*S, At->Offset.Base, Term(Of->second),
            -(At->Offset.Shift + *Bytes)))
      S.reset();
    return true;
  }
  /// P is where a check lets a step or a conversion take an __indexable
  /// pointer: not below its bounds, and near their end.
  bool lands(const PointerValue &P) const {
    return notBelow(*S, P) && isPastBy(*S, P, IndexablePastBytes);
  }
  /// At, the offset of a pointer with the bounds P, is not below them, nor more
  /// than Past bytes past their end.
  void isAtMostPast(const PointerValue &P, const Measured &At,
                    std::optional<uint64_t> Past) {
    const llvm::APInt None(ProofBits, 0), One(ProofBits, 1),
        Largest(ProofBits, SafeCLargestObjectBytes);
    if (!le(*S, Term(None), At.Base, At.Shift)) {
      S.reset();
      return;
    }
    if (!Past)
      return;
    const llvm::APInt Most(ProofBits, *Past);
    const std::optional<Measured> Size =
        P.MayHoldMore ? std::nullopt : measured(*S, P, Measure::Size, One);
    if (!le(*S, At.Base, Term(None), Largest + Most - At.Shift) ||
        (Size && !le(*S, At.Base, Size->Base, Size->Shift - At.Shift + Most)))
      S.reset();
  }
  /// A pointer's own bounds and offset, where its value states them.
  std::optional<std::pair<PointerValue, Measured>>
  offsetOf(const Operand &Pointer) const {
    const Value V = value(Pointer);
    const auto *P = std::get_if<PointerValue>(&V);
    const std::optional<Measured> At =
        S && P ? measured(*S, *P, Measure::Offset, llvm::APInt(ProofBits, 1))
               : std::nullopt;
    if (!At)
      return std::nullopt;
    return std::pair(*P, *At);
  }
  /// The same rule for a pointer whose term is not its own register (a load
  /// of a held cell, or an unchanged narrow of one): the state records that
  /// its term has Bytes, until the term or Bytes is redefined
  /// (Cond.bounds_frame), and the term reads so where it has no pointer value
  /// of its own. Not for an integer or constant term.
  void sizeHeld(const Operand &Pointer, const Operand &Bytes) {
    std::optional<Term> T = term(Pointer), Size = term(Bytes);
    const auto *R = std::get_if<Reg>(&Pointer);
    const auto *Var = T ? std::get_if<unsigned>(&*T) : nullptr;
    if (!S || !R || !Var || *Var == R->Id + 1 || !Size ||
        (!isName(*Var) && std::holds_alternative<Interval>(Values[*Var - 1])))
      return;
    S->SizedBy.insert_or_assign(*Var, *Size);
  }
  /// Increment 1's rule: an assume comparing a register with a constant
  /// narrows the register's value within the block that defines it.
  void narrowDefinition(const Compare &C) {
    const auto *R = std::get_if<Reg>(&C.LHS);
    const auto *K = std::get_if<llvm::APSInt>(&C.RHS);
    Cmp Kind = C.Kind;
    if (!R || !K) {
      R = std::get_if<Reg>(&C.RHS);
      K = std::get_if<llvm::APSInt>(&C.LHS);
      static const Cmp Mirror[] = {Cmp::Gt, Cmp::Ge, Cmp::Lt,
                                   Cmp::Le, Cmp::Eq, Cmp::Ne};
      Kind = Mirror[static_cast<unsigned>(Kind)];
    }
    if (!R || !K || DefinedIn[R->Id] != Cur || Reads[R->Id] ||
        std::holds_alternative<PointerValue>(Values[R->Id]) ||
        std::holds_alternative<MaybeNull>(Values[R->Id]))
      return;
    std::optional<llvm::APInt> Bound = widen(*K);
    if (!Bound)
      return;
    Interval V;
    if (const auto *Known = std::get_if<Interval>(&Values[R->Id]))
      V = *Known;
    auto Raise = [&](const llvm::APInt &Lo) {
      if (!V.Lo || V.Lo->slt(Lo))
        V.Lo = Lo;
    };
    auto Lower = [&](const llvm::APInt &Hi) {
      if (!V.Hi || Hi.slt(*V.Hi))
        V.Hi = Hi;
    };
    llvm::APInt One(ProofBits, 1);
    switch (Kind) {
    case Cmp::Lt:
      Lower(*Bound - One);
      break;
    case Cmp::Le:
      Lower(*Bound);
      break;
    case Cmp::Gt:
      Raise(*Bound + One);
      break;
    case Cmp::Ge:
      Raise(*Bound);
      break;
    case Cmp::Eq:
      Raise(*Bound);
      Lower(*Bound);
      break;
    case Cmp::Ne:
      return;
    }
    if (V.Lo && V.Hi && V.Hi->slt(*V.Lo))
      return;
    Values[R->Id] = V;
  }
  /// What follows a check runs only where it passed (Lean's check_passed), so
  /// one not proven is reported and then assumed: the first check to fail
  /// follows only checks that passed. One in __unsafe code is not reported.
  void inst(const Check &I) {
    Steps = Recording ? LinearBudget : UnsettledBudget;
    const bool Holds = proves(I.Fact) || provesWhereNotExcused(I.Fact);
    Steps = LinearBudget;
    if (Recording) {
      Outcomes[&I] = Holds ? Outcome::Proven : failure(I.Fact);
    } else if (Holds) {
      Assumed.erase(&I);
    } else {
      Assumed.insert(&I);
      if (const auto *C = std::get_if<Compare>(&I.Fact);
          C && isContract(I.Kind))
        if (std::optional<Term> X = term(C->LHS), Y = term(C->RHS);
            X && Y && C->Type->isIntegralOrEnumerationType())
          WantsMore |= want(C->Kind, *X, *Y);
    }
    if (const auto *T = Holds ? std::get_if<Terminated>(&I.Fact) : nullptr;
        T && !holdsZero(T->Pointer))
      holds(I.Fact);
    else if ((!Holds || (Repeating && Assumed.count(&I))) &&
             !Sem.isInSafeCUnsafeRegion(I.E->getBeginLoc()) &&
             !Sem.getSourceManager().isInSystemHeader(I.E->getExprLoc()))
      passed(I.Fact);
  }
  /// Fact asks for a 0 or a comparison unless a result says not, or for bounds
  /// unless a pointer is null, and it holds wherever that does not say so.
  bool provesWhereNotExcused(const Cond &Fact) {
    if (const InBounds *B = boundsOrNull(Fact)) {
      const std::optional<Term> At = S ? term(B->Pointer) : std::nullopt,
                                N = S ? term(B->Size) : std::nullopt;
      const auto *V = At ? std::get_if<unsigned>(&*At) : nullptr;
      if (!V || !N || !S->Where.count({*V, Cmp::Ne}))
        return false;
      const std::optional<State> E = stateWhere(Cmp::Ne, *At);
      if (!E)
        return true;
      const Value P = valueOf(*E, *At);
      const auto *Ptr = std::get_if<PointerValue>(&P);
      return Ptr && within(*E, *Ptr, *N);
    }
    if (const Compare *C = comparedWhen(Fact)) {
      const Compare &Test = std::get<Compare>(std::get<When>(Fact).Test);
      const std::optional<Term> Result = S ? term(Test.LHS) : std::nullopt;
      std::optional<State> E =
          Result ? stateWhere(Test.Kind, *Result) : std::nullopt;
      if (!Result || !E)
        return Result.has_value();
      std::swap(S, E);
      const bool Holds = proves(*C);
      std::swap(S, E);
      return Holds;
    }
    const Terminated *T = terminatedWhen(Fact);
    const Compare *Test =
        T ? &std::get<Compare>(std::get<When>(Fact).Test) : nullptr;
    const std::optional<Term> R = T && S ? term(Test->LHS) : std::nullopt;
    if (!R || S->CallZeros.empty())
      return false;
    const std::optional<State> E = stateWhere(Test->Kind, *R);
    return !E || terminatedByCall(*E, T->Pointer);
  }
  /// Why the state does not prove Fact.
  Outcome failure(const Cond &Fact) const {
    if (const auto *C = std::get_if<Compare>(&Fact)) {
      if (C->Kind != Cmp::Eq)
        return Outcome::Unproven;
      return proves(Compare{Cmp::Le, C->Type, C->LHS, C->RHS})
                 ? Outcome::LowerFails
                 : Outcome::UpperFails;
    }
    const auto *In = std::get_if<InBounds>(&Fact);
    if (!In)
      return Outcome::Unproven;
    const Value P = value(In->Pointer);
    const auto *M = std::get_if<MaybeNull>(&P);
    const auto *Ptr = M ? &M->Bounds : std::get_if<PointerValue>(&P);
    if (!Ptr)
      return Outcome::Unproven;
    const std::optional<Term> N = term(In->Size);
    const Value NV = N ? valueOf(*S, *N) : Value();
    const auto *Count = std::get_if<Interval>(&NV);
    const bool Lower = notBelow(*S, *Ptr);
    const bool Upper = Count && notPast(*S, *Ptr, *N, *Count);
    if (Lower && Upper)
      return Outcome::Unproven;
    return Lower ? Outcome::UpperFails
                 : (Upper ? Outcome::LowerFails : Outcome::BothFail);
  }
  /// What a failed check gives where it passed, but a comparison the state
  /// contradicts: what follows a check that always fails is still checked.
  void passed(const Cond &Fact) {
    if (const auto *C = std::get_if<Compare>(&Fact)) {
      std::optional<Term> X = term(C->LHS), Y = term(C->RHS);
      if (!X || !Y)
        return;
      State Before = *S;
      if (!compare(*S, C->Kind, *X, *Y))
        S = std::move(Before);
      return;
    }
    holds(Fact);
  }

  /// Runs block B from its state; true if an edge's state changed.
  bool runBlock(unsigned B) {
    S = In[B];
    Cur = B;
    if (S) {
      llvm::SmallVector<unsigned, 32> Defined;
      for (const Instruction &I : F.Blocks[B].Insts)
        if (std::optional<Reg> R = result(I)) {
          Defined.push_back(R->Id + 1);
          S->Computed.reset(R->Id + 1);
          if (auto Of = CarriedBounds.find(R->Id); Of != CarriedBounds.end())
            Defined.append(Of->second.begin(), Of->second.end());
          if (auto Of = RaisedLower.find(R->Id); Of != RaisedLower.end())
            Defined.push_back(Of->second);
        }
      forget(Defined);
    }
    Pending.clear();
    ByPost.clear();
    ComparedBy.clear();
    CombinedOf.clear();
    for (const Instruction &I : F.Blocks[B].Insts) {
      if (!S) {
        if (const auto *C = std::get_if<Check>(&I); C && Recording)
          Outcomes[C] = Outcome::Proven;
        continue;
      }
      CurInst = &I;
      std::visit([&](const auto &X) { inst(X); }, I);
    }
    bool Changed = false;
    auto SetOut = [&](unsigned T, std::optional<State> V) {
      std::optional<State> &Slot = Out[{B, T}];
      if (Slot != V) {
        Slot = std::move(V);
        Changed = true;
      }
    };
    const Terminator &T = F.Blocks[B].Term;
    if (const auto *Jump = std::get_if<Br>(&T)) {
      SetOut(Jump->Target, S);
    } else if (const auto *Branch = std::get_if<CondBr>(&T)) {
      const Compare &C = Branch->Condition;
      std::optional<Term> X = S ? term(C.LHS) : std::nullopt;
      std::optional<Term> Y = S ? term(C.RHS) : std::nullopt;
      std::optional<Compared> Is =
          X && Y ? compared(C.Kind, C.Type, *X, *Y) : std::nullopt;
      if (Is)
        addThresholds(*Is);
      if (X && Y && std::holds_alternative<Reg>(C.LHS) &&
          std::holds_alternative<Reg>(C.RHS))
        for (const Term *Of : {&*X, &*Y})
          if (const auto *V = std::get_if<unsigned>(Of))
            Limits.insert(*V);
      std::optional<unsigned> Tested;
      if (X && Y &&
          (C.Type->isPointerType() || C.Type->isIntegralOrEnumerationType()))
        Tested = nullTested(*X, *Y);
      if (Branch->Then == Branch->Else) {
        SetOut(Branch->Then, S);
      } else {
        for (auto [Target, Kind] :
             {std::pair(Branch->Then, C.Kind),
              std::pair(Branch->Else, negation(C.Kind))}) {
          std::optional<State> E = S;
          if (E && Is && !compare(*E, Kind, Is->X, Is->Y, Is->By))
            E.reset();
          if (E && Is && (Tested || C.Type->isIntegralOrEnumerationType()) &&
              !assume(*E, E->Where, Kind, *X, *Y, BlockComparisons::Followed))
            E.reset();
          if (E && X && Y && C.Type->isPointerType() && Kind == Cmp::Ne &&
              !compare(*E, Kind, *X, *Y))
            E.reset();
          if (E && Tested && Kind == Cmp::Ne && !notZero(*E, *Tested))
            E.reset();
          if (E && Tested && Kind == Cmp::Ne)
            if (Term Source = through(Term(*Tested));
                Source != Term(*Tested) &&
                provesLE(*E, Term(*Tested), Source,
                         llvm::APInt(ProofBits, 0)) &&
                provesLE(*E, Source, Term(*Tested),
                         llvm::APInt(ProofBits, 0)) &&
                !notZero(*E, std::get<unsigned>(Source)))
              E.reset();
          for (const Shift &Sh : Pending)
            if (E)
              if (std::optional<bool> Added = shift(*E, Sh); Added && !*Added)
                E.reset();
          if (E && !passNonzeroBytes(*E))
            E.reset();
          SetOut(Target, std::move(E));
        }
      }
    }
    return Changed;
  }
  /// The register a pointer comparison of X and Y with 0 tests, if it is one.
  std::optional<unsigned> nullTested(const Term &X, const Term &Y) const {
    for (auto [Var, K] : {std::pair(&X, &Y), std::pair(&Y, &X)}) {
      const auto *V = std::get_if<unsigned>(Var);
      const auto *C = std::get_if<llvm::APInt>(K);
      if (V && C && C->isZero() && *V != Zero)
        return *V;
    }
    return std::nullopt;
  }
  Term through(Term T) const {
    while (const auto *V = std::get_if<unsigned>(&T)) {
      if (*V == Zero || isName(*V) || !Converted[*V - 1])
        break;
      T = *Converted[*V - 1];
    }
    return T;
  }
  /// The bounds the comparison Is names, and those of each comparison a
  /// register it tests against 0 holds.
  void addThresholds(const Compared &Is) {
    addThresholds(Is.Kind, through(Is.X), through(Is.Y), Is.By);
    if (!Is.By.isZero()) {
      addThresholds(Is.Kind, through(Is.X), through(Is.Y));
      return;
    }
    std::optional<unsigned> Held = testedAgainstZero(Is.Kind, Is.X, Is.Y);
    if (!Held)
      return;
    if (auto It = ComparedBy.find(*Held); It != ComparedBy.end())
      addThresholds(It->second);
    if (auto It = CombinedOf.find(*Held); It != CombinedOf.end())
      for (const Term &Operand : {It->second.X, It->second.Y})
        addThresholds({Cmp::Ne, Operand, Term(llvm::APInt(ProofBits, 0)),
                       llvm::APInt(ProofBits, 0)});
  }
  void addThreshold(uint64_t K, const llvm::APInt &M) {
    if (!fitsFact(M))
      return;
    auto &List = Thresholds[K];
    if (!llvm::is_contained(List, M))
      List.push_back(M);
  }
  /// Name, which a join gives to what V is on one arm, is compared with what V
  /// is.
  void renameThresholds(unsigned V, unsigned Name) {
    ComparedNames.insert(Name);
    llvm::SmallVector<std::pair<uint64_t, llvm::APInt>, 8> Same;
    for (const auto &[K, List] : Thresholds) {
      const unsigned X = factLeft(K), Y = factRight(K);
      if ((X == V && Y != Name) || (Y == V && X != Name))
        for (const llvm::APInt &M : List)
          Same.push_back({X == V ? factKey(Name, Y) : factKey(X, Name), M});
    }
    for (const auto &[K, M] : Same)
      addThreshold(K, M);
  }
  /// The bounds a comparison of X and Y states on its two edges, and one more
  /// than each (static-bounds.md, Loops); an equality states both orders.
  void addThresholds(Cmp K, const Term &X, const Term &Y,
                     const llvm::APInt &By = llvm::APInt(ProofBits, 0)) {
    for (const Term &T : {X, Y})
      if (const auto *V = std::get_if<unsigned>(&T))
        ComparedNames.insert(*V);
    auto Base = [&](Term T) -> std::pair<Term, llvm::APInt> {
      const auto *V = std::get_if<unsigned>(&T);
      if (V && *V != Zero && !isName(*V) && Shifted[*V - 1])
        return {through(Term(Shifted[*V - 1]->Source)), Shifted[*V - 1]->K};
      return {T, llvm::APInt(ProofBits, 0)};
    };
    auto StateBound = [&](const Term &A, const Term &B, llvm::APInt N) {
      const auto *KA = std::get_if<llvm::APInt>(&A);
      const auto *KB = std::get_if<llvm::APInt>(&B);
      if (KA && KB)
        return;
      if (KB)
        N += *KB;
      if (KA)
        N -= *KA;
      for (int64_t Extra : {0, 1}) {
        llvm::APInt M = N + llvm::APInt(ProofBits, Extra);
        if (!fitsFact(M))
          continue;
        addThreshold(factKey(KA ? Zero : std::get<unsigned>(A),
                             KB ? Zero : std::get<unsigned>(B)),
                     M);
      }
    };
    auto Add = [&](const Term &A, const Term &B, int64_t C) {
      llvm::APInt N(ProofBits, C, true);
      N += &A == &X ? By : -By;
      StateBound(A, B, N);
      auto [SA, CA] = Base(A);
      auto [SB, CB] = Base(B);
      if (!(SA == A) || !(SB == B))
        StateBound(SA, SB, N - CA + CB);
    };
    switch (K) {
    case Cmp::Lt:
      Add(X, Y, -1);
      Add(Y, X, 0);
      break;
    case Cmp::Le:
      Add(X, Y, 0);
      Add(Y, X, -1);
      break;
    case Cmp::Gt:
      Add(Y, X, -1);
      Add(X, Y, 0);
      break;
    case Cmp::Ge:
      Add(Y, X, 0);
      Add(X, Y, -1);
      break;
    case Cmp::Eq:
    case Cmp::Ne:
      Add(X, Y, 0);
      Add(Y, X, 0);
      break;
    }
  }

  /// The register that I assumes a comparison of with a constant.
  static std::optional<Reg> comparedWithConstant(const Instruction &I) {
    const auto *A = std::get_if<Assume>(&I);
    const auto *Is = A ? std::get_if<Compare>(&A->Fact) : nullptr;
    if (!Is)
      return std::nullopt;
    const auto *X = std::get_if<Reg>(&Is->LHS), *Y = std::get_if<Reg>(&Is->RHS);
    if (!X == !Y)
      return std::nullopt;
    return X ? *X : *Y;
  }
  void findLive(const std::vector<unsigned> &PostOrder) {
    const unsigned NumSlots = F.Slots.size();
    std::vector<llvm::BitVector> Live(F.Blocks.size(),
                                      llvm::BitVector(NumRegs + NumSlots));
    std::vector<std::optional<unsigned>> StartOf(NumRegs);
    for (const Block &B : F.Blocks)
      for (const Instruction &I : B.Insts)
        if (const auto *A = std::get_if<SlotAddr>(&I))
          StartOf[A->Result.Id] = A->Slot;
    auto Overwritten = [&](const Instruction &I) -> std::optional<unsigned> {
      const auto *St = std::get_if<Store>(&I);
      const auto *R = St ? std::get_if<Reg>(&St->Address) : nullptr;
      if (!R || !StartOf[R->Id])
        return std::nullopt;
      const auto *Size = std::get_if<FixedSize>(&F.Slots[*StartOf[R->Id]].Size);
      return Size && Size->Bytes != 0 &&
                     Size->Bytes == sizeOfFixed(Ctx, St->Type)
                 ? StartOf[R->Id]
                 : std::nullopt;
    };
    for (bool Changed = true; Changed;) {
      Changed = false;
      for (unsigned B : PostOrder) {
        const Block &Bl = F.Blocks[B];
        llvm::BitVector L(NumRegs + NumSlots);
        for (unsigned Sc : successors(B))
          L |= Live[Sc];
        auto Use = [&](const Operand &O) {
          if (const auto *R = std::get_if<Reg>(&O)) {
            L.set(R->Id);
            for (unsigned Sl : SlotsOf[R->Id])
              L.set(NumRegs + Sl);
          }
        };
        if (const auto *T = std::get_if<CondBr>(&Bl.Term)) {
          Use(T->Condition.LHS);
          Use(T->Condition.RHS);
        } else if (const auto *T = std::get_if<Ret>(&Bl.Term); T && T->Value) {
          Use(*T->Value);
        }
        for (const Instruction &I : llvm::reverse(Bl.Insts)) {
          if (std::optional<Reg> R = result(I))
            L.reset(R->Id);
          if (std::optional<unsigned> Sl = Overwritten(I)) {
            const auto &St = std::get<Store>(I);
            L.reset(NumRegs + *Sl);
            L.set(std::get<Reg>(St.Address).Id);
            Use(St.Value);
            continue;
          }
          for (const Operand *O : uses(I))
            Use(*O);
        }
        if (L != Live[B]) {
          Live[B] = std::move(L);
          Changed = true;
        }
      }
    }
    for (unsigned B = 0; B < F.Blocks.size(); ++B)
      for (unsigned R : Live[B].set_bits())
        if (R < NumRegs)
          LiveIn[B].push_back(R);
        else
          SlotsLiveIn[B].set(R - NumRegs);
    llvm::BitVector Used(NumRegs + NumSlots);
    auto Use = [&](const Operand &O) {
      if (const auto *R = std::get_if<Reg>(&O)) {
        Used.set(R->Id);
        for (unsigned Sl : SlotsOf[R->Id])
          Used.set(NumRegs + Sl);
      }
    };
    for (const Block &B : F.Blocks)
      if (const auto *T = std::get_if<CondBr>(&B.Term)) {
        Use(T->Condition.LHS);
        Use(T->Condition.RHS);
      } else if (const auto *T = std::get_if<Ret>(&B.Term); T && T->Value) {
        Use(*T->Value);
      }
    for (unsigned Before = ~0u; Before != Used.count();) {
      Before = Used.count();
      for (unsigned B : PostOrder)
        for (const Instruction &I : llvm::reverse(F.Blocks[B].Insts)) {
          if ((std::holds_alternative<Op>(I) ||
               std::holds_alternative<Load>(I)) &&
              !Used.test(result(I)->Id))
            continue;
          if (const std::optional<Reg> Of = comparedWithConstant(I);
              Of && !Used.test(Of->Id))
            continue;
          if (const std::optional<unsigned> Sl = Overwritten(I)) {
            if (Used.test(NumRegs + *Sl))
              Use(std::get<Store>(I).Value);
            continue;
          }
          for (const Operand *O : uses(I))
            Use(*O);
        }
    }
    for (unsigned Sl = 0; Sl < NumSlots; ++Sl)
      if (Used.test(NumRegs + Sl))
        SlotsUsed.set(Sl);
  }
  /// Whether block B or a later one may read place P.
  bool isLive(unsigned B, const Place &P) const {
    const auto *C = std::get_if<Cell>(&P);
    return !C || SlotsLiveIn[B].test(C->Slot);
  }

  /// The variables a block entered from Arms can still read: its live
  /// registers, what Arms' cells and conditional facts hold, each variable that
  /// states one of these, the start of each balanced sum, each product that is
  /// a lower bound of one, and what the stride of one counts from. The key of a
  /// set in Where is none by itself: no test can reach the set of a value that
  /// nothing else reads.
  llvm::DenseSet<unsigned> readable(unsigned B,
                                    llvm::ArrayRef<const State *> Arms) const {
    llvm::DenseSet<unsigned> Out;
    llvm::SmallVector<unsigned, 64> Work;
    auto Add = [&](unsigned V) {
      if (V != Zero && Out.insert(V).second)
        Work.push_back(V);
    };
    auto AddTerm = [&](const Term &T) {
      if (const auto *V = std::get_if<unsigned>(&T))
        Add(*V);
    };
    auto AddBounds = [&](const PointerValue &P) {
      for (const ScaledTerm &T : P.OffsetTerms)
        AddTerm(T.T);
      if (P.SizeTerm)
        AddTerm(P.SizeTerm->T);
    };
    for (unsigned R : LiveIn[B])
      Add(R + 1);
    for (unsigned V : JoinedSizes)
      Add(V);
    llvm::SmallDenseMap<unsigned, llvm::SmallVector<unsigned, 1>, 4> AtLeast;
    for (const auto &[Key, C] : Arms[0]->Bounds)
      if (auto It = NumberedOperands.find(factLeft(Key));
          It != NumberedOperands.end() && It->second.Kind == Arith::Mul)
        AtLeast[factRight(Key)].push_back(factLeft(Key));
    for (const State *A : Arms) {
      for (const auto &Held : A->Cells)
        if (isLive(B, Held.first))
          AddTerm(Held.second);
      for (const auto &Sized : A->SizedBy)
        AddTerm(Sized.second);
      for (const GuardedLE &G : A->Guarded) {
        Add(G.Guard);
        AddTerm(G.LHS);
        AddTerm(G.RHS);
      }
      for (const auto &G : A->GuardedFits)
        Add(G.first);
      for (const auto &[At, Byte] : A->Bytes) {
        Add(At);
        AddTerm(Byte);
      }
      for (const auto &[Z, End] : A->CallZeros) {
        Add(Z.Origin);
        Add(Z.Result);
        AddTerm(End);
      }
      for (const SegmentFact &G : A->Segments)
        for (const Measured *M : {&G.Lo, &G.Hi, &G.Bound})
          AddTerm(M->Base);
    }
    while (!Work.empty()) {
      unsigned V = Work.pop_back_val();
      const Value *Known = nullptr;
      if (isName(V)) {
        if (auto It = NameValues.find(V); It != NameValues.end())
          Known = &It->second;
      } else if (V <= NumRegs) {
        Known = &Values[V - 1];
        if (Reads[V - 1])
          AddTerm(*Reads[V - 1]);
        if (Converted[V - 1])
          AddTerm(*Converted[V - 1]);
        if (Products[V - 1])
          AddTerm(Products[V - 1]->Factor);
        if (NumberedOf[V - 1])
          Add(*NumberedOf[V - 1]);
        if (Shifted[V - 1])
          Add(Shifted[V - 1]->Source);
      }
      if (Known) {
        if (const auto *P = std::get_if<PointerValue>(Known)) {
          AddBounds(*P);
        } else if (const auto *M = std::get_if<MaybeNull>(Known)) {
          AddBounds(M->Bounds);
          for (unsigned G : M->Guards)
            Add(G);
        }
      }
      if (auto It = AtLeast.find(V); It != AtLeast.end())
        for (unsigned N : It->second)
          Add(N);
      for (const State *A : Arms)
        if (auto It = A->Strides.find(V); It != A->Strides.end())
          Add(It->second.Base);
      if (auto It = NumberedOperands.find(V); It != NumberedOperands.end()) {
        AddTerm(It->second.X);
        Add(It->second.Y);
      }
      if (auto It = BalancedFrom.find(V); It != BalancedFrom.end())
        Add(It->second);
      if (auto It = NumberedOver.find(V); It != NumberedOver.end())
        for (unsigned N : It->second) {
          const Numbered &Of = NumberedOperands.find(N)->second;
          const auto *X = std::get_if<unsigned>(&Of.X);
          if ((!X || Of.Kind == Arith::Sub || Out.count(*X)) && Out.count(Of.Y))
            Add(N);
        }
    }
    return Out;
  }

  /// A name of a join, with what each arm holds for it, Shift further on.
  struct Phi {
    unsigned Name;
    llvm::SmallVector<Term, 4> Held;
    llvm::SmallVector<llvm::APInt, 4> Shift;
  };
  /// Adds to J the strides that every arm states; at a loop head also one that
  /// the arm Entry states, until the ways back were found from it once and lack
  /// it (what they state before that is from an older state), and one for
  /// each offset that every way back moves by a multiple of a constant and that
  /// every way in enters at a constant from one value: a guess that Edge
  /// proves. Whole says that no edge into B is left out.
  void keepStrides(State &J, unsigned B, llvm::ArrayRef<const State *> Arms,
                   llvm::ArrayRef<Phi> Measures,
                   llvm::function_ref<bool(unsigned)> Stays,
                   std::optional<unsigned> Entry, bool Whole) {
    auto States = [](const State &A, const auto &Of) {
      auto It = A.Strides.find(Of.first);
      return It != A.Strides.end() && It->second == Of.second;
    };
    for (const auto &Of : Arms[Entry.value_or(0)]->Strides) {
      if (!Stays(Of.first) || !Stays(Of.second.Base))
        continue;
      if (llvm::all_of(Arms, [&](const State *A) { return States(*A, Of); }))
        J.Strides.insert(Of);
      else if (Entry && !LostStrides[B].count(Of.first)) {
        if (In[B] && States(*In[B], Of))
          LostStrides[B].insert(Of.first);
        else
          J.Strides.insert(Of);
      }
    }
    if (!LoopHead[B] || !Whole)
      return;
    for (const Phi &P : Measures) {
      if (LostStrides[B].count(P.Name) ||
          MeasureKinds.lookup(P.Name) != Measure::Offset)
        continue;
      std::optional<Stride> Is;
      llvm::APInt K(ProofBits, 0);
      auto Share = [&](const llvm::APInt &D) {
        K = llvm::APIntOps::GreatestCommonDivisor(K, D.abs());
      };
      bool Moves = false;
      const bool Known =
          llvm::all_of(llvm::seq<unsigned>(0, Arms.size()), [&](unsigned I) {
            const Measured X{P.Held[I], P.Shift[I]};
            if (std::optional<llvm::APInt> D = distance(*Arms[I], X, P.Name)) {
              Share(*D);
              Moves = true;
              return true;
            }
            if (auto Last = StrideBase.find(P.Name);
                !Is && Last != StrideBase.end())
              if (std::optional<llvm::APInt> D =
                      distance(*Arms[I], X, Last->second)) {
                Is = Stride{Last->second, *D, K};
                return true;
              }
            if (!Is) {
              const Measured Root = rooted(*Arms[I], X.Base);
              const auto *V = std::get_if<unsigned>(&Root.Base);
              Is = Stride{V ? *V : Zero, X.Shift + Root.Shift, K};
              if (!V)
                Is->C += std::get<llvm::APInt>(Root.Base);
            }
            std::optional<llvm::APInt> D = distance(*Arms[I], X, Is->Base);
            if (D)
              Share(*D - Is->C);
            return D.has_value();
          });
      const std::optional<State> &Old = In[B];
      const auto Was = Old ? Old->Strides.find(P.Name) : J.Strides.end();
      const bool Had = Old && Was != Old->Strides.end();
      if (Had)
        Share(Was->second.K);
      if (Known && Moves && Is && K.ugt(1) && Stays(Is->Base)) {
        Is->C = pastMultiple(Is->C, K);
        Is->K = K;
        J.Strides.insert_or_assign(P.Name, *Is);
        StrideBase[P.Name] = Is->Base;
      } else if (Had) {
        LostStrides[B].insert(P.Name);
        StrideFailed = true;
      }
    }
  }
  /// Sums that a contract's condition says are at most 0.
  std::vector<Linear> Wanted;
  /// The facts that a join kept for Wanted.
  llvm::DenseSet<uint64_t> KeptWanted;
  /// A sum was added to Wanted that no join has tried.
  bool WantsMore = false;
  /// Adds K times V to L, with the conditions' sums and the shifts by a
  /// constant that V is made of taken apart; false where a product is too
  /// large.
  bool takeApart(unsigned V, const llvm::APInt &K, Linear &L) const {
    if (V == Zero)
      return true;
    if (!isName(V) && NumberedOf[V - 1] && mathematical(*NumberedOf[V - 1]))
      V = *NumberedOf[V - 1];
    if (const Numbered *Of = mathematical(V)) {
      const auto *X = std::get_if<unsigned>(&Of->X);
      if (Of->Kind == Arith::Mul)
        return !X && fitsFact(std::get<llvm::APInt>(Of->X)) && fitsFact(K) &&
               takeApart(Of->Y, K * std::get<llvm::APInt>(Of->X), L);
      if (!X)
        L.C += std::get<llvm::APInt>(Of->X) * K;
      else if (!takeApart(*X, K, L))
        return false;
      return takeApart(Of->Y, Of->Kind == Arith::Add ? K : -K, L);
    }
    Term T = through(Term(V));
    for (unsigned Left = 0; Left < MaxRestated; ++Left) {
      const auto *R = std::get_if<unsigned>(&T);
      if (!R || *R == Zero || isName(*R) || !Shifted[*R - 1])
        break;
      L.C += Shifted[*R - 1]->K * K;
      T = through(Term(Shifted[*R - 1]->Source));
    }
    L.add(T, K);
    return true;
  }
  /// Adds what Of says, over the values its terms are made of, to Wanted;
  /// whether that was new.
  bool want(const Linear &Of) {
    Linear L;
    L.C = Of.C;
    for (const auto &[V, K] : Of.T)
      if (!takeApart(V, K, L))
        return false;
    if (L.T.size() < 2 || Wanted.size() == MostWanted ||
        llvm::any_of(Wanted, [&](const Linear &Is) {
          return Is.C == L.C && Is.T == L.T;
        }))
      return false;
    Wanted.push_back(std::move(L));
    return true;
  }
  /// Adds what X K Y says to Wanted; whether that was new.
  bool want(Cmp K, const Term &X, const Term &Y) {
    const llvm::APInt One(ProofBits, 1);
    auto AtMost = [&](const Term &A, const Term &B, unsigned Less) {
      Linear L;
      L.C += Less;
      L.add(A, One);
      L.add(B, -One);
      return want(L);
    };
    switch (K) {
    case Cmp::Lt:
      return AtMost(X, Y, 1);
    case Cmp::Gt:
      return AtMost(Y, X, 1);
    case Cmp::Le:
      return AtMost(X, Y, 0);
    case Cmp::Ge:
      return AtMost(Y, X, 0);
    case Cmp::Eq: {
      const bool Most = AtMost(X, Y, 0);
      return AtMost(Y, X, 0) || Most;
    }
    case Cmp::Ne:
      return false;
    }
    llvm_unreachable("every comparison is handled");
  }
  /// The sum of L's terms with a positive coefficient (Sign 1) or a negative
  /// one (Sign -1), each times Sign.
  unsigned sideOf(const Linear &L, int Sign) {
    unsigned Sum = Zero;
    for (const auto &[V, K] : L.T) {
      if (K.isNegative() != (Sign < 0))
        continue;
      const llvm::APInt Times = K.abs();
      const unsigned Of =
          Times.isOne() ? V : numbered(Arith::Mul, Ctx.Int128Ty, Times, V);
      Sum =
          Sum == Zero ? Of : numbered(Arith::Add, Ctx.Int128Ty, Term(Sum), Of);
    }
    return Sum;
  }
  /// Adds to Joined each condition of Wanted over B's names that every arm
  /// proves. What an arm of a join other than a loop's lacks is wanted there.
  void keepWanted(unsigned B, Facts &Joined, llvm::ArrayRef<const State *> Arms,
                  llvm::ArrayRef<Phi> Phis,
                  llvm::function_ref<bool(unsigned)> Stays) {
    for (unsigned N = 0; N < Wanted.size(); ++N) {
      const Linear Is = Wanted[N];
      llvm::SmallVector<const Phi *, 4> As;
      for (const auto &VK : Is.T) {
        const auto *P = llvm::find_if(
            Phis, [&](const Phi &P) { return P.Name == VK.first; });
        As.push_back(P == Phis.end() ? nullptr : P);
      }
      if (llvm::none_of(As, [](const Phi *P) { return P; }) ||
          llvm::any_of(llvm::zip(As, Is.T), [&](const auto &Of) {
            return !std::get<0>(Of) && !Stays(std::get<1>(Of).first);
          }))
        continue;
      bool Holds = true;
      for (unsigned I = 0; I < Arms.size(); ++I) {
        Linear L;
        L.C = Is.C;
        for (const auto &[P, VK] : llvm::zip(As, Is.T)) {
          L.add(P ? P->Held[I] : Term(VK.first), VK.second);
          if (P)
            L.C += VK.second * P->Shift[I];
        }
        if (provesLinear(*Arms[I], L))
          continue;
        Holds = false;
        if (!LoopHead[B])
          WantsMore |= want(L);
      }
      if (!Holds)
        continue;
      const unsigned X = sideOf(Is, 1), Y = sideOf(Is, -1);
      KeptWanted.insert(factKey(X, Y));
      addBound(Joined, X, Y, -Is.C);
    }
  }
  /// Adds to Joined each condition with a sum that one arm of a join states
  /// and every other arm proves, in JoinSteps, of what it holds in place of the
  /// sum's values; Stays tells the values that every arm holds as they are. An
  /// arm's proofs share the forms of one search.
  void keepConditions(Facts &Joined, llvm::ArrayRef<const State *> Arms,
                      llvm::ArrayRef<Phi> Phis,
                      llvm::function_ref<bool(unsigned)> Stays) {
    using Names = llvm::SmallDenseMap<unsigned, const Phi *, 4>;
    struct Fact {
      unsigned From;
      uint64_t Key;
      FactBound D;
    };
    llvm::SmallVector<Fact, 4> Stated;
    for (unsigned I = 0; I < Arms.size(); ++I)
      for (const auto &[Key, D] : Arms[I]->Bounds)
        if (mathematical(factLeft(Key)) || mathematical(factRight(Key)))
          Stated.push_back({I, Key, D});
    if (Stated.empty())
      return;
    llvm::sort(Stated, [](const Fact &A, const Fact &B) {
      return std::tie(A.From, A.Key) < std::tie(B.From, B.Key);
    });
    const Number Most =
        number(llvm::APInt::getSignedMaxValue(128).sext(ProofBits));
    std::vector<LinearSearch> Searches(Arms.size());
    auto Proves = [&](unsigned I, const Linear &L) {
      if (!L.bounded())
        return false;
      LinearSearch &Search = Searches[I];
      Polynomial P;
      P.C = number(L.C);
      for (const auto &[V, K] : L.T)
        P.add(Monomial(V), number(K));
      if (closes(*Arms[I], P, Search))
        return true;
      for (unsigned Left = 1; Left <= JoinSteps && Search.Fuel; ++Left) {
        Search.Cut = false;
        if (searchLinear(*Arms[I], P, Left, Search))
          return true;
        if (!Search.Cut)
          return false;
      }
      return false;
    };
    for (const Fact &Is : Stated) {
      const unsigned From = Is.From;
      const uint64_t Key = Is.Key;
      const FactBound &D = Is.D;
      llvm::SmallVector<std::pair<unsigned, llvm::APInt>, 4> Values;
      std::function<bool(unsigned, const llvm::APInt &)> Read =
          [&](unsigned V, const llvm::APInt &K) {
            const Numbered *Of = mathematical(V);
            if (!Of) {
              if (V != Zero)
                Values.push_back({V, K});
              return Values.size() <= MostSaid;
            }
            const auto *X = std::get_if<unsigned>(&Of->X);
            if (Of->Kind == Arith::Mul)
              return !X && fitsFact(std::get<llvm::APInt>(Of->X)) &&
                     fitsFact(K) &&
                     Read(Of->Y, K * std::get<llvm::APInt>(Of->X));
            return X && Read(*X, K) &&
                   Read(Of->Y, Of->Kind == Arith::Add ? K : -K);
          };
      const llvm::APInt One(ProofBits, 1);
      if (!Read(factLeft(Key), One) || !Read(factRight(Key), -One))
        continue;
      llvm::SmallVector<Names, 4> Choices{Names()};
      for (const auto &Value : Values) {
        const unsigned V = Value.first;
        if (Choices.front().count(V))
          continue;
        llvm::SmallVector<Names, 4> More;
        auto Choose = [&](const Phi *As) {
          for (const Names &Of : Choices) {
            More.push_back(Of);
            More.back()[V] = As;
          }
        };
        if (Stays(V))
          Choose(nullptr);
        for (const Phi &P : Phis)
          if (P.Held[From] == Term(V) && P.Shift[From].isZero())
            Choose(&P);
        Choices = std::move(More);
        if (Choices.empty() || Choices.size() > MostNamings) {
          Choices.clear();
          break;
        }
      }
      for (const Names &Of : Choices) {
        std::function<unsigned(unsigned)> Named = [&](unsigned V) -> unsigned {
          if (const Numbered *Op = mathematical(V)) {
            const Numbered At = *Op;
            const auto *X = std::get_if<unsigned>(&At.X);
            const Term XT = X ? Term(Named(*X)) : At.X;
            return numbered(At.Kind, At.Type, XT, Named(At.Y));
          }
          const Phi *As = V == Zero ? nullptr : Of.lookup(V);
          return As ? As->Name : V;
        };
        const unsigned X = Named(factLeft(Key)), Y = Named(factRight(Key));
        if (std::optional<FactBound> Has = boundOf(Joined, X, Y);
            Has && Has->sle(D))
          continue;
        const bool Holds =
            llvm::all_of(llvm::seq<unsigned>(0, Arms.size()), [&](unsigned I) {
              if (I == From)
                return true;
              if (std::optional<FactBound> Has = boundOf(Arms[I]->Bounds, X, Y);
                  Has && Has->sle(D))
                return true;
              Linear L;
              L.C = -llvm::APInt(D);
              Number Size(0);
              for (const auto &[V, K] : Values) {
                const Phi *As = Of.lookup(V);
                const Term Held = As ? As->Held[I] : Term(V);
                if (As)
                  L.C += K * As->Shift[I];
                L.add(Held, K);
                const std::optional<Number> Is = sizeIn(*Arms[I], Held);
                if (!Is)
                  return false;
                Size += abs(number(K)) * *Is;
              }
              return Size <= Most && Proves(I, L);
            });
        if (Holds)
          Joined[factKey(X, Y)] = D;
      }
    }
  }

  /// Block B's state from its predecessors' edges: a cell whose arms hold the
  /// same operand keeps it; any other cell held on every arm holds B's name
  /// for it, which takes each arm's operand there. Facts on B's names from an
  /// earlier visit are dropped before the hull, unless the arm's cell still
  /// holds the name. The edges joined are those from the blocks in From.
  std::optional<State> join(unsigned B, llvm::ArrayRef<unsigned> From) {
    llvm::SmallVector<const State *, 4> Arms;
    std::optional<unsigned> Entry;
    for (unsigned P : From)
      if (auto It = Out.find({P, B}); It != Out.end() && It->second) {
        if (LoopHead[B] && Visited[P] < Visited[B])
          Entry = Arms.size();
        Arms.push_back(&*It->second);
      }
    if (Arms.empty())
      return std::nullopt;
    if (Arms.size() == 1 && !HasNames[B])
      return *Arms[0];
    llvm::DenseSet<unsigned> Read = readable(B, Arms);
    auto IsRead = [&](unsigned V) { return V == Zero || Read.count(V); };
    State J;
    J.Computed = Arms[0]->Computed;
    for (const State *A : Arms)
      J.Computed &= A->Computed;
    llvm::SmallVector<Phi, 8> Phis, Measures;
    const llvm::APInt NoShift(ProofBits, 0);
    llvm::SmallDenseSet<unsigned, 8> IntegerNames, UnusedNames;
    auto Join = [&](const Place &C, llvm::SmallVector<Term, 4> Held) {
      if (llvm::all_equal(Held) && !isNameOf(B, Held.front())) {
        J.Cells[C] = Held.front();
        return;
      }
      unsigned N = nameFor(B, C);
      J.Cells[C] = N;
      llvm::SmallVector<std::pair<const State *, Term>, 4> Held2;
      for (unsigned I = 0; I < Arms.size(); ++I)
        Held2.push_back({Arms[I], Held[I]});
      const Type *Ty = typeAt(C);
      setNameValue(N, nameHull(N, unitOf(Ty), Held2));
      if (!Ty || Ty->isIntegerType())
        IntegerNames.insert(N);
      if (const auto *At = std::get_if<Cell>(&C);
          At && !SlotsUsed.test(At->Slot))
        UnusedNames.insert(N);
      if (Ty && Ty->isPointerType()) {
        llvm::SmallVector<Phi, 2> Of;
        for (unsigned I = 0; I < Arms.size(); ++I)
          for (const auto &Pair : measuresOf(*Arms[I], N, Held[I])) {
            const unsigned Name = Pair.first;
            const Measured &Is = Pair.second;
            Phi *At =
                llvm::find_if(Of, [&](const Phi &P) { return P.Name == Name; });
            if (At == Of.end()) {
              Of.push_back({Name, {}, {}});
              At = &Of.back();
            }
            At->Held.push_back(Is.Base);
            At->Shift.push_back(Is.Shift);
          }
        for (Phi &P : Of)
          if (P.Held.size() == Arms.size())
            Measures.push_back(std::move(P));
      }
      Phis.push_back({N, std::move(Held), {Arms.size(), NoShift}});
    };
    for (const auto &[C, First] : Arms[0]->Cells) {
      if (!isLive(B, C))
        continue;
      llvm::SmallVector<Term, 4> Held;
      for (const State *A : Arms) {
        auto It = A->Cells.find(C);
        if (It == A->Cells.end())
          break;
        Held.push_back(It->second);
      }
      if (Held.size() != Arms.size())
        continue;
      if (std::optional<unsigned> Base = baseOf(C);
          Base && boundToNameOf(B, *Base))
        continue;
      Join(C, std::move(Held));
    }
    for (unsigned K = 0, E = Phis.size(); K < E; ++K) {
      const unsigned N = Phis[K].Name;
      const llvm::SmallVector<Term, 4> At = Phis[K].Held;
      const auto *Of = std::get_if<unsigned>(&At.front());
      if (!Of)
        continue;
      for (auto It = Arms[0]->Cells.lower_bound(fieldsOf(*Of));
           It != Arms[0]->Cells.end(); ++It) {
        const auto *Through = std::get_if<FieldPlace>(&It->first);
        if (!Through || Through->Base != *Of)
          break;
        FieldPlace C = *Through;
        llvm::SmallVector<Term, 4> Held;
        for (unsigned I = 0; I < Arms.size(); ++I) {
          const auto *Base = std::get_if<unsigned>(&At[I]);
          if (!Base)
            break;
          C.Base = *Base;
          auto Found = Arms[I]->Cells.find(C);
          if (Found == Arms[I]->Cells.end())
            break;
          Held.push_back(Found->second);
        }
        C.Base = N;
        if (Held.size() == Arms.size())
          Join(C, std::move(Held));
      }
    }
    for (const Phi &P :
         LoopHead[B] ? llvm::ArrayRef<Phi>(Phis) : llvm::ArrayRef<Phi>())
      for (const Term &Held : P.Held)
        if (const auto *V = std::get_if<unsigned>(&Held);
            V && *V != P.Name && ComparedNames.count(*V) &&
            Renamed.insert(factKey(P.Name, *V)).second)
          renameThresholds(*V, P.Name);
    llvm::SmallDenseSet<unsigned, 2> Ends;
    for (const auto &[P, E] : J.Cells)
      if (const auto *V = std::get_if<unsigned>(&E);
          V && std::holds_alternative<ZeroPlace>(P))
        Ends.insert(*V);
    llvm::SmallDenseSet<unsigned, 4> MeasureNames;
    llvm::SmallSetVector<uint64_t, 8> Paired;
    for (const Phi &P : Measures) {
      MeasureNames.insert(P.Name);
      for (unsigned N : IntegerNames) {
        Paired.insert(factKey(P.Name, N));
        Paired.insert(factKey(N, P.Name));
      }
    }
    llvm::SmallVector<Phi, 4> Sums;
    llvm::SmallDenseSet<uint64_t, 8> Below;
    llvm::SmallDenseSet<unsigned, 8> Tried;
    auto Carry = [&](const Numbered &Of, const Phi *X, const Phi *Y) {
      Term XT = X ? Term(X->Name) : Of.X;
      unsigned YV = Y ? Y->Name : Of.Y;
      if (std::holds_alternative<unsigned>(XT) == (Of.Kind == Arith::Mul))
        return;
      unsigned T = numbered(Of.Kind, Of.Type, XT, YV);
      if (!Tried.insert(T).second)
        return;
      Phi Sum{T, {}, {}};
      for (unsigned I = 0; I < Arms.size(); ++I) {
        std::optional<Measured> Is = carried(
            *Arms[I], Of.Kind, Of.Type,
            X ? Measured{X->Held[I], X->Shift[I]} : Measured{XT, NoShift},
            Y ? Measured{Y->Held[I], Y->Shift[I]}
              : Measured{Term(YV), NoShift});
        if (!Is)
          return;
        Sum.Held.push_back(Is->Base);
        Sum.Shift.push_back(Is->Shift);
      }
      Sums.push_back(std::move(Sum));
      if (Of.Kind == Arith::Add)
        for (unsigned V : {std::get<unsigned>(XT), YV})
          if (Below.insert(factKey(V, T)).second) {
            addThreshold(factKey(V, T), NoShift);
            Paired.insert(factKey(V, T));
          }
    };
    for (unsigned I = 0; I < Arms.size(); ++I)
      for (const Phi &P : Phis) {
        const auto *V = std::get_if<unsigned>(&P.Held[I]);
        if (!V || !IntegerNames.count(P.Name))
          continue;
        llvm::SmallVector<std::pair<unsigned, unsigned>, 4> Terms;
        auto AddTerms = [&](unsigned W) {
          if (auto Over = NumberedOver.find(W); Over != NumberedOver.end())
            for (unsigned N : Over->second)
              Terms.push_back({N, W});
        };
        AddTerms(*V);
        if (auto As = ConversionsOf.find(*V); As != ConversionsOf.end())
          for (unsigned W : As->second)
            if (equal(*Arms[I], *V, W))
              AddTerms(W);
        for (auto [N, W] : Terms) {
          const Numbered Of = NumberedOperands.find(N)->second;
          if (Of.X == Term(Of.Y))
            continue;
          if (Of.Kind == Arith::Mul) {
            Carry(Of, nullptr, &P);
            continue;
          }
          const bool Left = Of.X == Term(W);
          const Term Other = Left ? Term(Of.Y) : Of.X;
          auto With = [&](const Phi *Q) {
            Left ? Carry(Of, &P, Q) : Carry(Of, Q, &P);
          };
          if (const auto *O = std::get_if<unsigned>(&Other);
              O && *O != Zero && IsRead(*O) && !boundToNameOf(B, *O))
            With(nullptr);
          for (const Phi &Q : Phis)
            if (IntegerNames.count(Q.Name) && Q.Held[I] == Other)
              With(&Q);
          for (const Phi &Q : Measures)
            if (Q.Held[I] == Other && Q.Shift[I].isZero())
              With(&Q);
        }
      }
    for (const Phi &P : Phis) {
      auto Held = NameValues.find(P.Name);
      const auto *Named = Held == NameValues.end()
                              ? nullptr
                              : std::get_if<PointerValue>(&Held->second);
      if (!Named || Named->OffsetTerms.empty())
        continue;
      const ScaledTerm &Offset = Named->OffsetTerms.front();
      auto End = Named->Origin && Offset.K == 1
                     ? J.Cells.find(zeroPlace(*Named->Origin))
                     : J.Cells.end();
      if (End != J.Cells.end()) {
        const auto *E = std::get_if<unsigned>(&End->second);
        const uint64_t K = factKey(std::get<unsigned>(Offset.T), E ? *E : Zero);
        const llvm::APInt Before(ProofBits, -1, /*isSigned=*/true);
        addThreshold(K,
                     E ? Before : std::get<llvm::APInt>(End->second) + Before);
        if (E && Below.insert(K).second)
          Paired.insert(K);
      }
      if (Named->Origin && CarriedSizes.contains(*Named->Origin))
        addThreshold(
            factKey(std::get<unsigned>(Offset.T), Zero),
            llvm::APInt(ProofBits, SafeCLargestObjectBytes).sdiv(Offset.K));
      std::optional<Measured> Size =
          measured(*Arms[0], *Named, Measure::Size, Offset.K);
      if (!Size)
        continue;
      const unsigned O = std::get<unsigned>(Offset.T);
      const auto *Of = std::get_if<unsigned>(&Size->Base);
      const uint64_t K = factKey(O, Of ? *Of : Zero);
      const llvm::APInt Limit =
          Of ? Size->Shift : std::get<llvm::APInt>(Size->Base);
      addThreshold(K, Limit);
      if (Named->Origin && CarriedSizes.contains(*Named->Origin)) {
        const llvm::APInt Past(ProofBits, IndexablePastBytes);
        addThreshold(K, Limit + Past.sdiv(Offset.K));
      }
      if (Of && Below.insert(K).second)
        Paired.insert(K);
    }
    auto Only = [&](const Phi &P, unsigned I) -> std::optional<llvm::APInt> {
      const Interval Is = ends(*Arms[I], P.Held[I]);
      if (!Is.Lo || !Is.Hi || *Is.Lo != *Is.Hi)
        return std::nullopt;
      return *Is.Lo + P.Shift[I];
    };
    auto StepOf = [&](const Phi &P, unsigned I) -> std::optional<llvm::APInt> {
      if (std::holds_alternative<unsigned>(P.Held[I]))
        for (const auto &[V, By] : steps(*Arms[I], {P.Held[I], P.Shift[I]}))
          if (V == P.Name && !By.isZero())
            return By;
      return std::nullopt;
    };
    auto MoveOf = [&](const Phi &P, unsigned I) -> std::optional<llvm::APInt> {
      if (std::optional<llvm::APInt> By = StepOf(P, I))
        return By;
      if (!Entry || I == *Entry)
        return std::nullopt;
      const std::optional<llvm::APInt> Was = Only(P, *Entry), Is = Only(P, I);
      if (!Was || !Is || *Was == *Is)
        return std::nullopt;
      return *Is - *Was;
    };
    struct Guess {
      unsigned X, Y;
      llvm::APInt By;
    };
    llvm::SmallVector<Guess, 2> Guesses;
    auto Scale = [&](const Phi &Counter,
                     const llvm::APInt &K) -> std::optional<Phi> {
      if (K.isOne())
        return Counter;
      const QualType Ty = Ctx.getPointerDiffType();
      Phi Scaled{numbered(Arith::Mul, Ty, K, Counter.Name), {}, {}};
      for (unsigned I = 0; I < Arms.size(); ++I) {
        std::optional<Measured> Is =
            carried(*Arms[I], Arith::Mul, Ty, {K, NoShift},
                    {Counter.Held[I], Counter.Shift[I]});
        if (!Is)
          return std::nullopt;
        Scaled.Held.push_back(Is->Base);
        Scaled.Shift.push_back(Is->Shift);
      }
      if (Tried.insert(Scaled.Name).second)
        Sums.push_back(Scaled);
      return Scaled;
    };
    auto Lost = [&](unsigned X, unsigned Y) {
      return Guessed[B].contains(factKey(X, Y)) && In[B] &&
             (!boundOf(In[B]->Bounds, X, Y) || !boundOf(In[B]->Bounds, Y, X));
    };
    auto GuessKept = [&](const Phi &P, const Phi &Counter, unsigned T,
                         const std::optional<llvm::APInt> &Ahead) {
      auto Found =
          llvm::find_if(Sums, [&](const Phi &Is) { return Is.Name == T; });
      if (Found == Sums.end())
        return;
      const Phi &Sum = *Found;
      std::optional<Measured> Start;
      for (unsigned I = 0; I < Arms.size(); ++I) {
        if (Sum.Held[I] == Term(T))
          continue;
        if (Start &&
            (Start->Base != Sum.Held[I] || Start->Shift != Sum.Shift[I]))
          return;
        Start = Measured{Sum.Held[I], Sum.Shift[I]};
      }
      if (!Start)
        return;
      const auto *Of = std::get_if<unsigned>(&Start->Base);
      const unsigned W = Of ? *Of : Zero;
      if (Lost(T, W)) {
        Unrelated[B].insert(factKey(P.Name, Counter.Name));
        if (Found == std::prev(Sums.end()))
          Sums.pop_back();
        return;
      }
      if (!llvm::is_contained(Balanced[P.Name], T))
        Balanced[P.Name].push_back(T);
      const llvm::APInt By =
          Of ? Start->Shift : std::get<llvm::APInt>(Start->Base) + Start->Shift;
      if (!fitsFact(By))
        return;
      if (NumberedOperands.count(W)) {
        StartsFrom[B].insert(W);
        BalancedFrom[T] = W;
      }
      addThreshold(factKey(T, W), By);
      addThreshold(factKey(W, T), -By);
      if (Ahead)
        addThreshold(factKey(P.Name, T), *Ahead);
      if (Of && IsRead(W))
        for (uint64_t Key : {factKey(T, W), factKey(W, T)})
          Paired.insert(Key);
      if (Guessed[B].insert(factKey(T, W)).second) {
        Guesses.push_back({T, W, By});
        Guesses.push_back({W, T, -By});
        if (Ahead)
          Guesses.push_back({P.Name, T, *Ahead});
      }
    };
    auto Balance = [&](const Phi &P, const Phi &Counter, const llvm::APInt &K,
                       const llvm::APInt &Fall, Arith Kind) {
      const QualType Ty = Ctx.getPointerDiffType();
      if (!K.isOne())
        for (unsigned I = 0; I < Arms.size(); ++I)
          if (!MoveOf(Counter, I) &&
              std::holds_alternative<unsigned>(Counter.Held[I]))
            numbered(Arith::Mul, Ty, K,
                     steps(*Arms[I], {Counter.Held[I], Counter.Shift[I]})
                         .back()
                         .first);
      const std::optional<Phi> Scaled = Scale(Counter, K);
      if (!Scaled)
        return;
      for (unsigned I = 0; I < Arms.size(); ++I)
        if (!MoveOf(Counter, I))
          if (const auto *X = std::get_if<unsigned>(&P.Held[I]),
              *Y = std::get_if<unsigned>(&Scaled->Held[I]);
              X && Y)
            numbered(Kind, Ty, Term(*X), *Y);
      const unsigned T = numbered(Kind, Ty, Term(P.Name), Scaled->Name);
      Carry(NumberedOperands.find(T)->second, &P, &*Scaled);
      GuessKept(P, Counter, T,
                Kind == Arith::Add ? std::optional(K * Fall) : std::nullopt);
    };
    auto Relate = [&](const Phi &P, const Phi &Counter, bool Falls) {
      if (Unrelated[B].count(factKey(P.Name, Counter.Name)))
        return false;
      std::optional<llvm::APInt> K, Step, From;
      unsigned Entries = 0;
      for (unsigned I = 0; I < Arms.size(); ++I) {
        const std::optional<llvm::APInt> By = Falls ? MoveOf(P, I)
                                                    : StepOf(P, I),
                                         One = Falls ? MoveOf(Counter, I)
                                                     : StepOf(Counter, I);
        if (!By || !One) {
          ++Entries;
          continue;
        }
        if (!By->srem(*One).isZero() || (K && *K != By->sdiv(*One)))
          return false;
        K = By->sdiv(*One);
        if (!Step || Step->abs().slt(One->abs()))
          Step = One;
      }
      if (!K || K->isZero())
        return false;
      if (K->isNegative() != Falls)
        return false;
      if (Falls) {
        if (IntegerNames.count(P.Name))
          return false;
        Balance(P, Counter, -*K, Step->abs(), Arith::Add);
        return true;
      }
      for (unsigned I = 0; I < Arms.size(); ++I) {
        if (StepOf(P, I) && StepOf(Counter, I))
          continue;
        const auto *X = std::get_if<llvm::APInt>(&P.Held[I]),
                   *Y = std::get_if<llvm::APInt>(&Counter.Held[I]);
        if (!X || !Y) {
          if (!ComparedNames.count(Counter.Name) || Entries != 1)
            return false;
          Balance(P, Counter, *K, Step->abs(), Arith::Sub);
          return true;
        }
        const llvm::APInt Is = *X + P.Shift[I] - *K * (*Y + Counter.Shift[I]);
        if (From && *From != Is)
          return false;
        From = Is;
      }
      if (!From || !fitsFact(*From))
        return false;
      const std::optional<Phi> Is = Scale(Counter, *K);
      if (!Is)
        return false;
      const Phi &Scaled = *Is;
      if (Lost(P.Name, Scaled.Name)) {
        Unrelated[B].insert(factKey(P.Name, Counter.Name));
        return false;
      }
      for (uint64_t Key :
           {factKey(P.Name, Scaled.Name), factKey(Scaled.Name, P.Name)}) {
        addThreshold(Key, NoShift);
        Below.insert(Key);
        Paired.insert(Key);
      }
      if (Guessed[B].insert(factKey(P.Name, Scaled.Name)).second) {
        Guesses.push_back({P.Name, Scaled.Name, *From});
        Guesses.push_back({Scaled.Name, P.Name, -*From});
      }
      return true;
    };
    llvm::SmallVector<std::pair<llvm::APInt, const Phi *>, 4> Counters;
    for (const Phi &Counter : Phis)
      if (IntegerNames.count(Counter.Name))
        for (unsigned I = 0; I < Arms.size(); ++I)
          if (const std::optional<llvm::APInt> By = MoveOf(Counter, I)) {
            Counters.push_back({By->abs(), &Counter});
            break;
          }
    auto Sorted = [&](bool Largest) {
      auto By = Counters;
      llvm::stable_sort(By, [&](const auto &X, const auto &Y) {
        const bool XCompared = ComparedNames.count(X.second->Name),
                   YCompared = ComparedNames.count(Y.second->Name);
        if (XCompared != YCompared)
          return XCompared;
        return Largest ? X.first.ugt(Y.first) : X.first.ult(Y.first);
      });
      return By;
    };
    const auto Smallest = Sorted(false), Largest = Sorted(true);
    for (const auto *Of : {&Measures, &Phis})
      for (const Phi &P : *Of)
        if (Of == &Measures || IntegerNames.count(P.Name))
          for (bool Falls : {false, true}) {
            const Phi *Found = nullptr;
            for (const auto *Order : {&Smallest, &Largest})
              for (const auto &[By, Counter] : *Order)
                if (Counter != Found && P.Name != Counter->Name &&
                    Relate(P, *Counter, Falls)) {
                  Found = Counter;
                  break;
                }
          }
    auto RelateVariable = [&](const Phi &P, const Phi &Counter) {
      if (Unrelated[B].count(factKey(P.Name, Counter.Name)) ||
          !ComparedNames.count(Counter.Name))
        return false;
      std::optional<unsigned> By;
      for (unsigned I = 0; I < Arms.size(); ++I) {
        if (I == *Entry)
          continue;
        const std::optional<unsigned> Is =
            stepOf(*Arms[I], {P.Held[I], P.Shift[I]}, P.Name, Arith::Add);
        const std::optional<llvm::APInt> One = StepOf(Counter, I);
        if (!Is || !One || !One->isOne() || (By && *By != *Is) ||
            !IsRead(*Is) || boundToNameOf(B, *Is))
          return false;
        By = Is;
      }
      const std::optional<llvm::APInt> From = Only(Counter, *Entry);
      if (!By || !From || !From->isZero())
        return false;
      const QualType Ty = Ctx.getPointerDiffType();
      const unsigned T =
          numbered(Arith::Sub, Ty, Term(P.Name),
                   numbered(Arith::Mul, Ty, Term(*By), Counter.Name));
      if (!Tried.insert(T).second)
        return false;
      Phi Sum{T, {}, {}};
      for (unsigned I = 0; I < Arms.size(); ++I) {
        Sum.Held.push_back(I == *Entry ? P.Held[I] : Term(T));
        Sum.Shift.push_back(I == *Entry ? P.Shift[I] : NoShift);
      }
      Sums.push_back(std::move(Sum));
      GuessKept(P, Counter, T, std::nullopt);
      if (!Unrelated[B].count(factKey(P.Name, Counter.Name)))
        VariableSteps[B].insert(T);
      return true;
    };
    std::optional<State> AtEntry;
    auto BoundSum = [&](const Phi &P, const Phi &Rest, unsigned T,
                        const Measured &Start) {
      const auto *Of = std::get_if<unsigned>(&Start.Base);
      if (!Of || !Start.Shift.isZero() || !NumberedOperands.count(*Of))
        return;
      const State &St = *Arms[*Entry];
      llvm::SmallSetVector<unsigned, 4> Ends;
      auto Add = [&](const Term &End) {
        if (const auto *E = std::get_if<unsigned>(&End);
            E && *E != Zero && IsRead(*E) && !boundToNameOf(B, *E) && *E != *Of)
          Ends.insert(*E);
      };
      for (const auto &[At, Name] : J.Cells)
        if (isNameOf(B, Name))
          if (auto Held = NameValues.find(std::get<unsigned>(Name));
              Held != NameValues.end())
            if (const auto *Is = std::get_if<PointerValue>(&Held->second);
                Is && Is->SizeTerm &&
                llvm::any_of(Is->OffsetTerms, [&](const ScaledTerm &Offset) {
                  return Offset.T == Term(P.Name);
                }))
              Add(Is->SizeTerm->T);
      for (const Term &Held : {P.Held[*Entry], Rest.Held[*Entry]})
        if (const auto *V = std::get_if<unsigned>(&Held))
          for (const auto &[Key, C] : St.Bounds)
            if (factLeft(Key) == *V && C.sle(FactBound()))
              Add(Term(factRight(Key)));
      for (unsigned End : Ends) {
        if (!provesAtMost(St, Term(*Of), Term(End), NoShift))
          continue;
        if (!AtEntry)
          AtEntry = St;
        le(*AtEntry, Term(*Of), Term(End), NoShift);
        addThreshold(factKey(T, End), NoShift);
        if (Guessed[B].insert(factKey(T, End)).second)
          Guesses.push_back({T, End, NoShift});
      }
    };
    auto RelateOpposite = [&](const Phi &P, const Phi &Rest) {
      if (Unrelated[B].count(factKey(P.Name, Rest.Name)))
        return false;
      for (unsigned I = 0; I < Arms.size(); ++I) {
        if (I == *Entry)
          continue;
        const std::optional<unsigned> By =
            stepOf(*Arms[I], {P.Held[I], P.Shift[I]}, P.Name, Arith::Add);
        if (!By || By != stepOf(*Arms[I], {Rest.Held[I], Rest.Shift[I]},
                                Rest.Name, Arith::Sub))
          return false;
      }
      const QualType Ty = Ctx.getPointerDiffType();
      if (const auto *X = std::get_if<unsigned>(&P.Held[*Entry]),
          *Y = std::get_if<unsigned>(&Rest.Held[*Entry]);
          X && Y)
        numbered(Arith::Add, Ty, Term(*X), *Y);
      const std::optional<Measured> Start = carried(
          *Arms[*Entry], Arith::Add, Ty, {P.Held[*Entry], P.Shift[*Entry]},
          {Rest.Held[*Entry], Rest.Shift[*Entry]});
      const unsigned T = numbered(Arith::Add, Ty, Term(P.Name), Rest.Name);
      if (!Start)
        return false;
      if (llvm::none_of(Sums, [&](const Phi &Is) { return Is.Name == T; })) {
        Phi Sum{T, {}, {}};
        for (unsigned I = 0; I < Arms.size(); ++I) {
          Sum.Held.push_back(I == *Entry ? Start->Base : Term(T));
          Sum.Shift.push_back(I == *Entry ? Start->Shift : NoShift);
        }
        Sums.push_back(std::move(Sum));
      }
      GuessKept(P, Rest, T, NoShift);
      BoundSum(P, Rest, T, *Start);
      return true;
    };
    if (Entry && Arms.size() > 1)
      for (const auto *Of : {&Measures, &Phis})
        for (const Phi &P : *Of)
          if (Of == &Measures ||
              (IntegerNames.count(P.Name) && !UnusedNames.count(P.Name))) {
            for (const auto &[By, Counter] : Smallest)
              if (P.Name != Counter->Name && RelateVariable(P, *Counter))
                break;
            for (const Phi &Rest : Phis)
              if (P.Name != Rest.Name && IntegerNames.count(Rest.Name) &&
                  RelateOpposite(P, Rest))
                break;
          }
    if (AtEntry)
      Arms[*Entry] = &*AtEntry;
    for (const auto &[Y, X] : Subtracted) {
      auto AtY = J.Cells.find(Y), AtX = J.Cells.find(X);
      if (AtY == J.Cells.end() || AtX == J.Cells.end())
        continue;
      const auto *YV = std::get_if<unsigned>(&AtY->second);
      const auto *XV = std::get_if<unsigned>(&AtX->second);
      if (!YV || !XV || *YV == *XV ||
          (!isNameOf(B, AtY->second) && !isNameOf(B, AtX->second)))
        continue;
      if (Below.insert(factKey(*YV, *XV)).second) {
        addThreshold(factKey(*YV, *XV), NoShift);
        Paired.insert(factKey(*YV, *XV));
      }
    }
    for (const Phi &P : Phis) {
      if (!IntegerNames.count(P.Name))
        continue;
      for (unsigned I = 0; I < Arms.size(); ++I) {
        const auto *K = std::get_if<llvm::APInt>(&P.Held[I]);
        if (!K) {
          const unsigned V = std::get<unsigned>(P.Held[I]);
          for (const auto &[Key, C] : Arms[I]->Bounds) {
            const unsigned N = factRight(Key);
            if (factLeft(Key) != V || !C.sle(FactBound()) || N == Zero ||
                !IsRead(N) || boundToNameOf(B, N))
              continue;
            Below.insert(factKey(P.Name, N));
            Paired.insert(factKey(P.Name, N));
            if (boundOf(Arms[I]->Bounds, N, V) == FactBound()) {
              Below.insert(factKey(N, P.Name));
              Paired.insert(factKey(N, P.Name));
            }
          }
          const Interval Is = ends(*Arms[I], P.Held[I]);
          for (unsigned E : Ends)
            if (Is.Hi && boundOf(Arms[I]->Bounds, Zero, E) &&
                !boundToNameOf(B, E))
              Paired.insert(factKey(P.Name, E));
          continue;
        }
        if (K->isZero() || !fitsFact(*K))
          continue;
        const FactBound Is(*K), Negated(-*K);
        for (const auto &[Key, C] : Arms[I]->Bounds) {
          const unsigned X = factLeft(Key), Y = factRight(Key);
          if (X == Zero && C.sle(Negated) && IsRead(Y) &&
              !boundToNameOf(B, Y) &&
              (C == Negated || NumberedOperands.count(Y) || Ends.count(Y)))
            Paired.insert(factKey(P.Name, Y));
          else if (Y == Zero && C == Is && IsRead(X) && !boundToNameOf(B, X))
            Paired.insert(factKey(X, P.Name));
        }
      }
    }
    struct Reach {
      unsigned Sum;
      const Phi *From;
      unsigned By;
    };
    llvm::SmallVector<Reach, 2> Reaches;
    llvm::SmallDenseSet<unsigned, 8> Kept;
    for (const auto &[C, Held] : J.Cells)
      if (const auto *V = std::get_if<unsigned>(&Held); V && !isNameOf(B, Held))
        Kept.insert(*V);
    for (const Phi &P : Measures)
      for (unsigned I = 0; I < Arms.size(); ++I)
        for (const auto &[Key, C] : Arms[I]->Bounds) {
          const unsigned By = factLeft(Key), D = factRight(Key);
          if (D == Zero || !Kept.count(By) || !isPastEnd(P.Held[I], D))
            continue;
          const unsigned T =
              numbered(Arith::Add, Ctx.getPointerDiffType(), Term(P.Name), By);
          if (Tried.insert(T).second)
            Reaches.push_back({T, &P, By});
        }
    for (const Phi &P : Sums)
      IntegerNames.insert(P.Name);
    IntegerNames.insert(MeasureNames.begin(), MeasureNames.end());
    llvm::SmallVector<Phi, 8> Joined = Phis;
    llvm::append_range(Joined, Measures);
    llvm::append_range(Joined, Sums);
    llvm::DenseMap<unsigned, bool> Staying;
    auto Stays = [&](unsigned V) {
      auto [It, New] = Staying.try_emplace(V);
      if (New)
        It->second = IsRead(V) && !boundToNameOf(B, V);
      return It->second;
    };
    auto HullOf = [&](llvm::ArrayRef<std::pair<unsigned, const State *>>
                          Which) {
      llvm::SmallVector<Facts, 4> PerArm;
      llvm::SmallVector<unsigned, 4> ArmOf;
      llvm::SmallVector<llvm::SmallDenseSet<unsigned, 4>, 4> Pinned;
      for (const auto &Pair : Which) {
        const unsigned I = Pair.first;
        const State &A = *Pair.second;
        Facts R;
        for (const auto &[K, C] : A.Bounds)
          if (Stays(factLeft(K)) && Stays(factRight(K)))
            R[K] = C;
        auto Put = [&](unsigned X, unsigned Y, const llvm::APInt &C) {
          if (X == Y || !fitsFact(C))
            return;
          const FactBound By(C);
          auto [It, New] = R.try_emplace(factKey(X, Y), By);
          if (!New && By.slt(It->second))
            It->second = By;
        };
        auto Targets = [&](unsigned W) {
          llvm::SmallVector<std::pair<unsigned, llvm::APInt>, 2> T;
          if (!IsRead(W))
            return T;
          if (Stays(W))
            T.push_back({W, NoShift});
          for (const Phi &P : Joined)
            if (const auto *V = std::get_if<unsigned>(&P.Held[I]); V && *V == W)
              T.push_back({P.Name, P.Shift[I]});
          return T;
        };
        for (const Phi &Joint : Joined) {
          const unsigned N = Joint.Name;
          const llvm::APInt &By = Joint.Shift[I];
          if (const auto *K = std::get_if<llvm::APInt>(&Joint.Held[I])) {
            if (fitsFact(*K)) {
              Put(N, Zero, *K);
              Put(Zero, N, -*K);
            }
            continue;
          }
          unsigned V = std::get<unsigned>(Joint.Held[I]);
          if (std::optional<llvm::APInt> H = hi(A, V); H && fitsFact(*H + By))
            Put(N, Zero, *H + By);
          if (std::optional<llvm::APInt> L = lo(A, V); L && fitsFact(*L + By))
            Put(Zero, N, -(*L + By));
          for (const auto &[M, Of] : Targets(V)) {
            Put(N, M, By - Of);
            Put(M, N, Of - By);
          }
          auto Minuend = [&](unsigned D, const llvm::APInt &C) {
            auto Op = NumberedOperands.find(D);
            if (Op == NumberedOperands.end() || Op->second.Kind != Arith::Sub)
              return;
            const auto *X = std::get_if<unsigned>(&Op->second.X);
            std::optional<llvm::APInt> Least = lo(A, Op->second.Y);
            LinearSearch Search;
            if (!X || !Least || !exact(A, Op->second, 0, Search))
              return;
            const llvm::APInt Of = C + By - *Least;
            for (const auto &[M, Shift] : Targets(*X))
              Put(N, M, Of - Shift);
            for (const auto &[K, More] : A.Bounds)
              if (factLeft(K) == *X && factRight(K) != Zero)
                for (const auto &[M, Shift] : Targets(factRight(K)))
                  Put(N, M, Of + More - Shift);
          };
          Minuend(V, NoShift);
          for (const auto &[K, C] : A.Bounds) {
            if (factLeft(K) == V)
              Minuend(factRight(K), C);
            if (factLeft(K) == V && factRight(K) != Zero)
              for (const auto &[M, Of] : Targets(factRight(K)))
                Put(N, M, C + By - Of);
            if (factRight(K) == V && factLeft(K) != Zero)
              for (const auto &[M, Of] : Targets(factLeft(K)))
                Put(M, N, C + Of - By);
          }
        }
        for (const Reach &To : Reaches) {
          std::optional<llvm::APInt> Least = lo(A, To.By);
          const Term &From = To.From->Held[I];
          const llvm::APInt &Shift = To.From->Shift[I];
          if (!Least || Least->isNegative())
            continue;
          for (const auto &[Key, C] : A.Bounds) {
            if (factLeft(Key) != To.By)
              continue;
            const unsigned D = factRight(Key);
            if (const auto *K = std::get_if<llvm::APInt>(&From)) {
              for (const auto &[M, By] : Targets(D))
                Put(To.Sum, M, C + Shift + *K - By);
              continue;
            }
            if (!isPastEnd(From, D))
              continue;
            const Numbered &Op = NumberedOperands.find(D)->second;
            LinearSearch Search;
            if (!exact(A, Op, 0, Search))
              continue;
            const unsigned X = std::get<unsigned>(Op.X);
            for (const auto &[M, By] : Targets(X))
              Put(To.Sum, M, C + Shift - By);
            for (const auto &[K, More] : A.Bounds)
              if (factLeft(K) == X && factRight(K) != Zero)
                for (const auto &[M, By] : Targets(factRight(K)))
                  Put(To.Sum, M, C + Shift + More - By);
          }
        }
        llvm::SmallDenseSet<unsigned, 4> &Fixed = Pinned.emplace_back();
        for (const auto &[K, C] : A.Bounds) {
          const unsigned W = factLeft(K);
          if (factRight(K) != Zero || !Stays(W) ||
              (!isName(W) && !std::holds_alternative<Interval>(Values[W - 1])))
            continue;
          if (std::optional<llvm::APInt> Least = lo(A, W);
              Least && *Least == llvm::APInt(C)) {
            Put(Zero, W, -*Least);
            Fixed.insert(W);
          }
        }
        PerArm.push_back(std::move(R));
        ArmOf.push_back(I);
      }
      if (PerArm.empty())
        return std::optional<Facts>();
      auto ConstantIn = [&](unsigned W, unsigned A) {
        if (Pinned[A].count(W))
          return true;
        if (!IntegerNames.count(W) ||
            llvm::none_of(Joined, [&](const Phi &P) { return P.Name == W; }))
          return false;
        const std::optional<FactBound> Most = boundOf(PerArm[A], W, Zero),
                                       Least = boundOf(PerArm[A], Zero, W);
        return Most && Least && *Most + *Least == FactBound();
      };
      auto ThroughZero = [&](const Facts &M, unsigned X,
                             unsigned Y) -> std::optional<FactBound> {
        if (X == Zero || Y == Zero)
          return std::nullopt;
        std::optional<FactBound> ToZero = boundOf(M, X, Zero),
                                 FromZero = boundOf(M, Zero, Y);
        if (!FromZero && ToZero && !isName(Y))
          if (const auto *I = std::get_if<Interval>(&Values[Y - 1]);
              I && I->Lo && fitsFact(-*I->Lo))
            FromZero = FactBound(-*I->Lo);
        if (!ToZero || !FromZero || !fitsFact(*ToZero + *FromZero))
          return std::nullopt;
        return *ToZero + *FromZero;
      };
      llvm::SmallDenseSet<unsigned, 4> Derivable;
      for (const Phi &P : Joined)
        for (unsigned A = 0; A < ArmOf.size(); ++A)
          if (ConstantIn(P.Name, A))
            Derivable.insert(P.Name);
      for (const auto &Fixed : Pinned)
        for (unsigned W : Fixed)
          if (!llvm::all_of(Pinned,
                            [&](const auto &In) { return In.count(W); }))
            Derivable.insert(W);
      auto Derives = [&](unsigned X, unsigned Y) {
        return Derivable.count(X) || Derivable.count(Y) ||
               Below.count(factKey(X, Y));
      };
      llvm::SmallDenseSet<uint64_t, 8> Moving;
      auto BoundIn = [&](unsigned A, unsigned X, unsigned Y,
                         bool &Explicit) -> std::optional<FactBound> {
        const std::optional<FactBound> Stated = boundOf(PerArm[A], X, Y);
        if ((Stated && LoopHead[B]) || !Derives(X, Y) ||
            (!ConstantIn(X, A) && !ConstantIn(Y, A) &&
             !Paired.contains(factKey(X, Y)) && !Moving.count(factKey(X, Y))))
          return Stated;
        const std::optional<FactBound> Given = ThroughZero(PerArm[A], X, Y);
        if (Stated)
          return Given && Given->slt(*Stated) ? Given : Stated;
        Explicit = false;
        return Given;
      };
      llvm::SmallVector<std::pair<uint64_t, FactBound>, 4> Extra;
      auto Candidate = [&](uint64_t K) {
        unsigned X = factLeft(K), Y = factRight(K);
        if (!Derives(X, Y) || PerArm[0].count(K) ||
            llvm::any_of(Extra, [&](const auto &E) { return E.first == K; }))
          return;
        std::optional<FactBound> Most;
        for (unsigned A = 0; A < PerArm.size(); ++A) {
          bool Explicit = true;
          std::optional<FactBound> Bound = BoundIn(A, X, Y, Explicit);
          if (!Bound)
            return;
          if (!Most || Most->slt(*Bound))
            Most = *Bound;
        }
        Extra.push_back({K, *Most});
      };
      for (uint64_t K : Paired)
        Candidate(K);
      auto Moves = [&](unsigned X, unsigned Y) {
        std::optional<FactBound> First = boundOf(PerArm[0], X, Y);
        return First && llvm::any_of(PerArm, [&](const Facts &R) {
                 std::optional<FactBound> Is = boundOf(R, X, Y);
                 return Is && *Is != *First;
               });
      };
      for (const Phi &P : Joined) {
        if (!IntegerNames.count(P.Name) ||
            llvm::none_of(ArmOf, [&](unsigned I) {
              return std::holds_alternative<llvm::APInt>(P.Held[I]);
            }))
          continue;
        const bool Above = Moves(P.Name, Zero), Under = Moves(Zero, P.Name);
        if (!Above && !Under)
          continue;
        for (const auto &Stated : PerArm[0]) {
          const unsigned X = factLeft(Stated.first),
                         Y = factRight(Stated.first);
          const unsigned Other = X == Zero ? Y : X;
          if ((X == Zero) == (Y == Zero) || Other == P.Name ||
              !(Limits.contains(Other) || isNameOf(B, Term(Other))) ||
              !(X == Zero ? Above : Under) || !Moves(X, Y))
            continue;
          const uint64_t Between =
              X == Zero ? factKey(P.Name, Y) : factKey(X, P.Name);
          Moving.insert(Between);
          Candidate(Between);
        }
      }
      if (!Derivable.empty()) {
        for (unsigned From = 1; From < PerArm.size(); ++From)
          for (const auto &Stated : PerArm[From])
            Candidate(Stated.first);
      }
      Facts Hull = PerArm[0];
      llvm::SmallVector<uint64_t, 4> Derived;
      for (auto &[K, C] : Hull) {
        bool Explicit = true;
        C = *BoundIn(0, factLeft(K), factRight(K), Explicit);
      }
      for (unsigned A = 1; A < PerArm.size(); ++A) {
        llvm::SmallVector<uint64_t, 8> Gone;
        for (auto &[K, C] : Hull) {
          bool Explicit = true;
          std::optional<FactBound> Bound =
              BoundIn(A, factLeft(K), factRight(K), Explicit);
          if (!Bound) {
            Gone.push_back(K);
            continue;
          }
          if (SafeCBoundsJoin && C.slt(*Bound))
            C = *Bound;
          if (!Explicit)
            Derived.push_back(K);
        }
        for (uint64_t K : Gone)
          Hull.erase(K);
      }
      for (const auto &[K, C] : Extra) {
        Hull[K] = C;
        Derived.push_back(K);
      }
      for (uint64_t K : Derived)
        if (auto It = Hull.find(K); It != Hull.end())
          if (std::optional<FactBound> Given =
                  ThroughZero(Hull, factLeft(K), factRight(K));
              Given && Given->sle(It->second) && !Below.count(K))
            Hull.erase(It);
      return std::optional<Facts>(std::move(Hull));
    };
    llvm::SmallVector<std::pair<unsigned, const State *>, 4> Every;
    for (unsigned I = 0; I < Arms.size(); ++I)
      Every.push_back({I, Arms[I]});
    J.Bounds = std::move(*HullOf(Every));
    auto StaysCurrent = [&](unsigned V) {
      return Stays(V) && llvm::all_of(reached(V), [&](unsigned U) {
               return U > NumRegs || current(J, U);
             });
    };
    if (!Entry)
      keepConditions(J.Bounds, Arms, Phis, StaysCurrent);
    if (!Wanted.empty())
      keepWanted(B, J.Bounds, Arms, Joined, StaysCurrent);
    keepStrides(J, B, Arms, Measures, StaysCurrent, Entry,
                From.size() == Preds[B].size());
    if (!closeFacts(J.Bounds))
      return std::nullopt;
    auto ShownNotZero = [](const State &A, const Term &T) {
      const auto *V = std::get_if<unsigned>(&T);
      return V && A.NotZero.count(*V);
    };
    auto IsNotZero = [&](const State &A, const Term &T) {
      const Term None(llvm::APInt(ProofBits, 0));
      const llvm::APInt Less(ProofBits, -1, true);
      return ShownNotZero(A, T) || provesLE(A, None, T, Less) ||
             provesLE(A, T, None, Less);
    };
    auto Keep = [&](const WhereSets::key_type &Key,
                    llvm::ArrayRef<std::pair<unsigned, const State *>> Which) {
      if (Which.size() == Arms.size() &&
          llvm::all_of(Which, [&](const auto &W) {
            return W.second->Bounds == Arms[W.first]->Bounds &&
                   llvm::set_is_subset(W.second->NotZero,
                                       Arms[W.first]->NotZero);
          })) {
        J.Where[Key] = Shown();
        return;
      }
      std::optional<Facts> Set = Which.empty() ? std::nullopt : HullOf(Which);
      if (!Set || !closeFacts(*Set)) {
        J.Where[Key] = std::nullopt;
        return;
      }
      impliedBy(*Set, J.Bounds);
      std::set<unsigned> NotZero;
      for (unsigned V : Which.front().second->NotZero)
        if (!isNameOf(B, V) && IsRead(V) &&
            llvm::all_of(Which, [&](const auto &W) {
              return IsNotZero(*W.second, V) || Arms[W.first]->NotZero.count(V);
            }))
          NotZero.insert(V);
      for (const Phi &P : Phis)
        if (llvm::all_of(Which, [&](const auto &W) {
              const Term &Held = P.Held[W.first];
              return IsNotZero(*W.second, Held) ||
                     ShownNotZero(*Arms[W.first], Held);
            }))
          NotZero.insert(P.Name);
      J.Where[Key] = Shown{std::move(*Set), std::move(NotZero)};
    };
    std::deque<State> Assumed;
    for (const auto &Entry : Arms[0]->Where) {
      const WhereSets::key_type &Key = Entry.first;
      if (isNameOf(B, Term(Key.first)) || !IsRead(Key.first) ||
          !llvm::all_of(Arms,
                        [&](const State *A) { return A->Where.count(Key); }))
        continue;
      llvm::SmallVector<std::pair<unsigned, const State *>, 4> Which;
      for (unsigned I = 0; I < Arms.size(); ++I) {
        State &E = Assumed.emplace_back(Arms[I]->facts());
        const Term Zero(llvm::APInt(ProofBits, 0));
        if (compare(E, Key.second, Term(Key.first), Zero) &&
            assume(E, Arms[I]->Where, Key.second, Term(Key.first), Zero,
                   BlockComparisons::Ignored))
          Which.push_back({I, &E});
      }
      Keep(Key, Which);
    }
    for (const auto &[N, Held, Shift] : Phis)
      for (Cmp Kind : {Cmp::Ne, Cmp::Eq}) {
        llvm::SmallVector<std::pair<unsigned, const State *>, 4> Which;
        bool Tells = Kind == Cmp::Ne;
        for (unsigned I = 0; I < Arms.size(); ++I) {
          if (const auto *K = std::get_if<llvm::APInt>(&Held[I])) {
            if (K->isZero() == (Kind == Cmp::Eq))
              Which.push_back({I, Arms[I]});
            else
              Tells = true;
            continue;
          }
          unsigned V = std::get<unsigned>(Held[I]);
          if (!Arms[I]->Where.count({V, Kind})) {
            Which.push_back({I, Arms[I]});
            continue;
          }
          Tells = true;
          State &E = Assumed.emplace_back(Arms[I]->facts());
          const Term Zero(llvm::APInt(ProofBits, 0));
          if (compare(E, Kind, Term(V), Zero) &&
              assume(E, Arms[I]->Where, Kind, Term(V), Zero,
                     BlockComparisons::Ignored))
            Which.push_back({I, &E});
        }
        if (Tells)
          Keep({N, Kind}, Which);
      }
    for (unsigned V : Arms[0]->NotZero)
      if (!isNameOf(B, V) && llvm::all_of(Arms, [&](const State *A) {
            return A->NotZero.count(V);
          }))
        J.NotZero.insert(V);
    for (const State *From : Arms)
      for (unsigned V : From->Fits)
        if (!boundToNameOf(B, V) && llvm::all_of(Arms, [&](const State *A) {
              return stillFits(*A, V);
            }))
          J.Fits.insert(V);
    for (const Phi &P : Phis) {
      const auto All = llvm::seq<unsigned>(0, Arms.size());
      if (llvm::any_of(
              All,
              [&](unsigned I) { return ShownNotZero(*Arms[I], P.Held[I]); }) &&
          llvm::all_of(
              All, [&](unsigned I) { return IsNotZero(*Arms[I], P.Held[I]); }))
        J.NotZero.insert(P.Name);
    }
    for (const auto &Entry : Arms[0]->Bytes)
      if (!isNameOf(B, Term(Entry.first)) && !isNameOf(B, Entry.second) &&
          llvm::all_of(Arms, [&](const State *A) {
            auto It = A->Bytes.find(Entry.first);
            return It != A->Bytes.end() && It->second == Entry.second;
          }))
        J.Bytes.insert(Entry);
    for (const auto &Entry : Arms[0]->CallZeros)
      if (!isNameOf(B, Term(Entry.first.Origin)) &&
          !isNameOf(B, Term(Entry.first.Result)) &&
          !isNameOf(B, Entry.second) && llvm::all_of(Arms, [&](const State *A) {
            auto It = A->CallZeros.find(Entry.first);
            return It != A->CallZeros.end() && It->second == Entry.second;
          }))
        J.CallZeros.insert(Entry);
    auto NoneOrWritten = [](const State &A, const Term &Held, unsigned Origin,
                            const Term &End) {
      if (const auto *K = std::get_if<llvm::APInt>(&Held); K && K->isZero())
        return true;
      const auto *V = std::get_if<unsigned>(&Held);
      return llvm::any_of(A.CallZeros, [&](const auto &Z) {
        return Z.first.Origin == Origin && Z.second == End && V &&
               Z.first.Kind == Cmp::Eq && Z.first.Result == *V;
      });
    };
    for (const State *From : Arms)
      for (const auto &Zero : From->CallZeros) {
        const auto &Z = Zero.first;
        const Term &End = Zero.second;
        if (!isNameOf(B, Term(Z.Origin)) && !isNameOf(B, End))
          for (const Phi &P : Phis)
            if (llvm::all_of(
                    llvm::seq<unsigned>(0, Arms.size()), [&](unsigned I) {
                      return NoneOrWritten(*Arms[I], P.Held[I], Z.Origin, End);
                    }))
              J.CallZeros.insert({{Z.Origin, Cmp::Eq, P.Name}, End});
      }
    for (const auto &Entry : Arms[0]->SizedBy)
      if (!isNameOf(B, Entry.first) && !isNameOf(B, Entry.second) &&
          llvm::all_of(Arms, [&](const State *A) {
            auto It = A->SizedBy.find(Entry.first);
            return It != A->SizedBy.end() && It->second == Entry.second;
          }))
        J.SizedBy.insert(Entry);
    for (const GuardedLE &G : Arms[0]->Guarded)
      if (!isNameOf(B, G.Guard) && !isNameOf(B, G.LHS) && !isNameOf(B, G.RHS) &&
          llvm::all_of(Arms, [&](const State *A) {
            return llvm::is_contained(A->Guarded, G);
          }))
        J.Guarded.push_back(G);
    for (const auto &G : Arms[0]->GuardedFits)
      if (!isNameOf(B, G.first) && !boundToNameOf(B, G.second) &&
          llvm::all_of(Arms,
                       [&](const State *A) { return A->GuardedFits.count(G); }))
        J.GuardedFits.insert(G);
    for (const Guess &G : Guesses) {
      Entered[B].erase(factKey(G.X, G.Y));
      le(J, G.X, G.Y, G.By);
    }
    boundProducts(J, B);
    joinSegments(J, B, Arms, Phis);
    return J;
  }
  /// The facts on elements that each arm shows, where a value that an arm's
  /// fact names may be what the arm gives one of B's names. A loop head takes
  /// back one it lost at most MaxRestated times, so that its visits end.
  void joinSegments(State &J, unsigned B, llvm::ArrayRef<const State *> Arms,
                    llvm::ArrayRef<Phi> Phis) {
    if (!ReadsElements)
      return;
    auto Stays = [&](const Term &T) {
      const auto *V = std::get_if<unsigned>(&T);
      return !V || (!boundToNameOf(B, *V) && current(J, *V));
    };
    auto In = [&](unsigned I, const Measured &M) -> Measured {
      const auto *P = llvm::find_if(
          Phis, [&](const Phi &P) { return Term(P.Name) == M.Base; });
      if (P == Phis.end())
        return M;
      Measured Is = rooted(*Arms[I], P->Held[I]);
      Is.Shift += P->Shift[I] + M.Shift;
      return Is;
    };
    auto As = [&](unsigned I, const Measured &M) {
      llvm::SmallVector<Measured, 3> Out;
      if (Stays(M.Base))
        Out.push_back(M);
      const auto *K = std::get_if<llvm::APInt>(&M.Base);
      for (const Phi &P : Phis) {
        const Measured Held = rooted(*Arms[I], P.Held[I]);
        const auto *HeldK = std::get_if<llvm::APInt>(&Held.Base);
        const llvm::APInt Past = M.Shift - Held.Shift - P.Shift[I];
        if (K && HeldK)
          Out.push_back({Term(P.Name), *K - *HeldK + Past});
        else if (!K && Held.Base == M.Base)
          Out.push_back({Term(P.Name), Past});
      }
      return Out;
    };
    std::vector<SegmentFact> Tried;
    for (unsigned I = 0; I < Arms.size(); ++I)
      for (const SegmentFact &G : Arms[I]->Segments) {
        if (!G.Array.InSlot && !Stays(Term(G.Array.Base)))
          continue;
        for (const Measured &Lo : As(I, G.Lo))
          for (const Measured &Hi : As(I, G.Hi))
            for (const Measured &Bound : As(I, G.Bound)) {
              const SegmentFact Is{G.Array, Lo, Hi, G.Kind, Bound};
              if (Tried.size() == MostSegmentsTried ||
                  llvm::is_contained(Tried, Is))
                continue;
              Tried.push_back(Is);
              if (llvm::all_of(
                      llvm::seq<unsigned>(0, Arms.size()), [&](unsigned A) {
                        return provesSegment(*Arms[A], {Is.Array, In(A, Is.Lo),
                                                        In(A, Is.Hi), Is.Kind,
                                                        In(A, Is.Bound)});
                      }))
                addSegment(J, Is);
            }
      }
    if (!LoopHead[B])
      return;
    auto Losses = [&](const SegmentFact &G) -> unsigned & {
      auto It = llvm::find_if(LostSegments[B],
                              [&](const auto &L) { return L.first == G; });
      if (It == LostSegments[B].end()) {
        LostSegments[B].push_back({G, 0});
        It = std::prev(LostSegments[B].end());
      }
      return It->second;
    };
    if (this->In[B])
      for (const SegmentFact &G : this->In[B]->Segments)
        if (!llvm::is_contained(J.Segments, G))
          ++Losses(G);
    llvm::erase_if(J.Segments, [&](const SegmentFact &G) {
      if (this->In[B] && llvm::is_contained(this->In[B]->Segments, G))
        return false;
      return LostSegments[B].size() >= MostSegmentsTried ||
             Losses(G) > MaxRestated;
    });
  }

  /// A value that every arm of N's join holds and that M is, in Units, of each
  /// of Pointers, what N may be where it is not null. None at a loop head: past
  /// it the value may be another one, and N's bounds would follow it.
  std::optional<unsigned>
  heldOnEachArm(unsigned N, Measure M, const llvm::APInt &Unit,
                llvm::ArrayRef<std::pair<const State *, PointerValue>> Pointers,
                llvm::ArrayRef<std::pair<const State *, Term>> Arms) const {
    const unsigned B = NameBlock[N - NumRegs - 1];
    if (LoopHead[B] || !Reducible)
      return std::nullopt;
    std::optional<unsigned> Of;
    for (const auto &[St, P] : Pointers) {
      const std::optional<Measured> Is = measured(*St, P, M, Unit);
      const auto *V = Is ? std::get_if<unsigned>(&Is->Base) : nullptr;
      if (!V || !Is->Shift.isZero())
        return std::nullopt;
      if (!Of)
        Of = sourceOnEachArm(*St, *V, B, Arms);
      if (!Of || !equal(*St, *V, *Of))
        return std::nullopt;
    }
    const auto Held = NameValues.find(N);
    if (Held == NameValues.end())
      return Of;
    const PointerValue *Was = boundsIn(Held->second);
    const ScaledTerm Is{*Of, Unit};
    const bool Kept =
        Was && (M == Measure::Size
                    ? Was->SizeTerm == Is
                    : llvm::ArrayRef(Was->OffsetTerms) == llvm::ArrayRef(Is));
    return Kept ? Of : std::nullopt;
  }
  /// V, or what V is loaded, converted, moved by 0 or computed from in St, that
  /// every arm of block B's join holds.
  std::optional<unsigned>
  sourceOnEachArm(const State &St, unsigned V, unsigned B,
                  llvm::ArrayRef<std::pair<const State *, Term>> Arms) const {
    llvm::SmallVector<unsigned, 4> Chain{V};
    for (unsigned I = 0; I < Chain.size(); ++I) {
      const unsigned W = Chain[I];
      if (W != Zero && !boundToNameOf(B, W) &&
          llvm::all_of(reached(W), [&](unsigned U) {
            return llvm::all_of(
                Arms, [&](const auto &Arm) { return current(*Arm.first, U); });
          }))
        return W;
      if (W == Zero || isName(W))
        continue;
      auto Follow = [&](unsigned From) {
        if (!llvm::is_contained(Chain, From) && equal(St, V, From))
          Chain.push_back(From);
      };
      for (const std::optional<Term> &T : {Reads[W - 1], Converted[W - 1]})
        if (const auto *From = T ? std::get_if<unsigned>(&*T) : nullptr)
          Follow(*From);
      if (Shifted[W - 1])
        Follow(Shifted[W - 1]->Source);
      if (NumberedOf[W - 1])
        Follow(*NumberedOf[W - 1]);
    }
    return std::nullopt;
  }

  /// J3-J4: the hull of the values the arms hold for name N, each read in
  /// its own state: a pointer, null (constant 0, or a register whose value
  /// is exactly 0), or a value that may be null and is guarded by the held
  /// term itself; any other arm gives no value. The hull may be null,
  /// guarded by N, when any arm may be.
  std::optional<Value>
  nameHull(unsigned N, const llvm::APInt &Unit,
           llvm::ArrayRef<std::pair<const State *, Term>> Arms) {
    std::optional<PointerValue> H;
    llvm::SmallVector<std::pair<const State *, PointerValue>, 4> Pointers;
    bool MayBeNull = false;
    for (const auto &[St, T] : Arms) {
      if (const auto *K = std::get_if<llvm::APInt>(&T)) {
        if (!K->isZero())
          return std::nullopt;
        MayBeNull = true;
        continue;
      }
      Value V = valueOf(*St, T);
      PointerValue P;
      if (const auto *Null = std::get_if<Interval>(&V);
          Null && Null->Lo && Null->Hi && Null->Lo->isZero() &&
          Null->Hi->isZero()) {
        MayBeNull = true;
        continue;
      }
      if (const auto *PV = std::get_if<PointerValue>(&V)) {
        P = *PV;
      } else if (const auto *M = std::get_if<MaybeNull>(&V);
                 M && llvm::is_contained(M->Guards, std::get<unsigned>(T))) {
        P = M->Bounds;
        MayBeNull = true;
      } else {
        return std::nullopt;
      }
      P.Origin = originOf(T, P);
      Pointers.push_back({St, P});
      if (!H) {
        H = PointerValue{P.Offset,     P.Size,
                         {},           std::nullopt,
                         std::nullopt, P.MayHoldMore || P.SizeTerm};
        continue;
      }
      auto Low = [](const std::optional<llvm::APInt> &A,
                    const std::optional<llvm::APInt> &B) {
        return A && B ? std::optional(A->slt(*B) ? *A : *B) : std::nullopt;
      };
      auto High = [](const std::optional<llvm::APInt> &A,
                     const std::optional<llvm::APInt> &B) {
        return A && B ? std::optional(A->sgt(*B) ? *A : *B) : std::nullopt;
      };
      H->Offset = Interval{Low(H->Offset.Lo, P.Offset.Lo),
                           High(H->Offset.Hi, P.Offset.Hi)};
      H->MayHoldMore |= P.MayHoldMore || P.SizeTerm || P.Size != H->Size;
      if (P.Size.slt(H->Size))
        H->Size = P.Size;
    }
    if (!H)
      return std::nullopt;
    if (Pointers.size() == Arms.size() &&
        llvm::all_of(Pointers, [](const auto &P) {
          return P.second.Origin.has_value();
        })) {
      std::vector<unsigned> Of;
      for (const auto &P : Pointers)
        Of.push_back(*P.second.Origin);
      if (llvm::all_equal(Of)) {
        H->Origin = Of.front();
      } else {
        auto Held = NameValues.find(N);
        const PointerValue *Was =
            Held == NameValues.end() ? nullptr : boundsIn(Held->second);
        if (Was && Was->Origin && JoinedArms.count(*Was->Origin))
          llvm::replace(Of, *Was->Origin, Zero);
        H->Origin = joinedOrigin(NameBlock[N - NumRegs - 1], Of);
      }
    }
    auto Names = [&](Measure M, const llvm::APInt &By) {
      return !MayBeNull && llvm::all_of(Pointers, [&](const auto &P) {
        return measured(*P.first, P.second, M, By).has_value();
      });
    };
    const PointerValue &First = Pointers.front().second;
    const auto *SizeOf =
        First.SizeTerm ? std::get_if<unsigned>(&First.SizeTerm->T) : nullptr;
    const llvm::APInt None(ProofBits, 0);
    auto SizedAsFirst = [&](const State &St, const PointerValue &P) {
      if (!First.SizeTerm || !P.SizeTerm)
        return P.SizeTerm == First.SizeTerm && P.Size == First.Size;
      if (P.SizeTerm == First.SizeTerm)
        return true;
      const auto *Of = std::get_if<unsigned>(&P.SizeTerm->T);
      if (!Of || !SizeOf || P.SizeTerm->K != First.SizeTerm->K)
        return false;
      JoinedSizes.insert(*SizeOf);
      return current(St, *SizeOf) && provesScaledLE(St, *Of, *SizeOf, None) &&
             provesScaledLE(St, *SizeOf, *Of, None);
    };
    bool SameSize = Pointers.size() == Arms.size() &&
                    llvm::all_of(Pointers, [&](const auto &P) {
                      return SizedAsFirst(*P.first, P.second);
                    });
    if (SameSize && !MeasureIds.count({N, Measure::Size}) &&
        !(SizeOf && boundToNameOf(NameBlock[N - NumRegs - 1], *SizeOf)))
      H->SizeTerm = First.SizeTerm;
    else if (Names(Measure::Size, Unit)) {
      const bool First = !MeasureIds.count({N, Measure::Size});
      const unsigned Size = measureName(N, Measure::Size);
      H->SizeTerm = ScaledTerm{Size, Unit};
      for (const auto &[St, P] : Pointers) {
        const Measured Is = *measured(*St, P, Measure::Size, Unit);
        if (First || std::holds_alternative<llvm::APInt>(Is.Base))
          if (std::optional<llvm::APInt> Least = ends(*St, Is.Base).Lo)
            addThreshold(factKey(Zero, Size), -(*Least + Is.Shift));
      }
    }
    for (const llvm::APInt &By : {Unit, llvm::APInt(ProofBits, 1)})
      if (MayBeNull && !H->SizeTerm)
        if (std::optional<unsigned> Is =
                heldOnEachArm(N, Measure::Size, By, Pointers, Arms))
          H->SizeTerm = ScaledTerm{*Is, By};
    if (H->SizeTerm)
      H->MayHoldMore = llvm::any_of(
          Pointers, [](const auto &P) { return P.second.MayHoldMore; });
    const llvm::APInt OffsetUnit =
        H->Origin && CarriedSizes.contains(*H->Origin)
            ? llvm::APInt(ProofBits, 1)
            : Unit;
    bool Exact = H->Offset.Lo && H->Offset.Hi && *H->Offset.Lo == *H->Offset.Hi;
    if ((!Exact || MeasureIds.count({N, Measure::Offset})) &&
        Names(Measure::Offset, OffsetUnit))
      H->OffsetTerms = {
          ScaledTerm{measureName(N, Measure::Offset), OffsetUnit}};
    else if (MayBeNull && !Exact)
      if (std::optional<unsigned> Is =
              heldOnEachArm(N, Measure::Offset, OffsetUnit, Pointers, Arms))
        H->OffsetTerms = {ScaledTerm{*Is, OffsetUnit}};
    if (MayBeNull)
      return Value(
          MaybeNull{std::move(*H), {N}, exactly(llvm::APInt(ProofBits, 0))});
    return Value(std::move(*H));
  }

  /// The measures the join being run named, each with what it was at the
  /// block's last visit, where the name's value stated it without a name.
  llvm::SmallVector<std::pair<unsigned, Measured>, 2> NewlyNamed;

  /// J8: an unset entry takes its first hull; a held entry whose hull differs,
  /// or gives no value, is dropped for the run, but that an offset or a size
  /// may come to be stated by a name, and a size term may go, once each. The
  /// constants a term states are read from the facts (measuredIn).
  void setNameValue(unsigned N, std::optional<Value> Hull) {
    auto It = NameValues.find(N);
    if (It != NameValues.end() &&
        std::holds_alternative<std::monostate>(It->second))
      return;
    if (It == NameValues.end()) {
      if (Hull) {
        NameValues[N] = std::move(*Hull);
        NameValuesChanged = true;
      }
      return;
    }
    auto Named = [&](const ScaledTerm &T, Measure M) -> bool {
      auto Id = MeasureIds.find({N, M});
      return Id != MeasureIds.end() && T.T == Term(Id->second);
    };
    auto Follows = [&](const PointerValue &Held, const PointerValue &New) {
      bool Offset =
          Held.OffsetTerms.empty()
              ? !New.OffsetTerms.empty() || (Held.Offset.Lo == New.Offset.Lo &&
                                             Held.Offset.Hi == New.Offset.Hi)
              : !New.OffsetTerms.empty() ||
                    !Named(Held.OffsetTerms.front(), Measure::Offset);
      if (!Offset)
        return false;
      if (New.SizeTerm && Named(*New.SizeTerm, Measure::Size))
        return true;
      if (!Held.SizeTerm)
        return Held.Size == New.Size;
      return !Named(*Held.SizeTerm, Measure::Size) &&
             (!New.SizeTerm || Held.SizeTerm == New.SizeTerm);
    };
    auto MoreArms = [&](const PointerValue &Held, const PointerValue &New) {
      return Held.Origin && New.Origin &&
             JoinedArms.lookup(*Held.Origin) < JoinedArms.lookup(*New.Origin);
    };
    auto Same = [](const PointerValue &Held, const PointerValue &New) {
      return Held.OffsetTerms.empty() == New.OffsetTerms.empty() &&
             (Held.SizeTerm == New.SizeTerm || !Held.SizeTerm) &&
             (Held.Origin == New.Origin || !Held.Origin);
    };
    if (Hull) {
      auto *HeldP = std::get_if<PointerValue>(&It->second);
      auto *NewP = std::get_if<PointerValue>(&*Hull);
      if (auto *HeldM = std::get_if<MaybeNull>(&It->second))
        HeldP = &HeldM->Bounds;
      if (auto *NewM = std::get_if<MaybeNull>(&*Hull))
        NewP = &NewM->Bounds;
      if (HeldP && NewP && It->second.index() == Hull->index() &&
          Follows(*HeldP, *NewP)) {
        if (Same(*HeldP, *NewP) && HeldP->MayHoldMore >= NewP->MayHoldMore &&
            !(NewP->SizeTerm && !HeldP->SizeTerm &&
              Named(*NewP->SizeTerm, Measure::Size)))
          return;
        if (!HeldP->SizeTerm && NewP->SizeTerm &&
            !Named(*NewP->SizeTerm, Measure::Size)) {
          NewP->SizeTerm.reset();
          NewP->MayHoldMore = true;
        }
        if (HeldP->Origin != NewP->Origin && !MoreArms(*HeldP, *NewP))
          NewP->Origin.reset();
        const std::optional<State> &Before = In[NameBlock[N - NumRegs - 1]];
        auto Stated = [&](Measure M, const ScaledTerm &T) {
          if (!Before || !Named(T, M))
            return;
          if (std::optional<Measured> Was = measured(*Before, *HeldP, M, T.K))
            NewlyNamed.push_back({std::get<unsigned>(T.T), std::move(*Was)});
        };
        if (HeldP->OffsetTerms.empty() && !NewP->OffsetTerms.empty())
          Stated(Measure::Offset, NewP->OffsetTerms.front());
        if (NewP->SizeTerm && !(HeldP->SizeTerm == NewP->SizeTerm))
          Stated(Measure::Size, *NewP->SizeTerm);
        It->second = std::move(*Hull);
        NameValuesChanged = true;
        return;
      }
    }
    It->second = std::monostate{};
    NameValuesChanged = true;
  }

  /// New widened against Old at loop head B: a cell keeps its operand only
  /// where both hold it, else B's name; a fact keeps Old's bound where New's is
  /// as tight or tighter, and a fact that weakened rises to the next threshold
  /// for its two variables, or is dropped (and, where two facts each state the
  /// other again from a third, stays dropped after MaxRestated times). A lower
  /// bound of 0 or more that the facts left then state below 0 becomes 0.
  State widenAt(unsigned B, const State &Old, State New) {
    State Before = Old;
    for (const auto &[Name, Was] : NewlyNamed)
      if (isNameOf(B, Term(Name))) {
        le(Before, Name, Was.Base, Was.Shift);
        le(Before, Was.Base, Name, -Was.Shift);
      }
    llvm::SmallDenseSet<unsigned, 4> WasConstant;
    for (auto It = New.Cells.begin(); It != New.Cells.end();) {
      auto O = Before.Cells.find(It->first);
      if (O == Before.Cells.end()) {
        It = New.Cells.erase(It);
        continue;
      }
      if (!(O->second == It->second)) {
        unsigned N = nameFor(B, It->first);
        setNameValue(N, nameHull(N, unitOf(typeAt(It->first)),
                                 {{&Old, O->second}, {&New, It->second}}));
        aliasMeasures(New, N, It->second);
        aliasMeasures(Before, N, O->second);
        alias(New, N, It->second);
        alias(Before, N, O->second);
        if (std::holds_alternative<llvm::APInt>(O->second))
          WasConstant.insert(N);
        It->second = N;
        O->second = N;
      }
      ++It;
    }
    auto Widen = [&](Facts &Now, const Facts &Was) {
      const FactBound AtZero(llvm::APInt(ProofBits, 0));
      llvm::SmallVector<uint64_t, 8> Gone, NotNegative;
      for (auto &[K, C] : Now) {
        std::optional<FactBound> Bound =
            boundOf(Was, factLeft(K), factRight(K));
        if ((!Bound || (C.slt(*Bound) && Dropped[B].contains(K))) &&
            (Thresholds.count(K) || KeptWanted.count(K)) &&
            Entered[B].insert(K).second)
          continue;
        if (Bound && C.sle(*Bound)) {
          C = *Bound;
          continue;
        }
        std::optional<FactBound> Next;
        if (!Bound && factLeft(K) != Zero && factRight(K) != Zero &&
            (WasConstant.count(factLeft(K)) ||
             WasConstant.count(factRight(K)))) {
          std::optional<FactBound> ToZero = boundOf(Was, factLeft(K), Zero),
                                   FromZero = boundOf(Was, Zero, factRight(K));
          if (ToZero && FromZero && fitsFact(*ToZero + *FromZero) &&
              C.sle(*ToZero + *FromZero))
            Next = *ToZero + *FromZero;
        }
        if (Bound)
          if (auto T = Thresholds.find(K); T != Thresholds.end())
            for (const llvm::APInt &Candidate : T->second)
              if (const FactBound Is(Candidate);
                  C.sle(Is) && (!Next || Is.slt(*Next)))
                Next = Is;
        if (auto Of = New.Strides.find(factLeft(K));
            Bound && Next && Of != New.Strides.end() &&
            C.slt(*Bound + FactBound(Of->second.K)) &&
            StrideRaised[B].insert(K).second)
          continue;
        if (Next)
          C = *Next;
        else {
          Gone.push_back(K);
          if (factLeft(K) == Zero && C.sle(AtZero))
            NotNegative.push_back(K);
        }
      }
      for (uint64_t K : Gone) {
        Now.erase(K);
        Dropped[B].try_emplace(K, 0);
      }
      closeFacts(Now);
      bool Raised = false;
      for (uint64_t K : NotNegative)
        if (auto It = Now.find(K); It != Now.end() && AtZero.slt(It->second)) {
          It->second = AtZero;
          Raised = true;
        }
      if (Raised)
        closeFacts(Now);
      for (uint64_t K : Gone)
        if (Now.count(K) && ++Dropped[B][K] > MaxRestated)
          Now.erase(K);
    };
    Widen(New.Bounds, Before.Bounds);
    for (auto &[Key, Set] : New.Where)
      if (auto O = Old.Where.find(Key);
          Set && O != Old.Where.end() && O->second) {
        Widen(Set->Bounds, O->second->Bounds);
        llvm::set_intersect(Set->NotZero, O->second->NotZero);
      }
    for (auto It = New.Fits.begin(); It != New.Fits.end();)
      It = Before.Fits.count(*It) ? std::next(It) : New.Fits.erase(It);
    for (auto It = New.NotZero.begin(); It != New.NotZero.end();)
      if (Before.NotZero.count(*It))
        ++It;
      else
        It = New.NotZero.erase(It);
    for (auto It = New.Bytes.begin(); It != New.Bytes.end();)
      if (auto B = Before.Bytes.find(It->first);
          B != Before.Bytes.end() && B->second == It->second)
        ++It;
      else
        It = New.Bytes.erase(It);
    for (auto It = New.CallZeros.begin(); It != New.CallZeros.end();)
      if (auto B = Before.CallZeros.find(It->first);
          B != Before.CallZeros.end() && B->second == It->second)
        ++It;
      else
        It = New.CallZeros.erase(It);
    for (auto It = New.SizedBy.begin(); It != New.SizedBy.end();)
      if (auto B = Before.SizedBy.find(It->first);
          B != Before.SizedBy.end() && B->second == It->second)
        ++It;
      else
        It = New.SizedBy.erase(It);
    llvm::erase_if(New.Guarded, [&](const GuardedLE &G) {
      return !llvm::is_contained(Before.Guarded, G);
    });
    for (auto It = New.GuardedFits.begin(); It != New.GuardedFits.end();)
      It = Before.GuardedFits.count(*It) ? std::next(It)
                                         : New.GuardedFits.erase(It);
    boundProducts(New, B);
    return New;
  }
  /// The values the variable V has in St, by its bounds, else by those of the
  /// operands of the term it numbers where that does not wrap.
  std::optional<Interval> rangeIn(const State &St, unsigned V) const {
    const std::optional<llvm::APInt> L = lo(St, V), H = hi(St, V);
    if (L && H)
      return Interval{L, H};
    const auto Op = NumberedOperands.find(V);
    if (Op == NumberedOperands.end())
      return std::nullopt;
    const Numbered &Of = Op->second;
    const std::optional<Interval> Range = typeRange(Ctx, Of.Type);
    if (Of.Kind == Arith::Mul)
      return productRange(St, Of);
    const auto *C = std::get_if<llvm::APInt>(&Of.X);
    const std::optional<Interval> X = C ? exactly(*C)
                                        : rangeIn(St, std::get<unsigned>(Of.X)),
                                  Y = rangeIn(St, Of.Y);
    if (!X || !Y || !Range)
      return std::nullopt;
    const bool Adds = Of.Kind == Arith::Add;
    const llvm::APInt Least = *X->Lo + (Adds ? *Y->Lo : -*Y->Hi),
                      Most = *X->Hi + (Adds ? *Y->Hi : -*Y->Lo);
    if (Least.slt(*Range->Lo) || Most.sgt(*Range->Hi))
      return std::nullopt;
    return Interval{Least, Most};
  }
  /// States in St the range of each product of a name of B by a constant that
  /// does not wrap, of each term that a balanced sum of B starts from, and of
  /// each name of B that steps by a variable (Lean's balanced_step).
  void boundProducts(State &St, unsigned B) {
    llvm::SmallSetVector<unsigned, 4> Products;
    for (const auto &[At, Held] : St.Cells)
      if (isNameOf(B, Held))
        if (auto Over = NumberedOver.find(std::get<unsigned>(Held));
            Over != NumberedOver.end())
          Products.insert(Over->second.begin(), Over->second.end());
    const llvm::APInt None(ProofBits, 0);
    auto Within = [&](unsigned N, const Interval &Is) {
      le(St, Term(N), Term(None), *Is.Hi);
      le(St, Term(None), Term(N), -*Is.Lo);
    };
    if (auto Starts = StartsFrom.find(B); Starts != StartsFrom.end())
      for (unsigned N : Starts->second)
        if (const std::optional<Interval> Is = rangeIn(St, N))
          Within(N, *Is);
    if (auto Steps = VariableSteps.find(B); Steps != VariableSteps.end())
      for (unsigned T : Steps->second) {
        const unsigned V =
            std::get<unsigned>(NumberedOperands.find(T)->second.X);
        if (const std::optional<Interval> Is = steppedRange(St, V))
          Within(V, *Is);
      }
    for (unsigned N : Products) {
      const Numbered &Of = NumberedOperands.find(N)->second;
      if (Of.Kind != Arith::Mul || std::holds_alternative<unsigned>(Of.X))
        continue;
      if (const std::optional<Interval> Is = productRange(St, Of))
        Within(N, *Is);
    }
  }
  /// The measures N's value names, each with T's as its operand in St.
  llvm::SmallVector<std::pair<unsigned, Measured>, 2>
  measuresOf(const State &St, unsigned N, const Term &T) const {
    llvm::SmallVector<std::pair<unsigned, Measured>, 2> Out;
    auto Held = NameValues.find(N);
    const auto *Named = Held == NameValues.end()
                            ? nullptr
                            : std::get_if<PointerValue>(&Held->second);
    if (!Named)
      return Out;
    Value V = valueOf(St, T);
    const auto *P = std::get_if<PointerValue>(&V);
    auto Add = [&](Measure M, const ScaledTerm &Name) {
      auto Id = MeasureIds.find({N, M});
      if (Id == MeasureIds.end() || !(Name.T == Term(Id->second)))
        return;
      if (P)
        if (std::optional<Measured> Is = measured(St, *P, M, Name.K))
          Out.push_back({Id->second, *Is});
    };
    if (!Named->OffsetTerms.empty())
      Add(Measure::Offset, Named->OffsetTerms.front());
    if (Named->SizeTerm)
      Add(Measure::Size, *Named->SizeTerm);
    return Out;
  }
  void aliasMeasures(State &St, unsigned N, const Term &T) {
    for (const auto &[Name, Is] : measuresOf(St, N, T)) {
      le(St, Name, Is.Base, Is.Shift);
      le(St, Is.Base, Name, -Is.Shift);
    }
  }
  static const Type *typeAt(const Place &P) {
    return std::visit(
        [](const auto &At) -> const Type * {
          using Kind = std::decay_t<decltype(At)>;
          if constexpr (std::is_same_v<Kind, LengthPlace> ||
                        std::is_same_v<Kind, ZeroPlace>)
            return nullptr;
          else
            return At.Ty;
        },
        P);
  }
  /// N equals T in St, when N is not yet in St's facts.
  void alias(State &St, unsigned N, const Term &T) {
    if (const auto *V = std::get_if<unsigned>(&T); V && *V == N)
      return;
    le(St, N, T, llvm::APInt(ProofBits, 0));
    le(St, T, N, llvm::APInt(ProofBits, 0));
  }

  /// [P, P + N) lies inside P's bounds at every offset P allows, in St.
  bool within(const State &St, const PointerValue &P, const Term &N) const {
    Value NV = valueOf(St, N);
    const auto *Count = std::get_if<Interval>(&NV);
    return Count && Count->Lo && !Count->Lo->isNegative() && notBelow(St, P) &&
           notPast(St, P, N, *Count);
  }
  /// P is at or after the lower end of its bounds in St, and no further past
  /// either end than an address that did not wrap.
  bool isNear(const State &St, const PointerValue &P) const {
    return notBelow(St, P) &&
           ((P.Offset.Hi &&
             P.Offset.Hi->sle(llvm::APInt(ProofBits, NearPastBytes))) ||
            isPastBy(St, P, NearPastBytes));
  }
  /// P is at most Bytes bytes past the upper end of its bounds in St.
  bool isPastBy(const State &St, const PointerValue &P, uint64_t Bytes) const {
    const llvm::APInt Past = -llvm::APInt(ProofBits, Bytes);
    return notPast(St, P, Term(Past), exactly(Past));
  }
  /// P is at or after the lower end of its bounds in St.
  bool notBelow(const State &St, const PointerValue &P) const {
    if (P.Offset.Lo && !P.Offset.Lo->isNegative())
      return true;
    if (P.OffsetTerms.empty())
      return false;
    Linear Before;
    for (const ScaledTerm &T : P.OffsetTerms)
      Before.add(T.T, -T.K);
    return provesLinear(St, Before);
  }
  /// P + N is at or before the upper end of P's bounds in St, for an N in
  /// Count.
  bool notPast(const State &St, const PointerValue &P, const Term &N,
               const Interval &Count) const {
    if (std::optional<llvm::APInt> End = plus(P.Offset.Hi, Count.Hi);
        End && End->sle(P.Size))
      return true;
    if (!P.SizeTerm && P.OffsetTerms.empty())
      return false;
    if (!P.SizeTerm) {
      Linear L;
      L.add(N, llvm::APInt(ProofBits, 1));
      for (const ScaledTerm &T : P.OffsetTerms)
        L.add(T.T, T.K);
      L.C -= P.Size;
      return provesLinear(St, L);
    }
    if (const auto *K = std::get_if<llvm::APInt>(&N);
        K && P.SizeTerm->K.isOne()) {
      if (P.OffsetTerms.size() == 1 && P.OffsetTerms[0].K.isOne() &&
          provesScaledLE(St, P.OffsetTerms[0].T, P.SizeTerm->T, -*K))
        return true;
      if (P.Offset.Hi && provesScaledLE(St, *P.Offset.Hi + *K, P.SizeTerm->T,
                                        llvm::APInt(ProofBits, 0)))
        return true;
    } else if (!K && P.SizeTerm->K.isOne() && P.Offset.Hi &&
               provesScaledLE(St, N, P.SizeTerm->T, -*P.Offset.Hi)) {
      return true;
    }
    llvm::APInt One(ProofBits, 1);
    Linear L;
    L.add(N, One);
    L.add(P.SizeTerm->T, -P.SizeTerm->K);
    if (!P.OffsetTerms.empty())
      for (const ScaledTerm &T : P.OffsetTerms)
        L.add(T.T, T.K);
    else if (P.Offset.Hi)
      L.C += *P.Offset.Hi;
    else
      return false;
    return provesLinear(St, L);
  }
  /// L with K times R times the mathematical result of N's operation added;
  /// false where a product has too many factors.
  static bool expand(Polynomial &L, const Monomial &R, const Numbered &N,
                     const Number &K) {
    const auto *XV = std::get_if<unsigned>(&N.X);
    const std::optional<Monomial> Y = R.times(Monomial(N.Y));
    if (!Y)
      return false;
    if (N.Kind == Arith::Mul) {
      const std::optional<Monomial> XY = XV ? Y->times(Monomial(*XV)) : Y;
      if (XY)
        L.add(*XY, XV ? K : K * number(std::get<llvm::APInt>(N.X)));
      return XY.has_value();
    }
    if (XV)
      L.add(*R.times(Monomial(*XV)), K);
    else if (const Number X = number(std::get<llvm::APInt>(N.X)); R.degree())
      L.add(R, K * X);
    else
      L.C += K * X;
    L.add(*Y, N.Kind == Arith::Add ? K : -K);
    return true;
  }
  /// V as a multiple of a product of variables: a product that does not wrap is
  /// its factors, also within another.
  Scaled flat(const State &St, unsigned V, LinearSearch &Search) const {
    if (auto It = Search.Flat.find(V); It != Search.Flat.end())
      return It->second;
    const unsigned N = numberedAs(St, Term(V));
    Scaled Is{Number(1), Monomial(N)};
    Search.Flat.try_emplace(V, Is);
    if (auto Op = NumberedOperands.find(N);
        Op != NumberedOperands.end() && Op->second.Kind == Arith::Mul)
      if (std::optional<Scaled> Of = factorsOf(St, Op->second, Search);
          Of && (Search.Exact.contains(N) || withinType(St, Op->second, *Of)))
        Is = *Of;
    Search.Flat.insert_or_assign(V, Is);
    return Is;
  }
  static std::optional<Scaled> times(const Scaled &X, const Scaled &Y) {
    const std::optional<Monomial> M = X.M.times(Y.M);
    return M ? std::optional(Scaled{X.K * Y.K, *M}) : std::nullopt;
  }
  /// The product N, where it does not wrap, as a multiple of variables.
  std::optional<Scaled> factorsOf(const State &St, const Numbered &N,
                                  LinearSearch &Search) const {
    const auto *K = std::get_if<llvm::APInt>(&N.X);
    return times(K ? Scaled{number(*K), {}}
                   : flat(St, std::get<unsigned>(N.X), Search),
                 flat(St, N.Y, Search));
  }
  /// The product N, which is Is where it does not wrap, does not wrap: by its
  /// factors' ranges, since St says so, or since it is at most a product that
  /// St says does not wrap and that has no greater value than N's type
  /// (Lean's monomial_fits). Factors that may be below 0 are in both, in a
  /// product that St says is not (Lean's signed_part_fits).
  bool withinType(const State &St, const Numbered &N, const Scaled &Is) const {
    if (productRange(St, N))
      return true;
    if (auto It = Numbers.find(numberKey(N.Kind, N.Type, N.X, N.Y));
        It != Numbers.end() && St.Fits.count(It->second))
      return true;
    const std::optional<Interval> Range = typeRange(Ctx, N.Type);
    if (!Range || Is.K <= 0 || St.Fits.empty())
      return false;
    Monomial Signed;
    for (unsigned V : Is.M.factors())
      if (!notNegative(St, V))
        Signed = *Signed.times(Monomial(V));
    if (Signed.degree() > 0) {
      const std::optional<Monomial> Whole = notNegativePart(St, Signed, Is.M);
      if (!Whole)
        return false;
      Signed = *Whole;
    }
    const Monomial Rest = *rest(Is.M, Signed);
    return llvm::any_of(St.Fits, [&](unsigned W) {
      const Numbered &Of = NumberedOperands.find(W)->second;
      const std::optional<Interval> Larger = typeRange(Ctx, Of.Type);
      std::optional<llvm::APInt> Most = hi(St, W);
      if (Of.Kind != Arith::Mul || !Larger)
        return false;
      if (!Most || Larger->Hi->slt(*Most))
        Most = *Larger->Hi;
      const std::optional<Scaled> Whole =
          Most->sle(*Range->Hi) ? stated(St, W) : std::nullopt;
      const std::optional<Monomial> Left =
          Whole ? rest(Whole->M, Signed) : std::nullopt;
      return Left && atMostProduct(St, Is.K, Rest, Whole->K, *Left);
    });
  }
  /// The factors of a numbered product that does not wrap and that St says is
  /// at least 0: those of M among them, and all of them in Of.
  std::optional<Monomial> notNegativePart(const State &St, const Monomial &M,
                                          const Monomial &Of) const {
    auto Over = ProductsOver.find(M.Of[0]);
    if (Over != ProductsOver.end())
      for (unsigned N : Over->second)
        if (notNegative(St, N))
          if (const std::optional<Scaled> Is = stated(St, N);
              Is && Is->K > 0 && rest(Is->M, M) && rest(Of, Is->M))
            return Is->M;
    return std::nullopt;
  }
  bool notNegative(const State &St, unsigned V) const {
    const std::optional<llvm::APInt> L = lo(St, V);
    return L && !L->isNegative();
  }
  /// The product W that St says does not wrap, with the factors in it that St
  /// says do not or whose ranges say so.
  std::optional<Scaled> stated(const State &St, unsigned W) const {
    auto Op = NumberedOperands.find(W);
    if (Op == NumberedOperands.end() || Op->second.Kind != Arith::Mul ||
        (!St.Fits.count(W) && !productRange(St, Op->second)))
      return std::nullopt;
    auto Factor = [&](unsigned V) {
      const unsigned N = numberedAs(St, Term(V));
      const std::optional<Scaled> Is = stated(St, N);
      return Is ? *Is : Scaled{Number(1), Monomial(N)};
    };
    const auto *K = std::get_if<llvm::APInt>(&Op->second.X);
    return times(K ? Scaled{number(*K), {}}
                   : Factor(std::get<unsigned>(Op->second.X)),
                 Factor(Op->second.Y));
  }
  /// K * X <= C * Y, for K > 0 and factors of X at least 0: each factor of X is
  /// at most one of Y of its own, or a product of several, and those left of Y
  /// are at least 1 (Lean's factor_by_product).
  bool atMostProduct(const State &St, const Number &K, const Monomial &X,
                     const Number &C, const Monomial &Y) const {
    if (X.degree() == 0) {
      Number Least = C;
      for (unsigned V : Y.factors()) {
        const std::optional<llvm::APInt> L = lo(St, V);
        if (!L || !L->isStrictlyPositive())
          return false;
        Least *= number(*L);
      }
      return K <= Least;
    }
    if (X.degree() > Y.degree())
      return false;
    const unsigned V = X.factors().front();
    if (Y.has(V))
      return atMostProduct(St, K, X.without(V), C, Y.without(V));
    const llvm::APInt None(ProofBits, 0);
    if (llvm::any_of(Y.factors(), [&](unsigned W) {
          return provesLE(St, Term(V), Term(W), None) &&
                 atMostProduct(St, K, X.without(V), C, Y.without(W));
        }))
      return true;
    return llvm::any_of(Y.factors(), [&](unsigned W) {
      auto Over = ProductsOver.find(W);
      return Over != ProductsOver.end() &&
             llvm::any_of(Over->second, [&](unsigned N) {
               const std::optional<FactBound> By = boundOf(St.Bounds, V, N);
               if (!By || llvm::APInt(*By).isStrictlyPositive())
                 return false;
               const std::optional<Scaled> Is = stated(St, N);
               const std::optional<Monomial> Left =
                   Is && Is->K > 0 ? rest(Y, Is->M) : std::nullopt;
               return Left &&
                      atMostProduct(St, K * Is->K, X.without(V), C, *Left);
             });
    });
  }
  /// The product N does not wrap in its type in St.
  bool productFits(const State &St, const Numbered &N) const {
    LinearSearch Search;
    return productFits(St, N, Search);
  }
  bool productFits(const State &St, const Numbered &N,
                   LinearSearch &Search) const {
    const std::optional<Scaled> Is = factorsOf(St, N, Search);
    return Is ? withinType(St, N, *Is) : productRange(St, N).has_value();
  }
  /// States in St that the product N of two variables at least 0 is at least
  /// their least values' product, where it does not wrap; false if St becomes
  /// contradictory.
  bool positive(State &St, unsigned N) {
    const Numbered &Of = NumberedOperands.find(N)->second;
    const std::optional<llvm::APInt> X = lo(St, std::get<unsigned>(Of.X)),
                                     Y = lo(St, Of.Y);
    if (!X || !Y || X->isNegative() || Y->isNegative() || !fitsFact(*X) ||
        !fitsFact(*Y) || !fitsFact(*X * *Y) || !productFits(St, Of))
      return true;
    return le(St, Term(llvm::APInt(ProofBits, 0)), Term(N), -(*X * *Y));
  }
  /// The sum N does not wrap in its type in St: St says so, or its type is
  /// unsigned and the sum is not below an operand (Lean's sum_fits), or it is
  /// signed and neither the sum nor one operand is below 0 (Lean's
  /// signed_sum_fits).
  bool sumFits(const State &St, const Numbered &N) const {
    const auto It = Numbers.find(numberKey(N.Kind, N.Type, N.X, N.Y));
    if (It == Numbers.end())
      return false;
    if (St.Fits.count(It->second))
      return true;
    const Term Sum(It->second), Y(N.Y);
    const llvm::APInt None(ProofBits, 0);
    if (N.Type->isSignedIntegerOrEnumerationType())
      return provesLE(St, Term(None), Sum, None) &&
             (provesLE(St, Term(None), N.X, None) ||
              provesLE(St, Term(None), Y, None));
    return provesLE(St, N.X, Sum, None) || provesLE(St, Y, Sum, None);
  }
  /// The sum or product V of two variables that a state says fits.
  bool stillFits(const State &St, unsigned V) const {
    const Numbered &N = NumberedOperands.find(V)->second;
    return N.Kind == Arith::Mul ? productFits(St, N) : sumFits(St, N);
  }
  /// N's operation does not wrap in its type in St, by two linear proofs
  /// that its mathematical result lies in the type's range.
  bool exact(const State &St, const Numbered &N, unsigned Left,
             LinearSearch &Search) const {
    if (N.Kind == Arith::Mul) {
      if (productFits(St, N, Search))
        return true;
      const std::optional<Scaled> Is = factorsOf(St, N, Search);
      if (std::holds_alternative<unsigned>(N.X) &&
          (!Is || llvm::none_of(Is->M.factors(), [&](unsigned V) {
            auto Op = NumberedOperands.find(V);
            return Op != NumberedOperands.end() &&
                   Op->second.Kind != Arith::Mul;
          })))
        return false;
    }
    if (N.Kind == Arith::Add && !St.Fits.empty())
      if (const auto It = Numbers.find(numberKey(N.Kind, N.Type, N.X, N.Y));
          It != Numbers.end() && St.Fits.count(It->second))
        return true;
    std::optional<Interval> Range = typeRange(Ctx, N.Type);
    if (!Range || !Range->Lo || !Range->Hi)
      return false;
    Polynomial Above, Below;
    if (!expand(Above, Monomial(), N, Number(1)) ||
        !expand(Below, Monomial(), N, Number(-1)))
      return false;
    Above.C -= number(*Range->Hi);
    Below.C += number(*Range->Lo);
    return searchLinear(St, Below, Left, Search) &&
           searchLinear(St, Above, Left, Search);
  }
  /// L with each product that does not wrap as its factors.
  Polynomial normal(const State &St, const Polynomial &L,
                    LinearSearch &Search) const {
    Polynomial R;
    R.C = L.C;
    for (const auto &[M, K] : L.T) {
      std::optional<Scaled> Is = Scaled{K, {}};
      for (unsigned V : M.factors())
        if (Is)
          Is = times(*Is, flat(St, V, Search));
      if (Is)
        R.add(Is->M, Is->K);
      else
        R.add(M, K);
    }
    return R;
  }
  /// The numbered products that do not wrap and have M among their factors, or
  /// that are a multiple of M alone (Whole).
  llvm::SmallVector<LinearSearch::Named, 2>
  productsOf(const State &St, const Monomial &M, bool Whole,
             LinearSearch &Search) const {
    auto Uses = [&](unsigned V) {
      auto Over = NumberedOver.find(V);
      return Over == NumberedOver.end()
                 ? llvm::ArrayRef<unsigned>()
                 : llvm::ArrayRef<unsigned>(Over->second);
    };
    llvm::SmallSetVector<unsigned, 4> From;
    From.insert(*llvm::min_element(M.factors(), [&](unsigned V, unsigned W) {
      return Uses(V).size() < Uses(W).size();
    }));
    llvm::SmallVector<LinearSearch::Named, 2> Out;
    for (unsigned I = 0; I < From.size(); ++I)
      for (unsigned N : Uses(From[I])) {
        const Numbered &Op = NumberedOperands.find(N)->second;
        if (Op.Kind != Arith::Mul || (Whole && M.degree() == 1 &&
                                      std::holds_alternative<unsigned>(Op.X)))
          continue;
        const Scaled Is = flat(St, N, Search);
        if (Is.M == Monomial(N) || (Whole && !rest(M, Is.M)))
          continue;
        if (From.insert(N) && Is.K > 0 && rest(Is.M, M) &&
            (!Whole || Is.M == M))
          Out.push_back({N, Is});
      }
    return Out;
  }
  const llvm::SmallVector<std::pair<uint64_t, Number>, 0> &
  ofSums(const State &St, LinearSearch &Search) const {
    if (!Search.OfSums) {
      Search.OfSums.emplace();
      for (const auto &[Key, D] : St.Bounds)
        if (NumberedOperands.count(factLeft(Key)) ||
            NumberedOperands.count(factRight(Key)))
          Search.OfSums->push_back({Key, Number(D)});
    }
    return *Search.OfSums;
  }
  /// The variables that are a multiple of M, each with how many times.
  llvm::SmallVector<std::pair<unsigned, Number>, 2>
  namesOf(const State &St, const Monomial &M, LinearSearch &Search) const {
    llvm::SmallVector<std::pair<unsigned, Number>, 2> Out;
    if (M.degree() == 1)
      Out.push_back({M.Of[0], Number(1)});
    for (const LinearSearch::Named &P : productsOf(St, M, true, Search))
      Out.push_back({P.N, P.Is.K});
    return Out;
  }
  /// M without the factors of Of, if it has them.
  static std::optional<Monomial> rest(Monomial M, const Monomial &Of) {
    for (unsigned V : Of.factors()) {
      if (!M.has(V))
        return std::nullopt;
      M = M.without(V);
    }
    return M;
  }
  /// What St says V is at most (Upper) or at least.
  std::optional<Number> endOf(const State &St, unsigned V, bool Upper) const {
    if (V == Zero)
      return Number(0);
    std::optional<Number> Out;
    if (!isName(V))
      if (const auto *I = std::get_if<Interval>(&Values[V - 1]))
        if (const std::optional<llvm::APInt> &End = Upper ? I->Hi : I->Lo)
          Out = number(*End);
    if (const std::optional<FactBound> C =
            Upper ? boundOf(St.Bounds, V, Zero) : boundOf(St.Bounds, Zero, V)) {
      const Number Fact = Upper ? Number(*C) : -Number(*C);
      if (!Out || (Upper ? Fact < *Out : Fact > *Out))
        Out = Fact;
    }
    return Out;
  }
  /// What St says M is at most (Upper) or at least: by one bound of each of its
  /// factors, of a multiple of it, or of a product of it and others that are at
  /// least 1 (Lean's part_of_product).
  std::optional<Number> endOf(const State &St, const Monomial &M, bool Upper,
                              LinearSearch &Search) const {
    if (M.degree() == 1 && !NumberedOver.count(M.Of[0]))
      return endOf(St, M.Of[0], Upper);
    if (auto It = Search.Ends.find({M, Upper}); It != Search.Ends.end())
      return It->second;
    std::optional<Number> Out;
    auto Put = [&](const Number &C) {
      if (!Out || (Upper ? C < *Out : C > *Out))
        Out = C;
    };
    for (const auto &[N, K] : namesOf(St, M, Search))
      if (const std::optional<Number> C = endOf(St, N, Upper))
        Put(Upper ? floorDiv(*C, K) : ceilDiv(*C, K));
    if (Upper && M.degree() > 1 && llvm::all_of(M.factors(), [&](unsigned V) {
          return notNegative(St, V);
        }))
      for (const LinearSearch::Named &P : productsOf(St, M, false, Search))
        if (P.Is.M != M && atMostProduct(St, Number(1), Monomial(), Number(1),
                                         *rest(P.Is.M, M)))
          if (const std::optional<Number> H = endOf(St, P.N, true))
            Put(floorDiv(*H, P.Is.K));
    if (M.degree() > 1) {
      std::optional<std::pair<Number, Number>> Ends(std::in_place, 1, 1);
      for (unsigned V : M.factors()) {
        const std::optional<Number> L = endOf(St, V, false),
                                    H = endOf(St, V, true);
        if (!L || !H) {
          Ends = std::nullopt;
          break;
        }
        Ends = std::minmax({Ends->first * *L, Ends->first * *H,
                            Ends->second * *L, Ends->second * *H});
      }
      if (Ends)
        Put(Upper ? Ends->second : Ends->first);
    }
    Search.Ends.insert({{M, Upper}, Out});
    return Out;
  }
  /// L <= 0 from constant bounds and from pairs of terms of opposite sign
  /// through a difference fact.
  bool closes(const State &St, const Polynomial &L,
              LinearSearch &Search) const {
    if (L.T.empty())
      return L.C <= 0;
    const auto &[X, A] = L.T[0];
    if (const std::optional<Number> M = endOf(St, X, A > 0, Search)) {
      Polynomial Rest = L;
      Rest.T.erase(Rest.T.begin());
      Rest.C += A * *M;
      if (closes(St, Rest, Search))
        return true;
    }
    for (unsigned J = 1; J < L.T.size(); ++J) {
      const auto &[Y, B] = L.T[J];
      if ((A < 0) == (B < 0))
        continue;
      for (const auto &[N, KN] : namesOf(St, X, Search))
        for (const auto &[M, KM] : namesOf(St, Y, Search)) {
          const std::optional<FactBound> D =
              A > 0 ? boundOf(St.Bounds, N, M) : boundOf(St.Bounds, M, N);
          if (!D)
            continue;
          const Number K = std::min(abs(A) / KN, abs(B) / KM);
          if (K == 0)
            continue;
          Polynomial P = L;
          P.C += K * Number(*D);
          P.add(X, A > 0 ? -K * KN : K * KN);
          P.add(Y, B > 0 ? -K * KM : K * KM);
          if (closes(St, P, Search))
            return true;
        }
    }
    return false;
  }
  /// L <= 0 in St: by constant bounds and pairs, else with one more of
  /// LinearBudget's steps spent, a numbered term that does not wrap expanded
  /// into its operands, a factor of a product replaced through a bound, or a
  /// term replaced by a numbered term through a bound, an upper bound for a
  /// positive coefficient and a lower bound for a negative one; the step limit
  /// grows from 1 to LinearBudget.
  bool provesLinear(const State &St, const Linear &L) const {
    if (!L.bounded())
      return false;
    const unsigned Fuel = Recording ? LinearFuel : UnsettledFuel;
    LinearSearch Search;
    Search.Fuel = Fuel;
    Polynomial P;
    P.C = number(L.C);
    for (const auto &[V, K] : L.T)
      P.add(Monomial(V), number(K));
    if (closes(St, P, Search))
      return true;
    std::optional<llvm::hash_code> Asked;
    if (deepens(St, L, P, Search, Asked))
      return true;
    if (Asked && FailedLinear.count(*Asked))
      return false;
    if (Search.Fuel == 0 && Search.UsedBalanced) {
      LinearSearch Without;
      Without.Fuel = Fuel;
      Without.Balances = false;
      if (deepens(St, L, P, Without, Asked))
        return true;
    }
    if (Asked)
      FailedLinear.insert(*Asked);
    return false;
  }
  /// provesLinear's search for P, which is L, with a step limit that grows from
  /// 1 to Steps; Asked is set once the search is worth looking up.
  bool deepens(const State &St, const Linear &L, const Polynomial &P,
               LinearSearch &Search,
               std::optional<llvm::hash_code> &Asked) const {
    const unsigned Full = Search.Fuel;
    for (unsigned Left = 1; Left <= Steps && Search.Fuel; ++Left) {
      if (!Asked && Full - Search.Fuel >= RepeatedFuel) {
        Asked = askedOf(St, L);
        if (FailedLinear.count(*Asked))
          return false;
      }
      Search.Cut = false;
      if (searchLinear(St, P, Left, Search))
        return true;
      if (!Search.Cut)
        break;
    }
    return false;
  }
  /// What a search for L <= 0 in St starts from: the terms with their
  /// intervals, the facts, and the number of numbered terms.
  llvm::hash_code askedOf(const State &St, const Linear &L) const {
    uint64_t Facts = 0;
    for (const auto &[Key, D] : St.Bounds)
      Facts += llvm::hash_combine(Key, llvm::APInt(D));
    llvm::hash_code Of =
        llvm::hash_combine(Facts, L.C, NumberedOperands.size(), Steps);
    Of = llvm::hash_combine(
        Of, llvm::hash_combine_range(St.Fits.begin(), St.Fits.end()));
    for (const auto &[V, K] : L.T)
      Of = llvm::hash_combine(Of, V, K, lo(St, V), hi(St, V));
    return Of;
  }
  /// The products that do not wrap and that a fact of St bounds V by, from
  /// above (Upper) or from below.
  llvm::ArrayRef<LinearSearch::Named> boundsOf(const State &St, unsigned V,
                                               bool Upper,
                                               LinearSearch &Search) const {
    auto [It, New] = Search.Bounds.try_emplace({V, Upper});
    if (!New)
      return *It->second;
    auto Out = std::make_unique<llvm::SmallVector<LinearSearch::Named, 2>>();
    for (const auto &[Key, By] : ofSums(St, Search)) {
      const unsigned N = Upper ? factRight(Key) : factLeft(Key);
      if ((Upper ? factLeft(Key) : factRight(Key)) != V || N == Zero)
        continue;
      const Scaled Is = flat(St, N, Search);
      if (Is.K > 0 && !(Is.M == Monomial(N)))
        Out->push_back({N, Is});
    }
    return *(Search.Bounds[{V, Upper}] = std::move(Out));
  }
  /// L <= 0 with K times M replaced through a bound of its factor V, where the
  /// product of the others is at least 0: by a product that L has with the
  /// other sign, by one a bound says more of, or by the others times a constant
  /// (Lean's row_step).
  bool searchRows(const State &St, const Polynomial &L, const Monomial &M,
                  const Number &K, unsigned V, unsigned Left,
                  LinearSearch &Search) const {
    const Monomial R = M.without(V);
    if (!llvm::all_of(R.factors(),
                      [&](unsigned W) { return notNegative(St, W); })) {
      const std::optional<Number> Least = endOf(St, R, false, Search);
      if (!Least || *Least < 0)
        return false;
    }
    const bool Upper = K > 0;
    auto With = [&](unsigned W, const Number &By) {
      Polynomial Next = L;
      Next.add(M, -K);
      if (W != Zero)
        Next.add(*R.times(Monomial(W)), K);
      Next.add(R, abs(K) * By);
      return searchLinear(St, Next, Left, Search);
    };
    auto Bound = [&](unsigned W) {
      return Upper ? boundOf(St.Bounds, V, W) : boundOf(St.Bounds, W, V);
    };
    bool Paired = false;
    for (const auto &[Of, B] : L.T)
      if (const std::optional<Monomial> W = rest(Of, R);
          W && W->degree() == 1 && Of != M && (B < 0) != (K < 0))
        if (const std::optional<FactBound> By = Bound(W->Of[0])) {
          Paired = true;
          if (With(W->Of[0], Number(*By)))
            return true;
        }
    if (!Paired) {
      struct Other {
        unsigned W;
        Number By, End;
      };
      llvm::SmallVector<Other, 4> Best;
      auto NoWorse = [&](const Other &A, const Other &B) {
        return A.By <= B.By && (Upper ? A.End <= B.End : A.End >= B.End);
      };
      auto Put = [&](unsigned W, const Number &Times, const Monomial &To) {
        const std::optional<FactBound> By = Bound(W);
        const std::optional<Number> End =
            By ? endOf(St, To, Upper, Search) : std::nullopt;
        if (!End || (!Upper && *End <= 0))
          return;
        const Other Is{W, Number(*By), Times * *End};
        if (llvm::any_of(Best, [&](const Other &A) { return NoWorse(A, Is); }))
          return;
        llvm::erase_if(Best, [&](const Other &A) { return NoWorse(Is, A); });
        Best.push_back(Is);
      };
      for (const LinearSearch::Named &P : productsOf(St, R, false, Search))
        for (unsigned W : P.Is.M.factors())
          if (const std::optional<Monomial> To = R.times(Monomial(W));
              W != V && To && rest(P.Is.M, *To))
            Put(W, Number(1), *To);
      for (const LinearSearch::Named &P : boundsOf(St, V, Upper, Search))
        if (const std::optional<Monomial> To = R.times(P.Is.M))
          Put(P.N, P.Is.K, *To);
      for (const Other &A : Best)
        if (With(A.W, A.By))
          return true;
    }
    if (const std::optional<Number> Least = endOf(St, V, false);
        !Upper && Least && *Least > 0)
      return With(Zero, -*Least);
    if (const std::optional<Number> Most = endOf(St, V, true);
        Upper && Most && llvm::any_of(L.T, [&](const auto &Of) {
          return Of.first == R && Of.second < 0;
        }))
      return With(Zero, *Most);
    return false;
  }
  /// L <= 0 at every value its terms have in St.
  bool holdsByRanges(const State &St, const Polynomial &L,
                     LinearSearch &Search) const {
    Number Most = L.C;
    for (const auto &[M, K] : L.T) {
      const std::optional<Number> End = endOf(St, M, K > 0, Search);
      if (!End)
        return false;
      Most += K * *End;
    }
    return Most <= 0;
  }
  /// L > 0 at every value its terms have in St.
  bool isPositive(const State &St, const Polynomial &L,
                  LinearSearch &Search) const {
    Number Least = L.C;
    for (const auto &[M, K] : L.T) {
      const std::optional<Number> End = endOf(St, M, K < 0, Search);
      if (!End)
        return false;
      Least += K * *End;
    }
    return Least > 0;
  }
  /// Whether L has a factor that is the source of the shifted V, shifted from
  /// the same one, or an operand of the difference V is shifted from: V
  /// expanded may then cancel.
  bool meetsSource(const State &St, const Polynomial &L, unsigned V) const {
    const unsigned Source = Shifted[V - 1]->Source;
    const unsigned Name = numberedAs(St, Term(Source));
    unsigned Root = Source;
    while (Root != Zero && !isName(Root) && Shifted[Root - 1])
      Root = Shifted[Root - 1]->Source;
    const auto It = NumberedOperands.find(numberedAs(St, Term(Root)));
    const Numbered *Less =
        It != NumberedOperands.end() && It->second.Kind == Arith::Sub
            ? &It->second
            : nullptr;
    return llvm::any_of(L.T, [&](const auto &Of) {
      return llvm::any_of(Of.first.factors(), [&](unsigned W) {
        return W != V && W != Zero &&
               (W == Source || W == Name ||
                (Less && (Less->X == Term(W) || Less->Y == W)) ||
                (!isName(W) && Shifted[W - 1] &&
                 Shifted[W - 1]->Source == Source));
      });
    });
  }
  /// One pass of provesLinear's search, with Left steps left.
  bool searchLinear(const State &St, const Polynomial &Asked, unsigned Left,
                    LinearSearch &Search) const {
    if (Search.Fuel == 0) {
      Search.Cut = true;
      return false;
    }
    --Search.Fuel;
    const Polynomial L = normal(St, Asked, Search);
    if (llvm::count_if(L.T,
                       [](const auto &T) { return T.first.degree() > 1; }) >
            MostProducts ||
        isPositive(St, L, Search))
      return false;
    if (Left == 0) {
      if (closes(St, L, Search))
        return true;
      Search.Cut = true;
      return false;
    }
    Polynomial Form = L;
    llvm::sort(Form.T,
               [](const auto &A, const auto &B) { return A.first < B.first; });
    if (auto It = Search.Failed.find(Form); It == Search.Failed.end()) {
      if (closes(St, L, Search))
        return true;
    } else if (It->second >= Left) {
      Search.Cut |= It->second <= LinearBudget;
      return false;
    }
    const bool CutBefore = std::exchange(Search.Cut, false);
    for (const auto &[M, K] : L.T) {
      unsigned Last = Zero;
      for (unsigned V : M.factors()) {
        if (V == std::exchange(Last, V))
          continue;
        if (auto It = NumberedOperands.find(V);
            It != NumberedOperands.end() &&
            (Search.Exact.contains(V) ||
             exact(St, It->second, Left - 1, Search))) {
          if (Search.Exact.insert(V).second && It->second.Kind == Arith::Mul)
            Search.Flat.clear();
          Polynomial R = L;
          bool Whole = true;
          for (const auto &[Of, By] : L.T)
            if (Whole && Of.has(V)) {
              R.add(Of, -By);
              Whole = expand(R, Of.without(V), It->second, By);
            }
          if (Whole && searchLinear(St, R, Left - 1, Search))
            return true;
        }
        if (M.degree() > 1 && !isName(V) && Shifted[V - 1] && current(St, V) &&
            meetsSource(St, L, V) && keepsRange(St, *Shifted[V - 1])) {
          const Shift &Sh = *Shifted[V - 1];
          const Numbered Sum{Arith::Add, Ctx.getPointerDiffType(), Term(Sh.K),
                             Sh.Source};
          Polynomial R = L;
          bool Whole = true;
          for (const auto &[Of, By] : L.T)
            if (Whole && Of.has(V)) {
              R.add(Of, -By);
              Whole = expand(R, Of.without(V), Sum, By);
            }
          if (Whole && searchLinear(St, R, Left - 1, Search))
            return true;
        }
        if (M.degree() > 1 && searchRows(St, L, M, K, V, Left - 1, Search))
          return true;
      }
      if (M.degree() == 1) {
        const unsigned V = M.Of[0];
        if (!isName(V) && Shifted[V - 1] && current(St, V) &&
            (exactProduct(St, Term(Shifted[V - 1]->Source)) ||
             !provesLE(St, Term(V), Term(Shifted[V - 1]->Source),
                       Shifted[V - 1]->K)) &&
            keepsRange(St, *Shifted[V - 1])) {
          Polynomial R = L;
          R.add(M, -K);
          R.add(Monomial(Shifted[V - 1]->Source), K);
          R.C += K * number(Shifted[V - 1]->K);
          if (searchLinear(St, R, Left - 1, Search))
            return true;
        }
        if (auto Of = Balanced.find(V); Search.Balances && Of != Balanced.end())
          for (unsigned T : Of->second) {
            Search.UsedBalanced = true;
            const Numbered &Sum = NumberedOperands.find(T)->second;
            const Numbered Back{
                Sum.Kind == Arith::Add ? Arith::Sub : Arith::Add, Sum.Type,
                Term(T), Sum.Y == V ? std::get<unsigned>(Sum.X) : Sum.Y};
            if (L.has(Monomial(T)) || !exact(St, Back, Left - 1, Search))
              continue;
            Polynomial R = L;
            R.add(Monomial(T), K);
            if (expand(R, Monomial(), Sum, -K) &&
                searchLinear(St, R, Left - 1, Search))
              return true;
          }
        if (const Product *P = exactProduct(St, Term(V))) {
          Polynomial R = L;
          R.add(M, -K);
          if (const auto *F = std::get_if<unsigned>(&P->Factor))
            R.add(Monomial(*F), K * number(P->K));
          else
            R.C += K * number(P->K) * number(std::get<llvm::APInt>(P->Factor));
          if (searchLinear(St, R, Left - 1, Search))
            return true;
        }
      }
      const bool Upper = K > 0;
      for (const auto &[V, Times] : namesOf(St, M, Search)) {
        if (K % Times != 0)
          continue;
        const Number By = K / Times;
        for (const auto &[Key, D] : ofSums(St, Search)) {
          const unsigned W = Upper ? factRight(Key) : factLeft(Key);
          if ((Upper ? factLeft(Key) : factRight(Key)) != V ||
              !NumberedOperands.count(W) || L.has(Monomial(W)) ||
              llvm::is_contained(reached(W), V) ||
              (M.degree() > 1 && flat(St, W, Search).M == M))
            continue;
          Polynomial R = L;
          R.C += abs(By) * D;
          R.add(M, -K);
          R.add(Monomial(W), By);
          if (searchLinear(St, R, Left - 1, Search))
            return true;
        }
      }
      if (M.degree() == 1 &&
          searchMultiples(St, L, M.Of[0], K, Left - 1, Search))
        return true;
    }
    if (searchSaid(St, L, Left < SaidSteps ? 0 : Left - SaidSteps, Search))
      return true;
    unsigned &Most = Search.Failed[std::move(Form)];
    Most = std::max(Most, Search.Cut ? Left : LinearBudget + 1);
    Search.Cut |= CutBefore;
    return false;
  }
  /// The multiples of one variable that a sum bounds from above (Upper) or
  /// from below.
  const llvm::SmallVector<LinearSearch::Multiple, 0> &
  multiplesOf(const State &St, bool Upper, LinearSearch &Search) const {
    auto &Out = Search.Multiples[Upper];
    if (!Out) {
      Out.emplace();
      for (const auto &[Key, D] : ofSums(St, Search)) {
        const unsigned N = Upper ? factLeft(Key) : factRight(Key),
                       Sum = Upper ? factRight(Key) : factLeft(Key);
        auto Of = NumberedOperands.find(N);
        if (Of == NumberedOperands.end() || Of->second.Kind != Arith::Mul ||
            !NumberedOperands.count(Sum))
          continue;
        const Scaled Is = flat(St, N, Search);
        if (Is.M.degree() == 1 && Is.M.Of[0] != N && Is.K > 0)
          Out->push_back({Is.M.Of[0], Sum, Is.K, D});
      }
    }
    return *Out;
  }
  /// The operation of a condition that V is the result of, if any.
  const Numbered *mathematical(unsigned V) const {
    auto Of = NumberedOperands.find(V);
    return Of != NumberedOperands.end() &&
                   Ctx.hasSameType(Of->second.Type, Ctx.Int128Ty)
               ? &Of->second
               : nullptr;
  }
  /// The greatest distance from 0 that T can have in St.
  std::optional<Number> sizeIn(const State &St, const Term &T) const {
    const auto *V = std::get_if<unsigned>(&T);
    if (!V)
      return abs(number(std::get<llvm::APInt>(T)));
    const std::optional<Number> Lo = endOf(St, *V, false),
                                Hi = endOf(St, *V, true);
    return Lo && Hi ? std::optional(std::max(abs(*Lo), abs(*Hi)))
                    : std::nullopt;
  }
  /// What St's conditions with a sum of several values say, with each value of
  /// the sums on its own, by its oldest name. One that the ranges of the values
  /// or another condition say already is left out.
  const llvm::SmallVector<Polynomial, 0> &saidOf(const State &St,
                                                 LinearSearch &Search) const {
    if (Search.Said)
      return *Search.Said;
    Search.Said.emplace();
    const Number Most =
        number(llvm::APInt::getSignedMaxValue(128).sext(ProofBits));
    std::map<unsigned, std::optional<Number>> Sizes;
    std::function<std::optional<Number>(unsigned)> Size =
        [&](unsigned V) -> std::optional<Number> {
      if (auto It = Sizes.find(V); It != Sizes.end())
        return It->second;
      std::optional<Number> Is;
      if (const Numbered *Of = mathematical(V)) {
        const auto *XV = std::get_if<unsigned>(&Of->X);
        const std::optional<Number> X =
            XV ? Size(*XV) : abs(number(std::get<llvm::APInt>(Of->X)));
        const std::optional<Number> Y = Size(Of->Y);
        if (X && Y)
          Is = Of->Kind == Arith::Mul ? *X * *Y : *X + *Y;
        if (Is && *Is > Most)
          Is = std::nullopt;
      } else {
        Is = sizeIn(St, Term(V));
      }
      return Sizes[V] = Is;
    };
    auto Expand = [&](Polynomial &P) {
      for (unsigned Steps = 0; Steps < MostSaid; ++Steps) {
        const auto *At = llvm::find_if(P.T, [&](const auto &MK) {
          return MK.first.degree() == 1 && mathematical(MK.first.Of[0]);
        });
        if (At == P.T.end())
          return true;
        const auto [M, K] = *At;
        P.add(M, -K);
        if (!Size(M.Of[0]) || !expand(P, Monomial(), *mathematical(M.Of[0]), K))
          return false;
      }
      return false;
    };
    for (const auto &[Key, D] : St.Bounds) {
      const unsigned X = factLeft(Key), Y = factRight(Key);
      if (Y == Zero || X <= Y)
        continue;
      const std::optional<FactBound> Back = boundOf(St.Bounds, Y, X);
      if (Back && llvm::APInt(D).isZero() && llvm::APInt(*Back).isZero()) {
        auto [It, New] = Search.Same.try_emplace(X, Y);
        It->second = std::min(It->second, Y);
      }
    }
    std::map<decltype(Polynomial::T), Number> Strongest;
    for (const auto &[Key, D] : ofSums(St, Search)) {
      const unsigned X = factLeft(Key), Y = factRight(Key);
      if (!mathematical(X) && !mathematical(Y))
        continue;
      Polynomial P;
      P.C = -D;
      if (X != Zero)
        P.add(Monomial(X), Number(1));
      if (Y != Zero)
        P.add(Monomial(Y), Number(-1));
      if (!Expand(P))
        continue;
      Polynomial Of;
      for (const auto &[M, K] : P.T)
        Of.add(Search.oldest(M), K);
      if (Of.T.size() < 2)
        continue;
      llvm::sort(Of.T);
      auto [It, New] = Strongest.try_emplace(std::move(Of.T), P.C);
      It->second = std::max(It->second, P.C);
    }
    for (const auto &[T, C] : Strongest) {
      Polynomial P;
      P.T = T;
      P.C = C;
      if (!holdsByRanges(St, P, Search))
        Search.Said->push_back(std::move(P));
    }
    return *Search.Said;
  }
  /// V, or the value it is constant steps from.
  unsigned unshifted(unsigned V) const {
    while (V != Zero && !isName(V) && Shifted[V - 1])
      V = Shifted[V - 1]->Source;
    return V;
  }
  /// L less a multiple of what a condition says is at most 0 (Lean's
  /// use_condition): one, or as many as rid L of a value of both, or make it
  /// meet the value it is a constant step from.
  bool searchSaid(const State &St, const Polynomial &L, unsigned Left,
                  LinearSearch &Search) const {
    for (const Polynomial &Of : saidOf(St, Search)) {
      llvm::SmallVector<Number, 2> Tried;
      for (const auto &[M, K] : L.T)
        for (const auto &[N, By] : Of.T) {
          if (Search.oldest(M) != N &&
              (M.degree() != 1 || N.degree() != 1 ||
               unshifted(M.Of[0]) != unshifted(N.Of[0])))
            continue;
          if ((K < 0) != (By < 0) || K % By != 0)
            continue;
          for (const Number &Times : {K / By, Number(1)}) {
            if (llvm::is_contained(Tried, Times))
              continue;
            Tried.push_back(Times);
            Polynomial R = L;
            R.C -= Times * Of.C;
            for (const auto &[V, Each] : Of.T) {
              const auto *As = llvm::find_if(L.T, [&, V = V](const auto &Has) {
                return Search.oldest(Has.first) == V;
              });
              R.add(As == L.T.end() ? V : As->first, -Times * Each);
            }
            if (searchLinear(St, R, Left, Search))
              return true;
          }
        }
    }
    return false;
  }
  /// The term K * V of L is bounded by a sum: V by a variable W, and a multiple
  /// of W by the sum (Lean's bound_by_multiple).
  bool searchMultiples(const State &St, const Polynomial &L, unsigned V,
                       const Number &K, unsigned Left,
                       LinearSearch &Search) const {
    const bool Upper = K > 0;
    for (const LinearSearch::Multiple &Of : multiplesOf(St, Upper, Search)) {
      if (Of.W == V || L.has(Monomial(Of.Sum)) || K % Of.K != 0)
        continue;
      const std::optional<FactBound> By =
          Upper ? boundOf(St.Bounds, V, Of.W) : boundOf(St.Bounds, Of.W, V);
      if (!By)
        continue;
      Polynomial R = L;
      R.add(Monomial(V), -K);
      R.add(Monomial(Of.Sum), K / Of.K);
      R.C += abs(K) * Number(*By) + abs(K / Of.K) * Of.By;
      if (searchLinear(St, R, Left, Search))
        return true;
    }
    return false;
  }
  /// Sh's sum does not wrap in its type in St, by intervals.
  bool keepsRange(const State &St, const Shift &Sh) const {
    std::optional<Interval> Range = typeRange(Ctx, Sh.Type);
    std::optional<llvm::APInt> L = lo(St, Sh.Source), H = hi(St, Sh.Source);
    return Range && L && H && (*L + Sh.K).sge(*Range->Lo) &&
           (*H + Sh.K).sle(*Range->Hi);
  }
  /// The product a register names, or the value it converts names where the
  /// conversion kept it, and neither the product nor its factor's values in St
  /// let it wrap in its type.
  const Product *exactProduct(const State &St, const Term &T) const {
    const auto *V = std::get_if<unsigned>(&T);
    if (!V || *V == Zero || isName(*V) || !current(St, *V))
      return nullptr;
    if (const std::optional<Term> &From = Converted[*V - 1];
        From && !Products[*V - 1]) {
      const llvm::APInt None(ProofBits, 0);
      return provesLE(St, T, *From, None) && provesLE(St, *From, T, None)
                 ? exactProduct(St, *From)
                 : nullptr;
    }
    if (!Products[*V - 1])
      return nullptr;
    const Product &P = *Products[*V - 1];
    std::optional<Interval> Range = typeRange(Ctx, P.Type);
    Value FV = valueOf(St, P.Factor);
    const auto *F = std::get_if<Interval>(&FV);
    if (!Range || !F || !F->Lo || !F->Hi)
      return nullptr;
    bool LoOverflow = false, HiOverflow = false;
    llvm::APInt Lo = F->Lo->smul_ov(P.K, LoOverflow);
    llvm::APInt Hi = F->Hi->smul_ov(P.K, HiOverflow);
    if (LoOverflow || HiOverflow || Lo.slt(*Range->Lo) || Hi.sgt(*Range->Hi))
      return nullptr;
    return &P;
  }
  /// X - Y <= C, also through P1's `mul` rule: k*x - k*y <= C follows from
  /// x - y <= C / k rounded down, and c - k*y <= C from 0 - y <= (C - c) / k
  /// rounded down, where no product wraps; a product by 1 that does not wrap
  /// is its factor (BoundsCoreMul.lean).
  bool provesScaledLE(const State &St, const Term &X, const Term &Y,
                      const llvm::APInt &C) const {
    if (provesLE(St, X, Y, C))
      return true;
    for (bool Left : {true, false}) {
      const Product *Unit = exactProduct(St, Left ? X : Y);
      if (Unit && Unit->K.isOne())
        return Left ? provesScaledLE(St, Unit->Factor, Y, C)
                    : provesScaledLE(St, X, Unit->Factor, C);
    }
    const Product *PY = exactProduct(St, Y);
    if (!PY)
      return false;
    if (const auto *KX = std::get_if<llvm::APInt>(&X))
      return provesLE(St, llvm::APInt(ProofBits, 0), PY->Factor,
                      llvm::APIntOps::RoundingSDiv(
                          C - *KX, PY->K, llvm::APInt::Rounding::DOWN));
    const Product *PX = exactProduct(St, X);
    return PX && PX->K == PY->K &&
           provesLE(St, PX->Factor, PY->Factor,
                    llvm::APIntOps::RoundingSDiv(C, PY->K,
                                                 llvm::APInt::Rounding::DOWN));
  }
  /// P points to the start of an object, and has at least as many bytes as
  /// those a call wrote a 0 in, with the call's result here one that says so.
  bool terminatedByCall(const State &St, const Operand &P) const {
    const std::optional<Term> T = term(P);
    const std::optional<Position> At = T ? positionOf(St, *T) : std::nullopt;
    if (!At || !atStart(At->Bounds))
      return false;
    const std::optional<Measured> Size =
        measured(St, At->Bounds, Measure::Size, llvm::APInt(ProofBits, 1));
    return Size && llvm::any_of(St.CallZeros, [&](const auto &Z) {
             return Z.first.Origin == At->Origin && wrote(St, Z.first) &&
                    provesAtMost(St, Z.second, Size->Base, Size->Shift);
           });
  }
  /// St shows that the result Z names says a call wrote the 0.
  bool wrote(const State &St, const ZeroUnless &Z) const {
    const llvm::APInt None(ProofBits, 0), One(ProofBits, 1);
    return (Z.Kind == Cmp::Eq && St.NotZero.count(Z.Result)) ||
           provesLE(St, None, Term(Z.Result),
                    Z.Kind == Cmp::Eq ? None - One : None);
  }
  /// A check or an assume showed that Pointer is null or has Bytes bytes.
  bool holdsSized(const Operand &Pointer, const Term &Bytes) const {
    const std::optional<Term> P = term(Pointer);
    const auto *V = P ? std::get_if<unsigned>(&*P) : nullptr;
    const auto Held = V ? S->SizedBy.find(*V) : S->SizedBy.end();
    return Held != S->SizedBy.end() && Held->second == Bytes;
  }
  bool doesNotWrap(const NoWrap &C) const {
    const std::optional<Term> X = term(C.LHS), Y = term(C.RHS);
    const std::optional<Interval> Range = typeRange(Ctx, C.Type);
    if (!X || !Y || !Range)
      return false;
    const auto *XV = std::get_if<unsigned>(&*X),
               *YV = std::get_if<unsigned>(&*Y);
    Linear Sum;
    if (C.Kind == Arith::Add) {
      if (XV && YV &&
          sumFits(*S, Numbered{Arith::Add, C.Type, Term(numberedAs(*X)),
                               numberedAs(*Y)}))
        return true;
      Sum.add(*X, llvm::APInt(ProofBits, 1));
      Sum.add(*Y, llvm::APInt(ProofBits, 1));
    } else if (XV && YV) {
      LinearSearch Search;
      return exact(
          *S,
          Numbered{Arith::Mul, C.Type, Term(numberedAs(*X)), numberedAs(*Y)},
          Steps, Search);
    } else {
      const llvm::APInt &K = std::get<llvm::APInt>(XV ? *Y : *X);
      if (!fitsFact(K))
        return false;
      Sum.add(XV ? *X : *Y, K);
    }
    Linear Above = Sum, Below;
    Above.C -= *Range->Hi;
    for (const auto &[V, K] : Sum.T)
      Below.add(V, -K);
    Below.C = *Range->Lo - Sum.C;
    return provesLinear(*S, Below) && provesLinear(*S, Above);
  }
  bool proves(const Cond &C) const {
    if (const InBounds *B = boundsOrNull(C)) {
      Value P = value(B->Pointer);
      std::optional<Term> N = term(B->Size);
      if (!N || !S)
        return false;
      if (const auto *Null = std::get_if<Interval>(&P))
        return Null->Lo && Null->Hi && Null->Lo->isZero() &&
               Null->Hi->isZero() &&
               std::holds_alternative<Interval>(valueOf(*S, *N));
      const auto *M = std::get_if<MaybeNull>(&P);
      if (M && !M->nullOrInBounds())
        return false;
      const auto *Ptr = M ? &M->Bounds : std::get_if<PointerValue>(&P);
      return Ptr && (holdsSized(B->Pointer, *N) || within(*S, *Ptr, *N));
    }
    if (const auto *B = std::get_if<NotBelow>(&C)) {
      Value P = value(B->Pointer);
      if (const auto *Null = std::get_if<Interval>(&P))
        return Null->Lo && Null->Hi && Null->Lo->isZero() && Null->Hi->isZero();
      const auto *M = std::get_if<MaybeNull>(&P);
      const auto *Ptr = M ? &M->Bounds : std::get_if<PointerValue>(&P);
      if (!Ptr || (M && !M->nullOrInBounds()))
        return false;
      return S && lands(*Ptr);
    }
    if (const auto *R = std::get_if<HasRoom>(&C)) {
      Value P = value(R->Pointer);
      const auto *Null = std::get_if<Interval>(&P);
      if (!Null)
        return proves(InBounds{R->Pointer, R->Size});
      const llvm::APSInt None = Ctx.MakeIntValue(0, Ctx.getSizeType());
      return Null->Lo && Null->Hi && Null->Lo->isZero() && Null->Hi->isZero() &&
             proves(Compare{Cmp::Eq, Ctx.getSizeType(), R->Size, None});
    }
    if (const auto *B = std::get_if<InBounds>(&C)) {
      Value P = value(B->Pointer);
      const auto *Ptr = std::get_if<PointerValue>(&P);
      const std::optional<Term> N = term(B->Size), At = term(B->Pointer);
      if (!Ptr || !N || !At || !S)
        return false;
      const auto *V = std::get_if<unsigned>(&*At);
      return (V && S->NotZero.count(*V) && holdsSized(B->Pointer, *N)) ||
             within(*S, *Ptr, *N);
    }
    if (const auto *G = std::get_if<When>(&C)) {
      Compare Off = std::holds_alternative<NonNull>(G->Test)
                        ? Compare{Cmp::Ne, Ctx.VoidPtrTy,
                                  std::get<NonNull>(G->Test).Pointer,
                                  Ctx.MakeIntValue(0, Ctx.getSizeType())}
                        : std::get<Compare>(G->Test);
      Off.Kind = negation(Off.Kind);
      return proves(Off) ||
             std::visit([&](const auto &Then) { return proves(Then); },
                        G->Then);
    }
    if (const auto *Two = std::get_if<Apart>(&C))
      return S && pointApart(Two->P, Two->Q);
    if (const auto *Sum = std::get_if<NoWrap>(&C))
      return S && doesNotWrap(*Sum);
    if (const auto *T = std::get_if<Terminated>(&C))
      return S && (!T->Before || startsBefore(*T->Before)) &&
             (terminatedByCall(*S, T->Pointer) || endsAtHeldZero(T->Pointer) ||
              endsAtZero(T->Pointer));
    if (const auto *All = std::get_if<Segment>(&C)) {
      const std::optional<SegmentFact> G = S ? segmentFact(*All) : std::nullopt;
      return G && provesSegment(*S, *G);
    }
    const Compare &Cm = std::get<Compare>(C);
    std::optional<Term> X = term(Cm.LHS), Y = term(Cm.RHS);
    if (!X || !Y || !S)
      return false;
    llvm::APInt Zero0(ProofBits, 0), MinusOne = -llvm::APInt(ProofBits, 1);
    llvm::APInt By = Zero0;
    if (std::optional<unsigned> V = nullTested(*X, *Y); V && Cm.Kind == Cmp::Ne)
      for (; V; V = convertedNotZero(*S, *V))
        if (S->NotZero.count(*V))
          return true;
    Value LV = valueOf(*S, *X), RV = valueOf(*S, *Y);
    if (!std::holds_alternative<Interval>(LV) ||
        !std::holds_alternative<Interval>(RV)) {
      if (!Cm.Type->isPointerType())
        return false;
      std::optional<Compared> Of = compared(Cm.Kind, Cm.Type, *X, *Y);
      if (!Of)
        return false;
      X = Of->X;
      Y = Of->Y;
      By = Of->By;
    }
    auto LE = [&](const Term &A, const Term &B, const llvm::APInt &C) {
      if (provesLE(*S, A, B, C))
        return true;
      Linear L;
      L.add(A, llvm::APInt(ProofBits, 1));
      L.add(B, MinusOne);
      L.C -= C;
      return provesLinear(*S, L);
    };
    switch (Cm.Kind) {
    case Cmp::Lt:
      return LE(*X, *Y, By + MinusOne);
    case Cmp::Le:
      return LE(*X, *Y, By);
    case Cmp::Gt:
      return LE(*Y, *X, MinusOne - By);
    case Cmp::Ge:
      return LE(*Y, *X, -By);
    case Cmp::Eq:
      return LE(*X, *Y, By) && LE(*Y, *X, -By);
    case Cmp::Ne:
      return LE(*X, *Y, By + MinusOne) || LE(*Y, *X, MinusOne - By);
    }
    llvm_unreachable("every comparison is handled");
  }

  /// Whether the state at the end of one edge implies the state of the block
  /// it enters, whose names stand for what this edge gives them. The proof of a
  /// function is these and the blocks' own steps: what join, widenAt and
  /// fixpoint did to find the states does not matter where each edge holds.
  class Edge {
    Prover &Of;
    const unsigned B;
    const State &From;
    llvm::DenseMap<unsigned, std::optional<Linear>> Given;
    llvm::DenseMap<unsigned, unsigned> Origins;

    static Linear linear(const Term &T) {
      Linear L;
      L.add(T, llvm::APInt(ProofBits, 1));
      return L;
    }
    static void addTo(Linear &L, const Linear &M, const llvm::APInt &K) {
      for (const auto &[V, By] : M.T)
        L.add(V, By * K);
      L.C += M.C * K;
    }
    static Linear linear(const Measured &M) {
      Linear L = linear(M.Base);
      L.C += M.Shift;
      return L;
    }
    static std::optional<Measured> asMeasured(const Linear &L) {
      if (L.T.empty())
        return Measured{L.C, llvm::APInt(ProofBits, 0)};
      if (L.T.size() == 1 && L.T[0].second.isOne())
        return Measured{L.T[0].first, L.C};
      return std::nullopt;
    }
    static std::optional<Term> asTerm(const std::optional<Linear> &L) {
      const std::optional<Measured> M = L ? asMeasured(*L) : std::nullopt;
      return M && M->Shift.isZero() ? std::optional(M->Base) : std::nullopt;
    }
    /// What the edge gives the name N holds, if N's value is true of it.
    std::optional<Term> holds(unsigned N, const Place &At) {
      std::optional<Place> P = place(At);
      if (!P)
        return std::nullopt;
      auto It = From.Cells.find(*P);
      if (It == From.Cells.end() || !hasValue(N, It->second))
        return std::nullopt;
      return It->second;
    }
    bool hasValue(unsigned N, const Term &T) {
      auto It = Of.NameValues.find(N);
      const PointerValue *Named =
          It == Of.NameValues.end() ? nullptr : boundsIn(It->second);
      if (!Named)
        return true;
      const auto *Null = std::get_if<MaybeNull>(&It->second);
      if (Null && (Null->Guards.size() != 1 || Null->Guards[0] != N ||
                   !Null->nullOrInBounds()))
        return false;
      const Value V = Of.valueOf(From, T);
      if (const auto *I = std::get_if<Interval>(&V))
        return Null && !Named->Origin && I->Lo && I->Hi && I->Lo->isZero() &&
               I->Hi->isZero();
      const auto *M = std::get_if<MaybeNull>(&V);
      const auto *Var = std::get_if<unsigned>(&T);
      if (M && (!Null || !Var || !llvm::is_contained(M->Guards, *Var)))
        return false;
      const PointerValue *Is = boundsIn(V);
      if (!Is)
        return false;
      if (Named->OffsetTerms.empty()) {
        if ((Named->Offset.Lo &&
             (!Is->Offset.Lo || Is->Offset.Lo->slt(*Named->Offset.Lo))) ||
            (Named->Offset.Hi &&
             (!Is->Offset.Hi || Is->Offset.Hi->sgt(*Named->Offset.Hi))))
          return false;
      } else if (Named->OffsetTerms.size() != 1 ||
                 !measure(N, Measure::Offset, Named->OffsetTerms[0], *Is)) {
        return false;
      }
      if (!Named->MayHoldMore &&
          (Is->MayHoldMore ||
           (!Named->SizeTerm && (Is->SizeTerm || Is->Size != Named->Size))))
        return false;
      if (!Named->SizeTerm
              ? Is->Size.slt(Named->Size)
              : !(Is->SizeTerm == Named->SizeTerm &&
                  !changes(Named->SizeTerm->T)) &&
                    !measure(N, Measure::Size, *Named->SizeTerm, *Is))
        return false;
      return !Named->Origin || counts(*Named->Origin, originOf(T, *Is));
    }
    bool measure(unsigned N, Measure M, const ScaledTerm &Name,
                 const PointerValue &Is) {
      std::optional<Measured> At = Of.measured(From, Is, M, Name.K);
      if (!At)
        return false;
      auto Id = Of.MeasureIds.find({N, M});
      if (Id == Of.MeasureIds.end() || !(Name.T == Term(Id->second)))
        return !changes(Name.T) &&
               Of.provesScaledLE(From, At->Base, Name.T, -At->Shift) &&
               Of.provesScaledLE(From, Name.T, At->Base, At->Shift);
      Given[Id->second] = linear(*At);
      return true;
    }
    /// The address a value counts from is Origin's: the same one for every
    /// name that counts from Origin, and one of those the join named.
    bool counts(unsigned Origin, std::optional<unsigned> Is) {
      if (!Is)
        return false;
      if (!changes(Term(Origin)))
        return *Is == Origin;
      auto Arms = Of.JoinedFrom.find(Origin);
      return Arms != Of.JoinedFrom.end() &&
             llvm::is_contained(Arms->second, *Is == Origin ? Zero : *Is) &&
             Origins.try_emplace(Origin, *Is).first->second == *Is;
    }
    bool changes(const Term &T) const {
      const auto *V = std::get_if<unsigned>(&T);
      return V && Of.boundToNameOf(B, *V);
    }
    /// The place the target's state calls P, as this edge's state calls it.
    std::optional<Place> place(Place P) {
      std::optional<unsigned> Base = baseOf(P);
      if (!Base || !changes(Term(*Base)))
        return P;
      std::optional<Term> T = asTerm(given(*Base));
      const auto *V = T ? std::get_if<unsigned>(&*T) : nullptr;
      if (!V)
        return std::nullopt;
      std::visit(
          [&](auto &At) {
            using Kind = std::decay_t<decltype(At)>;
            if constexpr (std::is_same_v<Kind, ZeroPlace>)
              At.Origin = *V;
            else if constexpr (std::is_same_v<Kind, Cell>)
              At.Index = *V;
            else
              At.Base = *V;
          },
          P);
      return P;
    }
    /// What the target's variable V is, in this edge's variables.
    std::optional<Linear> given(unsigned V) {
      if (!Of.boundToNameOf(B, V))
        return linear(V);
      if (auto It = Origins.find(V); It != Origins.end())
        return linear(It->second);
      if (auto It = Given.find(V); It != Given.end())
        return It->second;
      Given[V] = std::nullopt;
      std::optional<Linear> Is;
      if (auto Op = Of.NumberedOperands.find(V);
          Op != Of.NumberedOperands.end()) {
        Is = keepsDifference(Op->second) || keepsSum(Op->second)
                 ? linear(Term(V))
                 : result(Op->second);
      } else if (auto At = Of.PlaceOf.find(V); At != Of.PlaceOf.end()) {
        if (std::optional<Term> T = holds(V, At->second))
          Is = linear(*T);
      } else if (auto Whose = Of.MeasureOf.find(V);
                 Whose != Of.MeasureOf.end()) {
        given(Whose->second);
        return Given[V];
      }
      return Given[V] = std::move(Is);
    }
    std::optional<Linear> given(const Term &T) {
      const auto *V = std::get_if<unsigned>(&T);
      return V ? given(*V) : linear(T);
    }
    /// N is P - S * I, and this edge adds S to P and 1 to I (Lean's
    /// variable_step).
    bool keepsDifference(const Numbered &N) {
      if (N.Kind != Arith::Sub)
        return false;
      const auto *P = std::get_if<unsigned>(&N.X);
      const auto By = Of.NumberedOperands.find(N.Y);
      if (!P || By == Of.NumberedOperands.end() ||
          By->second.Kind != Arith::Mul ||
          !Of.Ctx.hasSameType(N.Type, By->second.Type))
        return false;
      const auto *X = std::get_if<unsigned>(&By->second.X);
      if (!X)
        return false;
      const unsigned Y = By->second.Y;
      const std::optional<Linear> Now = given(*P);
      const std::optional<Measured> Is = Now ? asMeasured(*Now) : std::nullopt;
      const std::optional<unsigned> S =
          Is ? Of.stepOf(From, *Is, *P, Arith::Add) : std::nullopt;
      if (!S || (*S != *X && *S != Y) || changes(Term(*S)))
        return false;
      const unsigned I = *S == *X ? Y : *X;
      const std::optional<Linear> Next = given(I);
      const std::optional<Measured> At =
          Next ? asMeasured(*Next) : std::nullopt;
      return At && std::holds_alternative<unsigned>(At->Base) &&
             llvm::any_of(Of.steps(From, *At), [&](const auto &Step) {
               return Step.first == I && Step.second.isOne();
             });
    }
    /// N is P + R, and this edge adds to P what it takes from R (Lean's
    /// balanced_sum).
    bool keepsSum(const Numbered &N) {
      const auto *X = std::get_if<unsigned>(&N.X);
      if (N.Kind != Arith::Add || !X)
        return false;
      auto Steps = [&](unsigned V, Arith Kind) -> std::optional<unsigned> {
        const std::optional<Linear> Now = given(V);
        const std::optional<Measured> Is =
            Now ? asMeasured(*Now) : std::nullopt;
        return Is ? Of.stepOf(From, *Is, V, Kind) : std::nullopt;
      };
      for (auto [P, R] : {std::pair(*X, N.Y), std::pair(N.Y, *X)})
        if (const std::optional<unsigned> By = Steps(P, Arith::Add);
            By && By == Steps(R, Arith::Sub))
          return true;
      return false;
    }
    /// The range of what this edge gives T.
    Interval range(const Term &T) {
      const std::optional<Linear> L = given(T);
      const std::optional<Measured> Is = L ? asMeasured(*L) : std::nullopt;
      return Is ? add(Of.ends(From, Is->Base), exactly(Is->Shift)) : Interval{};
    }
    /// The range of what this edge gives the name V, where V steps by a
    /// variable: from the ranges of the difference that stays and the product.
    std::optional<Interval> rangeOfStepped(unsigned V) {
      const auto Steps = Of.VariableSteps.find(B);
      if (Steps == Of.VariableSteps.end())
        return std::nullopt;
      for (unsigned T : Steps->second) {
        const Numbered Less = Of.NumberedOperands.find(T)->second;
        if (Less.X != Term(V))
          continue;
        const Numbered By = Of.NumberedOperands.find(Less.Y)->second;
        if (const std::optional<Interval> Is = Of.steppedRange(
                Less.Type, range(Term(T)),
                Of.productRange(By.Type, range(By.X), range(Term(By.Y)))))
          return Is;
      }
      return std::nullopt;
    }
    /// The value of the operation N on what this edge gives its operands: the
    /// numbered term over them, or their sum or difference where it fits N's
    /// type.
    std::optional<Linear> result(const Numbered &N) {
      const std::optional<Linear> X = given(N.X), Y = given(N.Y);
      if (!X || !Y)
        return std::nullopt;
      const std::optional<Measured> XM = asMeasured(*X), YM = asMeasured(*Y);
      if (XM && YM)
        if (std::optional<Measured> Is =
                Of.carried(From, N.Kind, N.Type, *XM, *YM))
          return linear(*Is);
      const std::optional<Interval> Range = typeRange(Of.Ctx, N.Type);
      if (!Range || !Range->Lo || !Range->Hi)
        return std::nullopt;
      std::optional<Linear> Sum = sum(N.Kind, *X, *Y);
      if (!Sum || !fits(*Sum, *Range->Hi, 1) || !fits(*Sum, *Range->Lo, -1))
        return std::nullopt;
      return Sum;
    }
    static std::optional<Linear> sum(Arith Kind, Linear X, const Linear &Y) {
      if (Kind == Arith::Mul) {
        if (!X.T.empty() && !Y.T.empty())
          return std::nullopt;
        Linear Product;
        if (X.T.empty())
          addTo(Product, Y, X.C);
        else if (!Y.C.isZero())
          addTo(Product, X, Y.C);
        return Product;
      }
      addTo(X, Y, llvm::APInt(ProofBits, Kind == Arith::Add ? 1 : -1, true));
      return X;
    }
    /// L is at most (Sign 1) or at least (Sign -1) End.
    bool fits(const Linear &L, const llvm::APInt &End, int Sign) {
      const llvm::APInt By(ProofBits, Sign, true);
      Linear Past;
      addTo(Past, L, By);
      Past.C -= End * By;
      return Of.provesLinear(From, Past);
    }
    /// What the target's V is at most (Sign 1) or at least (Sign -1). A sum or
    /// difference this edge has no name for lies in its type, and wraps only
    /// down from above its type and only up from below.
    llvm::SmallVector<Linear, 2> limits(unsigned V, int Sign) {
      if (std::optional<Linear> Is = given(V)) {
        llvm::SmallVector<Linear, 2> Out{*Is};
        if (const std::optional<Interval> Range = rangeOfStepped(V))
          Out.push_back(linear(Term(Sign > 0 ? *Range->Hi : *Range->Lo)));
        return Out;
      }
      auto Op = Of.NumberedOperands.find(V);
      if (Op == Of.NumberedOperands.end())
        return {};
      const Numbered &N = Op->second;
      const std::optional<Interval> Range = typeRange(Of.Ctx, N.Type);
      if (!Range || !Range->Lo || !Range->Hi)
        return {};
      const llvm::APInt &End = Sign > 0 ? *Range->Hi : *Range->Lo,
                        &Other = Sign > 0 ? *Range->Lo : *Range->Hi;
      llvm::SmallVector<Linear, 2> Out{linear(Term(End))};
      const std::optional<Linear> X = given(N.X), Y = given(N.Y);
      if (X && Y)
        if (std::optional<Linear> Sum = sum(N.Kind, *X, *Y);
            Sum && fits(*Sum, Other, -Sign))
          Out.push_back(std::move(*Sum));
      return Out;
    }
    /// The target's X - Y <= C holds in St, this edge's state or more.
    bool implies(const State &St, unsigned X, unsigned Y, const FactBound &C) {
      const llvm::APInt Most = C;
      if (!changes(Term(X)) && !changes(Term(Y)) &&
          Of.provesLE(St, Term(X), Term(Y), Most))
        return true;
      const llvm::SmallVector<Linear, 2> Least = limits(Y, -1);
      for (const Linear &L : limits(X, 1))
        for (const Linear &R : Least) {
          Linear Left = L;
          addTo(Left, R, llvm::APInt(ProofBits, -1, true));
          Left.C -= Most;
          if (Of.provesLinear(St, Left))
            return true;
        }
      return false;
    }
    bool implies(const State &St, const Facts &Set) {
      return llvm::all_of(Set, [&](const auto &Fact) {
        return implies(St, factLeft(Fact.first), factRight(Fact.first),
                       Fact.second);
      });
    }
    bool impliesWhere(const WhereSets::value_type &Entry) {
      const auto &[V, Kind] = Entry.first;
      const std::optional<Term> T = asTerm(given(V));
      if (!T)
        return false;
      const Term None(llvm::APInt(ProofBits, 0));
      State E = From;
      if (!Of.compare(E, Kind, *T, None) ||
          !Of.assume(E, From.Where, Kind, *T, None, BlockComparisons::Ignored))
        return true;
      auto Holds = [&] {
        return Entry.second && implies(E, Entry.second->Bounds) &&
               llvm::all_of(Entry.second->NotZero,
                            [&](unsigned W) { return impliesNotZero(E, W); });
      };
      return Holds() || !Of.close(E) || Holds();
    }
    bool impliesNotZero(const State &St, unsigned V) {
      const std::optional<Term> T = asTerm(given(V));
      if (!T)
        return false;
      const auto *Var = std::get_if<unsigned>(&*T);
      const Term None(llvm::APInt(ProofBits, 0));
      const llvm::APInt Less(ProofBits, -1, true);
      return (Var && St.NotZero.count(*Var)) ||
             Of.provesLE(St, None, *T, Less) || Of.provesLE(St, *T, None, Less);
    }
    bool impliesZero(const ZeroUnless &Z, const Term &End) {
      const std::optional<Term> Result = asTerm(given(Z.Result));
      if (!Result || changes(Term(Z.Origin)) || changes(End))
        return false;
      if (const auto *K = std::get_if<llvm::APInt>(&*Result))
        return Z.Kind == Cmp::Eq && K->isZero();
      auto It =
          From.CallZeros.find({Z.Origin, Z.Kind, std::get<unsigned>(*Result)});
      return It != From.CallZeros.end() && It->second == End;
    }
    bool impliesSegment(const SegmentFact &G) {
      auto Now = [&](const Measured &M) -> std::optional<Measured> {
        const std::optional<Linear> L = given(M.Base);
        std::optional<Measured> Is = L ? asMeasured(*L) : std::nullopt;
        if (!Is)
          return std::nullopt;
        Measured Root = Of.rooted(From, Is->Base);
        Root.Shift += Is->Shift + M.Shift;
        return Root;
      };
      const std::optional<Measured> Lo = Now(G.Lo), Hi = Now(G.Hi),
                                    Bound = Now(G.Bound);
      return (G.Array.InSlot || !changes(Term(G.Array.Base))) && Lo && Hi &&
             Bound &&
             Of.provesSegment(From, {G.Array, *Lo, *Hi, G.Kind, *Bound});
    }
    bool impliesStride(unsigned N, const Stride &Is) {
      if (changes(Term(Is.Base)))
        return false;
      const std::optional<Linear> X = given(N);
      const std::optional<Measured> At = X ? asMeasured(*X) : std::nullopt;
      return At && hasStride(From, *At, Is);
    }
    bool impliesCell(const Place &At, const Term &T) {
      const std::optional<Place> P = place(At);
      const std::optional<Term> Is = asTerm(given(T));
      auto It = P ? From.Cells.find(*P) : From.Cells.end();
      return It != From.Cells.end() && Is && *Is == It->second;
    }

  public:
    Edge(Prover &Of, unsigned B, const State &From)
        : Of(Of), B(B), From(From) {}
    bool holds() {
      const std::optional<State> &To = Of.In[B];
      if (!To)
        return false;
      if (!Of.HasNames[B] && *To == From)
        return true;
      auto Same = [&](const auto &Mine, const auto &Theirs) {
        return llvm::all_of(Theirs, [&](const auto &Entry) {
          auto It = Mine.find(Entry.first);
          return It != Mine.end() && It->second == Entry.second &&
                 !changes(Term(Entry.first)) && !changes(Entry.second);
        });
      };
      return !To->Computed.test(From.Computed) &&
             llvm::all_of(To->Cells,
                          [&](const auto &C) {
                            return impliesCell(C.first, C.second);
                          }) &&
             implies(From, To->Bounds) &&
             llvm::all_of(To->Where,
                          [&](const auto &W) { return impliesWhere(W); }) &&
             llvm::all_of(To->Fits,
                          [&](unsigned V) {
                            return !changes(Term(V)) && Of.stillFits(From, V);
                          }) &&
             llvm::all_of(
                 To->NotZero,
                 [&](unsigned V) { return impliesNotZero(From, V); }) &&
             llvm::all_of(To->CallZeros,
                          [&](const auto &Z) {
                            return impliesZero(Z.first, Z.second);
                          }) &&
             llvm::all_of(
                 To->Segments,
                 [&](const SegmentFact &G) { return impliesSegment(G); }) &&
             llvm::all_of(To->Strides,
                          [&](const auto &Of) {
                            return impliesStride(Of.first, Of.second);
                          }) &&
             Same(From.Bytes, To->Bytes) && Same(From.SizedBy, To->SizedBy) &&
             llvm::all_of(To->Guarded,
                          [&](const GuardedLE &G) {
                            return llvm::is_contained(From.Guarded, G) &&
                                   !changes(Term(G.Guard)) && !changes(G.LHS) &&
                                   !changes(G.RHS);
                          }) &&
             llvm::all_of(To->GuardedFits, [&](const auto &G) {
               return From.GuardedFits.count(G) && !changes(Term(G.first)) &&
                      !changes(Term(G.second));
             });
    }
  };
  /// St's facts closed, with each variable's bounds that its difference from
  /// another gives; false if they are contradictory.
  bool close(State &St) const {
    if (!closeFacts(St.Bounds))
      return false;
    const Facts Stated = St.Bounds;
    for (const auto &[K, C] : Stated) {
      const unsigned X = factLeft(K), Y = factRight(K);
      if (X == Zero || Y == Zero)
        continue;
      const llvm::APInt By = C;
      const std::optional<llvm::APInt> Most = hi(St, Y), Least = lo(St, X);
      if ((Most && fitsFact(By + *Most) &&
           !addBound(St.Bounds, X, Zero, By + *Most)) ||
          (Least && fitsFact(By - *Least) &&
           !addBound(St.Bounds, Zero, Y, By - *Least)))
        return false;
    }
    return true;
  }
  /// The entry's state holds at the entry block, and each edge holds.
  bool edgesHold() {
    for (const auto &[Of, N] : NameIds)
      PlaceOf.try_emplace(N, Of.second);
    for (const auto &[Of, N] : MeasureIds)
      MeasureOf[N] = Of.first;
    const State Entry = entry();
    if (!Edge(*this, 0, Entry).holds())
      return false;
    return llvm::all_of(Out, [&](const auto &E) {
      const unsigned To = E.first.second;
      if (!E.second || Edge(*this, To, *E.second).holds())
        return true;
      State Closed = *E.second;
      return !close(Closed) || Edge(*this, To, Closed).holds();
    });
  }
};

/// A mask, a shift, a division or a remainder by a variable.
struct HardOperation {
  Reg Result;
  const BinaryOperator *Source;
};

static std::optional<HardOperation> hardOperation(const Function &F,
                                                  const Op &I) {
  const auto *K = std::get_if<Arith>(&I.Kind);
  const auto *BO = dyn_cast_if_present<BinaryOperator>(
      dyn_cast_if_present<const Stmt *>(F.Regs[I.Result.Id].Of));
  if (!K || !BO || BO->isLogicalOp() || !std::holds_alternative<Reg>(I.RHS))
    return std::nullopt;
  const bool Hard = *K == Arith::Div || *K == Arith::Rem || *K == Arith::Shl ||
                    *K == Arith::Shr ||
                    (*K == Arith::And && std::holds_alternative<Reg>(I.LHS));
  return Hard ? std::optional(HardOperation{I.Result, BO}) : std::nullopt;
}

/// The hard operations each access computes its index with, in the order of the
/// prover's verdicts.
using HardOperations = llvm::SmallVector<HardOperation, 1>;
static std::vector<HardOperations> hardIndexes(const Function &F,
                                               const Sema &S) {
  llvm::DenseMap<unsigned, const Instruction *> Made;
  for (const Block &B : F.Blocks)
    for (const Instruction &I : B.Insts)
      if (std::optional<Reg> R = result(I))
        Made[R->Id] = &I;
  auto VariableAt = [&](const Operand &Address) -> std::optional<unsigned> {
    const auto *R = std::get_if<Reg>(&Address);
    const Instruction *At = R ? Made.lookup(R->Id) : nullptr;
    const auto *Slot = At ? std::get_if<SlotAddr>(At) : nullptr;
    return Slot ? std::optional(Slot->Slot) : std::nullopt;
  };
  llvm::DenseMap<unsigned, llvm::SmallVector<Operand, 2>> SetTo;
  for (const Block &B : F.Blocks)
    for (const Instruction &I : B.Insts)
      if (const auto *St = std::get_if<Store>(&I))
        if (std::optional<unsigned> Variable = VariableAt(St->Address))
          SetTo[*Variable].push_back(St->Value);

  auto IndexOf = [&](const Check &C) {
    HardOperations Index;
    const auto *In = std::get_if<InBounds>(&C.Fact);
    const auto *Room = std::get_if<HasRoom>(&C.Fact);
    if ((!In && !Room) || isContract(C.Kind) ||
        S.getSourceManager().isInSystemHeader(C.E->getExprLoc()))
      return Index;
    llvm::SmallSetVector<unsigned, 16> From;
    llvm::SmallSetVector<unsigned, 4> Variables;
    auto Add = [&](const Operand &O) {
      if (const auto *R = std::get_if<Reg>(&O))
        From.insert(R->Id);
    };
    unsigned Next = 0;
    auto Follow = [&] {
      for (; Next < From.size(); ++Next) {
        const Instruction *At = Made.lookup(From[Next]);
        if (!At)
          continue;
        if (const auto *N = std::get_if<Narrow>(At)) {
          Add(N->Pointer);
        } else if (const auto *L = std::get_if<Load>(At)) {
          if (std::optional<unsigned> Variable = VariableAt(L->Address))
            Variables.insert(*Variable);
        } else if (const auto *X = std::get_if<Op>(At)) {
          if (std::optional<HardOperation> Hard = hardOperation(F, *X))
            Index.push_back(*Hard);
          Add(X->LHS);
          Add(X->RHS);
        }
      }
    };
    Add(In ? In->Pointer : Room->Pointer);
    Follow();
    for (unsigned Variable : Variables.takeVector())
      for (const Operand &O : SetTo.lookup(Variable))
        Add(O);
    Follow();
    return Index;
  };
  std::vector<HardOperations> Indexes;
  for (const Block &B : F.Blocks)
    for (const Instruction &I : B.Insts)
      if (const auto *C = std::get_if<Check>(&I))
        Indexes.push_back(IndexOf(*C));
  return Indexes;
}

} // namespace

bool clang::safec::core::isContract(CheckKind K) {
  return K == CheckKind::Pre || K == CheckKind::Post ||
         K == CheckKind::InvWrite || K == CheckKind::InvInit ||
         K == CheckKind::LoopInv || K == CheckKind::Restrict ||
         K == CheckKind::Writes;
}

bool clang::safec::core::hasContractCheck(const Function &F) {
  return llvm::any_of(F.Blocks, [](const Block &B) {
    return llvm::any_of(B.Insts, [](const Instruction &I) {
      const auto *C = std::get_if<Check>(&I);
      return C && isContract(C->Kind);
    });
  });
}

StringRef clang::safec::core::name(CheckKind K) {
  static const char *Names[] = {
      "subscript",    "deref",        "member",
      "to-single",    "to-indexable", "indexable-arith",
      "bounds-check", "flex-count",   "ctype",
      "term-step",    "term-assign",  "term-from-indexable",
      "pre",          "post",         "inv-write",
      "inv-init",     "loop-inv",     "restrict",
      "writes"};
  return Names[static_cast<unsigned>(K)];
}

std::string clang::safec::core::sourceText(const Stmt *St,
                                           const ASTContext &Ctx) {
  const SourceManager &SM = Ctx.getSourceManager();
  CharSourceRange R = SM.getExpansionRange(St->getSourceRange());
  std::string T = Lexer::getSourceText(R, SM, Ctx.getLangOpts()).str();
  std::replace(T.begin(), T.end(), '\n', ' ');
  return T;
}

bool clang::usesInvalidDecl(const Decl *D) {
  struct Finder : DynamicRecursiveASTVisitor {
    bool visitType(QualType T) {
      while (!T.isNull() && (T->isAnyPointerType() || T->isArrayType()))
        T = QualType(T->getPointeeOrArrayElementType(), 0);
      const RecordDecl *RD = T.isNull() ? nullptr : T->getAsRecordDecl();
      return !RD || !RD->isInvalidDecl();
    }
    bool VisitExpr(Expr *E) override {
      return !(E->isValueDependent() && E->getType()->isScalarType()) &&
             visitType(E->getType());
    }
    bool VisitUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr *E) override {
      return visitType(E->getTypeOfArgument());
    }
    bool VisitVarDecl(VarDecl *VD) override { return visitType(VD->getType()); }
  };
  return !Finder().TraverseDecl(const_cast<Decl *>(D));
}

std::optional<Function> clang::lowerSafeCCore(Sema &S, const Decl *D,
                                              AnalysisDeclContext &AC) {
  CFG *G = AC.getCFG();
  if (!G)
    return std::nullopt;
  return Lowering(S, D, *G, AC.getParentMap()).run(AC);
}

void clang::printSafeCCore(const Function &F, ASTContext &Ctx,
                           llvm::raw_ostream &OS) {
  Printer(F, Ctx, OS).print();
}

std::vector<Verdict> clang::proveSafeCCore(const Function &F, const Sema &S) {
  const llvm::BitVector None(F.Regs.size());
  std::vector<Verdict> Verdicts = Prover(F, S, None).run();
  if (!SafeCRefuseHardIndex)
    return Verdicts;
  const std::vector<HardOperations> Indexes = hardIndexes(F, S);
  auto RegistersOf = [&](const HardOperations &Index) {
    llvm::BitVector Registers = None;
    for (const HardOperation &Of : Index)
      Registers.set(Of.Result.Id);
    return Registers;
  };
  llvm::BitVector All = None;
  for (const auto &[V, Index] : llvm::zip_equal(Verdicts, Indexes))
    if (V.How == Outcome::Proven)
      All |= RegistersOf(Index);
  if (All.none())
    return Verdicts;
  llvm::DenseMap<llvm::BitVector, std::vector<Verdict>> Runs;
  auto Without = [&](const llvm::BitVector &Registers) -> const auto & {
    auto [It, New] = Runs.try_emplace(Registers);
    if (New)
      It->second = Prover(F, S, Registers).run();
    return It->second;
  };
  for (unsigned I = 0; I < Verdicts.size(); ++I) {
    Verdict &V = Verdicts[I];
    if (V.How != Outcome::Proven || Indexes[I].empty() ||
        Without(All)[I].How == Outcome::Proven)
      continue;
    const Outcome Alone = Without(RegistersOf(Indexes[I]))[I].How;
    if (Alone == Outcome::Proven)
      continue;
    for (const HardOperation &Of : Indexes[I])
      V.Hard.push_back(Of.Source);
    if (!S.isInSafeCUnsafeRegion(V.E->getBeginLoc()))
      V.How = Alone;
  }
  return Verdicts;
}
