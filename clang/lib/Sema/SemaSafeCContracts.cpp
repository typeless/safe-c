//===--- SemaSafeCContracts.cpp - Safe C contracts ------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// A contract condition is comparisons joined by '&&'. Each comparison is read
// over mathematical integers (no wrap-around: 'off + 4 <= n' means it with
// off and n as plain numbers) into atoms 'X - Y <= C' or 'X - Y != C', each X
// and Y a parameter, 'return', a field or nothing (0). A caller proves exactly
// these atoms and the callee assumes exactly them.
//
//===----------------------------------------------------------------------===//

#include "SemaSafeCContracts.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/SafeCTypes.h"
#include "clang/Basic/Builtins.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Lex/Lexer.h"
#include "clang/Sema/Sema.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/MathExtras.h"
#include "llvm/Support/SaveAndRestore.h"
#include "llvm/Support/raw_ostream.h"
#include <functional>

using namespace clang;
using namespace clang::safec;

bool safec::sameLValue(const Expr *A, const Expr *B) {
  if (!A || !B)
    return A == B;
  A = A->IgnoreParenImpCasts();
  B = B->IgnoreParenImpCasts();
  if (const auto *DA = dyn_cast<DeclRefExpr>(A)) {
    const auto *DB = dyn_cast<DeclRefExpr>(B);
    return DB && DA->getDecl() == DB->getDecl();
  }
  const auto *MA = dyn_cast<MemberExpr>(A), *MB = dyn_cast<MemberExpr>(B);
  return MA && MB && MA->getMemberDecl() == MB->getMemberDecl() &&
         MA->isArrow() == MB->isArrow() &&
         sameLValue(MA->getBase(), MB->getBase());
}

namespace {
/// The parameters and result a contract on D names: D's own if D is a
/// function, else those of the function D's type points to as written.
struct Proto {
  llvm::ArrayRef<ParmVarDecl *> Params;
  llvm::ArrayRef<QualType> ParamTypes;
  QualType Ret;
};

enum class CErr {
  None,
  Form,         ///< not allowed in a condition
  Type,         ///< not an integer
  BitField,     ///< an invariant's field that is a bit-field
  Volatile,     ///< a field or pointee that is volatile or atomic
  Guarded,      ///< what a pointer parameter leads to, held under a lock
  MayBeNull,    ///< what a parameter leads to that may be null
  Foreign,      ///< a field of another struct, a parameter of another function
  Big,          ///< a constant or factor beyond what facts hold
  Writes,       ///< not something a _Writes may name
  WritesZero,   ///< not a parameter, in a _WritesZero
  WritesThread, ///< a '_Thread_variable', in a _Writes
  Unused,       ///< a comparison with no parameter, 'return' or field
  Flexible,
  EachNotConst,
  RangeOf,       ///< elements of something other than a bounded field
  RangeInStruct, ///< a range of elements in a struct's _Invariant
  RangePlace,    ///< a range of elements in a sum or an index
  RangeAgain,    ///< a second range of one array in one _Writes
};

/// What a _Post says besides comparisons and _Terminated: the atoms that
/// hold when the result is not 0, and what the function stores through.
struct CExtra {
  llvm::SmallVector<CLeaf, 1> TerminatedIfNonZero;
  CCond IfNonZero;
  bool HasWrites = false;
  llvm::SmallVector<unsigned, 2> Writes, WritesZero;
  llvm::SmallVector<WrittenPlace, 1> WritesGlobals;
  llvm::SmallVector<ElementRange, 1> WritesRanges;
  llvm::SmallVector<CLeaf, 2> SumUses;
};
} // namespace

safec::OffsetPointer safec::offsetPointer(const Expr *E) {
  OffsetPointer Of;
  for (;;) {
    E = E->IgnoreParenImpCasts();
    const auto *BO = dyn_cast<BinaryOperator>(E);
    if (!BO || !BO->isAdditiveOp() || !BO->getType()->isPointerType()) {
      Of.Pointer = E;
      return Of;
    }
    const bool Right = BO->getRHS()->getType()->isPointerType();
    Of.Offsets.push_back(
        {Right ? BO->getLHS() : BO->getRHS(), BO->getOpcode() == BO_Add});
    E = Right ? BO->getRHS() : BO->getLHS();
  }
}

std::optional<CRange> safec::comparedRange(const Expr *E) {
  const auto *BO = dyn_cast<BinaryOperator>(E->IgnoreParenImpCasts());
  if (!BO || !BO->isComparisonOp())
    return std::nullopt;
  if (const auto Of = elementRange(BO->getLHS()))
    return CRange{BO, *Of, BO->getOpcode(), BO->getRHS()};
  if (const auto Of = elementRange(BO->getRHS()))
    return CRange{BO, *Of, BinaryOperator::reverseComparisonOp(BO->getOpcode()),
                  BO->getLHS()};
  return std::nullopt;
}

static std::optional<Proto> protoOf(ContractOwner O) {
  if (const auto *T = dyn_cast_if_present<const FunctionProtoType *>(O))
    return Proto{{}, T->getParamTypes(), T->getReturnType()};
  const Decl *D = dyn_cast_if_present<const Decl *>(O);
  if (!D)
    return std::nullopt;
  if (const auto *FD = dyn_cast<FunctionDecl>(D)) {
    const auto *FPT = FD->getType()->getAs<FunctionProtoType>();
    return Proto{FD->parameters(),
                 FPT ? FPT->getParamTypes() : llvm::ArrayRef<QualType>(),
                 FD->getReturnType()};
  }
  const TypeSourceInfo *TSI = nullptr;
  if (const auto *DD = dyn_cast<DeclaratorDecl>(D))
    TSI = DD->getTypeSourceInfo();
  else if (const auto *TD = dyn_cast<TypedefNameDecl>(D))
    TSI = TD->getTypeSourceInfo();
  if (!TSI)
    return std::nullopt;
  auto PTL = TSI->getTypeLoc().getAsAdjusted<PointerTypeLoc>();
  if (!PTL)
    return std::nullopt;
  auto FTL = PTL.getPointeeLoc().getAsAdjusted<FunctionProtoTypeLoc>();
  if (!FTL)
    return std::nullopt;
  return Proto{FTL.getParams(), FTL.getTypePtr()->getParamTypes(),
               FTL.getTypePtr()->getReturnType()};
}

namespace {
class CondReader {
  const ASTContext &Ctx;
  SafeCContractKind K;
  ContractOwner Owner;

public:
  const Expr *Bad = nullptr;
  CErr Err = CErr::None;
  llvm::SmallVector<CLeaf, 1> Terminated, TerminatedIfNonZero;
  CCond IfNonZero;
  bool Guarded = false;
  bool HasWrites = false;
  llvm::SmallVector<unsigned, 2> Writes, WritesZero;
  llvm::SmallVector<WrittenPlace, 1> WritesGlobals;
  llvm::SmallVector<ElementRange, 1> WritesRanges;
  llvm::SmallVector<CLeaf, 2> SumUses;
  llvm::SmallVector<CRange, 1> Ranges;
  CondReader(const ASTContext &Ctx, SafeCContractKind K, ContractOwner Owner)
      : Ctx(Ctx), K(K), Owner(Owner) {}

  bool read(const Expr *E, CCond &Out) {
    E = E->IgnoreParenImpCasts();
    const auto *BO = dyn_cast<BinaryOperator>(E);
    if (BO && BO->getOpcode() == BO_LAnd)
      return read(BO->getLHS(), Out) && read(BO->getRHS(), Out);
    if (BO && BO->getOpcode() == BO_LOr)
      return readIfNonZero(BO, Out);
    if (const auto *CE = dyn_cast<CallExpr>(E);
        CE && !Guarded &&
        (CE->getBuiltinCallee() == Builtin::BI__builtin_safec_writes ||
         CE->getBuiltinCallee() == Builtin::BI__builtin_safec_writes_zero))
      return readWrites(CE);
    if (const auto *CE = dyn_cast<CallExpr>(E);
        CE && CE->getBuiltinCallee() == Builtin::BI__builtin_safec_terminated)
      return readTerminated(CE);
    if (!BO || !BO->isComparisonOp())
      return fail(E, elementRange(E) ? CErr::RangePlace : CErr::Form);
    if (const std::optional<CRange> R = comparedRange(BO)) {
      if (Guarded)
        return fail(R->Of.At, CErr::RangePlace);
      if (!elements(R->Of) || !sum(R->Bound))
        return false;
      Ranges.push_back(*R);
      return true;
    }
    Lin A;
    int64_t KA = 0;
    EachUses.clear();
    if (!lin(BO->getLHS(), 1, A, KA) || !lin(BO->getRHS(), -1, A, KA))
      return false;
    if (!fewFactors(BO, A))
      return false;
    if (A.empty())
      return fail(BO, CErr::Unused);
    CCmp C;
    C.Src = BO;
    auto Make = [&](int64_t Sign, int64_t Bound, bool NE) {
      CAtom At;
      At.NE = NE;
      for (const auto &Part : A) {
        auto It = llvm::find_if(
            At.Terms, [&](const CTerm &T) { return T.Of == Part.first; });
        if (It == At.Terms.end())
          At.Terms.push_back({Part.first, Sign * Part.second});
        else
          It->Times += Sign * Part.second;
      }
      llvm::erase_if(At.Terms, [](const CTerm &T) { return T.Times == 0; });
      if (At.Terms.empty())
        return fail(BO, CErr::Unused);
      if (At.Terms.size() > 1)
        for (const CTerm &T : At.Terms)
          if (T.Of.K == CLeaf::Each)
            return fail(llvm::find_if(EachUses,
                                      [&](auto &U) { return U.first == T.Of; })
                            ->second,
                        CErr::EachNotConst);
      if (llvm::AddOverflow(Bound, -Sign * KA, At.C))
        return fail(BO, CErr::Big);
      C.Atoms.push_back(At);
      return true;
    };
    bool Ok = true;
    switch (BO->getOpcode()) {
    case BO_LT:
      Ok = Make(1, -1, false);
      break;
    case BO_LE:
      Ok = Make(1, 0, false);
      break;
    case BO_GT:
      Ok = Make(-1, -1, false);
      break;
    case BO_GE:
      Ok = Make(-1, 0, false);
      break;
    case BO_EQ:
      Ok = Make(1, 0, false) && Make(-1, 0, false);
      break;
    default:
      Ok = Make(1, 0, true);
      break;
    }
    if (Ok)
      (Guarded ? IfNonZero : Out).push_back(std::move(C));
    return Ok;
  }

  bool readIfNonZero(const BinaryOperator *BO, CCond &Out) {
    const auto *Eq =
        dyn_cast<BinaryOperator>(BO->getLHS()->IgnoreParenImpCasts());
    auto P = protoOf(Owner);
    if (K != SafeCContractKind::Post || Guarded || !P || !Eq ||
        Eq->getOpcode() != BO_EQ ||
        !(P->Ret->isIntegralOrEnumerationType() || P->Ret->isPointerType()))
      return fail(BO, CErr::Form);
    auto L = name(Eq->getLHS());
    std::optional<llvm::APSInt> Z =
        Eq->getRHS()->IgnoreParenCasts()->getIntegerConstantExpr(Ctx);
    bool RhsIsZero = Z && Z->isZero();
    if (!L || L->K != CLeaf::Result || !RhsIsZero)
      return fail(BO, CErr::Form);
    Guarded = true;
    bool Ok = read(BO->getRHS(), Out);
    Guarded = false;
    return Ok;
  }
  bool readWrites(const CallExpr *CE) {
    if (K != SafeCContractKind::Post || !protoOf(Owner))
      return fail(CE, CErr::Form);
    bool Zero =
        CE->getBuiltinCallee() == Builtin::BI__builtin_safec_writes_zero;
    for (const Expr *Arg : CE->arguments()) {
      if (const auto Of = Zero ? std::nullopt : elementRange(Arg)) {
        if (!elements(*Of))
          return false;
        if (llvm::any_of(WritesRanges, [&](const ElementRange &R) {
              return elementOfParam(R.At) == elementOfParam(Of->At);
            }))
          return fail(Of->At, CErr::RangeAgain);
        WritesRanges.push_back(*Of);
        continue;
      }
      const auto *DRE = dyn_cast<DeclRefExpr>(Arg->IgnoreParenImpCasts());
      const auto *Global = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
      if (Global && Global->hasGlobalStorage() && !Zero &&
          (Global->getType()->isAnyPointerType() ||
           Global->getType()->isArrayType())) {
        WritesGlobals.push_back({Global->getCanonicalDecl(),
                                 {},
                                 !Global->getType()->isArrayType()});
        continue;
      }
      if (auto Object = Zero ? std::nullopt : safec::globalObject(Arg)) {
        if (safec::threadVariable(Object->Root))
          return fail(Arg, CErr::WritesThread);
        WritesGlobals.push_back(
            {Object->Root, std::move(Object->Path), /*Pointee=*/false});
        continue;
      }
      auto L = Arg->getType()->isPointerType() ? name(Arg) : std::nullopt;
      if (!L || L->K != CLeaf::Param) {
        Bad = Arg;
        Err = Zero ? CErr::WritesZero : CErr::Writes;
        return false;
      }
      (Zero ? WritesZero : Writes).push_back(L->Idx);
    }
    HasWrites = true;
    return true;
  }
  bool readTerminated(const CallExpr *CE) {
    auto P = protoOf(Owner);
    if (K == SafeCContractKind::Invariant || CE->getNumArgs() != 1 ||
        (K != SafeCContractKind::Loop && !P) ||
        (K == SafeCContractKind::Post && P->Ret->isVoidType()))
      return fail(CE, CErr::Form);
    const auto Of = offsetPointer(CE->getArg(0));
    for (const auto &[Offset, Added] : Of.Offsets)
      if (!sum(Offset))
        return false;
    if (!Of.Offsets.empty() && P && !P->Ret->isIntegralOrEnumerationType() &&
        llvm::is_contained(SumUses, CLeaf{CLeaf::Result, 0, nullptr}))
      return fail(CE, CErr::Form);
    if (K == SafeCContractKind::Loop) {
      const auto *DRE = dyn_cast<DeclRefExpr>(Of.Pointer);
      const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
      if (!VD || !VD->hasLocalStorage() || !pointsToBytes(VD->getType()))
        return fail(CE, CErr::Form);
      return !VD->getType().isVolatileQualified() || fail(CE, CErr::Volatile);
    }
    auto L = name(Of.Pointer);
    if (!L)
      return false;
    if ((L->K != CLeaf::Param && L->K != CLeaf::Result) ||
        !pointsToBytes(L->K == CLeaf::Result ? P->Ret : P->ParamTypes[L->Idx]))
      return fail(CE, CErr::Form);
    (Guarded ? TerminatedIfNonZero : Terminated).push_back(*L);
    return true;
  }
  bool pointsToBytes(QualType T) const {
    return T->isPointerType() && !T->getPointeeType()->isIncompleteType() &&
           Ctx.getTypeSizeInChars(T->getPointeeType()).getQuantity() == 1;
  }

  std::optional<CLeaf> leaf(const Expr *E) {
    auto L = name(E);
    if (!L || L->K == CLeaf::Result || L->K == CLeaf::Each ||
        L->K == CLeaf::Local || L->K == CLeaf::Pointee)
      return L;
    const auto *DRE = cast<DeclRefExpr>(E->IgnoreParenImpCasts());
    if (!DRE->getDecl()->getType()->isIntegralOrEnumerationType())
      return failLeaf(E, CErr::Type);
    return L;
  }

  /// What E names, if it is a leaf.
  std::optional<CLeaf> name(const Expr *E) {
    if (K == SafeCContractKind::Loop)
      return local(E);
    if (const auto *ASE =
            dyn_cast<ArraySubscriptExpr>(E->IgnoreParenImpCasts()))
      return element(ASE);
    const Expr *Written = E->IgnoreParenImpCasts();
    if (const auto *ME = dyn_cast<MemberExpr>(Written);
        ME && ME->isArrow() && isa<FieldDecl>(ME->getMemberDecl()))
      return pointee(ME, ME->getBase(), cast<FieldDecl>(ME->getMemberDecl()));
    if (const auto *UO = dyn_cast<UnaryOperator>(Written);
        UO && UO->getOpcode() == UO_Deref)
      return pointee(UO, UO->getSubExpr(), nullptr);
    const auto *DRE = dyn_cast<DeclRefExpr>(Written);
    if (!DRE)
      return std::nullopt;
    const ValueDecl *VD = DRE->getDecl();
    CLeaf L;
    if (const auto *Parm = dyn_cast<ParmVarDecl>(VD)) {
      auto P = protoOf(Owner);
      unsigned I = Parm->getFunctionScopeIndex();
      if (K == SafeCContractKind::Invariant || !P ||
          I >= P->ParamTypes.size() ||
          (!P->Params.empty() && P->Params[I] != Parm))
        return failLeaf(E, CErr::Foreign);
      L.K = CLeaf::Param;
      L.Idx = I;
    } else if (isResultDecl(VD)) {
      if (K != SafeCContractKind::Post)
        return failLeaf(E, CErr::Form);
      L.K = CLeaf::Result;
      return L;
    } else if (const auto *F = dyn_cast<FieldDecl>(VD)) {
      const auto *RD = dyn_cast_if_present<RecordDecl>(
          dyn_cast_if_present<const Decl *>(Owner));
      if (K != SafeCContractKind::Invariant || !RD ||
          F->getParent()->getCanonicalDecl() != RD->getCanonicalDecl())
        return failLeaf(E, CErr::Foreign);
      if (F->isBitField())
        return failLeaf(E, CErr::BitField);
      if (F->getType().isVolatileQualified() || F->getType()->isAtomicType())
        return failLeaf(E, CErr::Volatile);
      L.K = CLeaf::Field;
      L.FD = F;
    } else {
      return failLeaf(E, CErr::Form);
    }
    return L;
  }

  static bool isResultDecl(const ValueDecl *VD) {
    return VD->isImplicit() && isa<VarDecl>(VD) && VD->getIdentifier() &&
           VD->getName() == "__safec_return";
  }
  static bool isEachDecl(const ValueDecl *VD) {
    return VD->isImplicit() && isa<VarDecl>(VD) && VD->getIdentifier() &&
           VD->getName() == "__safec_each";
  }

private:
  /// The factors of a comparison add up to at most this, so that no sum of
  /// 64-bit values it computes wraps in 128 bits.
  static constexpr int64_t MostFactors = int64_t(1) << 32;
  using Lin = llvm::SmallVector<std::pair<CLeaf, int64_t>, 4>;
  llvm::SmallVector<std::pair<CLeaf, const Expr *>, 2> EachUses;

  bool fewFactors(const Expr *E, const Lin &L) {
    int64_t Factors = 0;
    for (const auto &[Of, Times] : L)
      if ((Factors += std::abs(Times)) >= MostFactors)
        return fail(E, CErr::Big);
    return true;
  }
  /// E is a sum a comparison may have.
  bool sum(const Expr *E) {
    Lin L;
    int64_t KA = 0;
    if (!lin(E, 1, L, KA) || !fewFactors(E, L))
      return false;
    for (const auto &Part : L)
      SumUses.push_back(Part.first);
    return true;
  }
  /// R is a range of the elements an _Invariant bounds in an array field of
  /// what a parameter points to.
  bool elements(const ElementRange &R) {
    if (K == SafeCContractKind::Invariant)
      return fail(R.At, CErr::RangeInStruct);
    const std::optional<ParamField> Of = elementOfParam(R.At);
    if (!Of || !safeCIsInvariantEachField(Ctx, Of->Field) ||
        !Ctx.getAsConstantArrayType(Of->Field->getType()) ||
        !R.At->getType()->isIntegralOrEnumerationType())
      return fail(R.At, CErr::RangeOf);
    const Expr *Base = cast<MemberExpr>(R.Array)->getBase();
    std::optional<CLeaf> L;
    if (K == SafeCContractKind::Loop) {
      if (Of->Param->getType().isVolatileQualified())
        return fail(R.At, CErr::Volatile);
      L = CLeaf{CLeaf::Param, Of->Param->getFunctionScopeIndex(), nullptr};
    } else {
      L = name(Base);
    }
    if (!L)
      return false;
    if (R.At->getType().isVolatileQualified())
      return fail(R.At, CErr::Volatile);
    if (Of->Field->hasAttr<GuardedByAttr>() ||
        Of->Param->hasAttr<PtGuardedByAttr>())
      return fail(R.At, CErr::Guarded);
    if (auto N = Of->Param->getType()->getNullability();
        N && (*N == NullabilityKind::Nullable ||
              *N == NullabilityKind::NullableResult))
      return fail(R.At, CErr::MayBeNull);
    SumUses.push_back(*L);
    return sum(R.Lo) && sum(R.Hi);
  }

  /// '*p' or 'p->f' for a parameter p, Base, of a function.
  std::optional<CLeaf> pointee(const Expr *E, const Expr *Base,
                               const FieldDecl *FD) {
    const auto *DRE = dyn_cast<DeclRefExpr>(Base->IgnoreParenImpCasts());
    const auto *Parm = DRE ? dyn_cast<ParmVarDecl>(DRE->getDecl()) : nullptr;
    if (!Parm || (FD && FD->getParent()->isUnion()))
      return failLeaf(E, CErr::Form);
    std::optional<CLeaf> L = name(DRE);
    if (!L)
      return std::nullopt;
    if (FD && FD->isBitField())
      return failLeaf(E, CErr::BitField);
    if (E->getType().isVolatileQualified() || E->getType()->isAtomicType())
      return failLeaf(E, CErr::Volatile);
    if (FD ? FD->hasAttr<GuardedByAttr>() : Parm->hasAttr<PtGuardedByAttr>())
      return failLeaf(E, CErr::Guarded);
    if (auto N = Parm->getType()->getNullability();
        N && (*N == NullabilityKind::Nullable ||
              *N == NullabilityKind::NullableResult))
      return failLeaf(E, CErr::MayBeNull);
    if (!E->getType()->isIntegralOrEnumerationType())
      return failLeaf(E, CErr::Type);
    L->K = CLeaf::Pointee;
    L->FD = FD;
    return L;
  }

  /// A loop _Invariant's operand: an integer local or parameter, or a field
  /// reached from one through '.' and '->'.
  std::optional<CLeaf> local(const Expr *E) {
    const Expr *L = E->IgnoreParenImpCasts();
    const Expr *B = L;
    while (const auto *ME = dyn_cast<MemberExpr>(B)) {
      const auto *F = dyn_cast<FieldDecl>(ME->getMemberDecl());
      if (!F || F->getParent()->isUnion())
        return failLeaf(E, CErr::Form);
      if (F->isBitField())
        return failLeaf(E, CErr::BitField);
      if (F->getType().isVolatileQualified() || F->getType()->isAtomicType())
        return failLeaf(E, CErr::Volatile);
      B = ME->getBase()->IgnoreParenImpCasts();
    }
    const auto *DRE = dyn_cast<DeclRefExpr>(B);
    const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
    if (!VD || !VD->hasLocalStorage() || isResultDecl(VD) || isEachDecl(VD))
      return failLeaf(E, CErr::Form);
    if (VD->getType().isVolatileQualified() || VD->getType()->isAtomicType())
      return failLeaf(E, CErr::Volatile);
    if (!L->getType()->isIntegralOrEnumerationType())
      return failLeaf(E, CErr::Type);
    CLeaf Lf;
    Lf.K = CLeaf::Local;
    Lf.LV = L;
    return Lf;
  }

  std::optional<CLeaf> element(const ArraySubscriptExpr *ASE) {
    const auto *Idx =
        dyn_cast<DeclRefExpr>(ASE->getIdx()->IgnoreParenImpCasts());
    if (!Idx || !isEachDecl(Idx->getDecl()))
      return std::nullopt;
    const auto *Base =
        dyn_cast<DeclRefExpr>(ASE->getBase()->IgnoreParenImpCasts());
    const auto *F = Base ? dyn_cast<FieldDecl>(Base->getDecl()) : nullptr;
    const auto *RD = dyn_cast_if_present<RecordDecl>(
        dyn_cast_if_present<const Decl *>(Owner));
    if (!F || K != SafeCContractKind::Invariant || !RD ||
        F->getParent()->getCanonicalDecl() != RD->getCanonicalDecl())
      return failLeaf(ASE, CErr::Form);
    if (F->getType()->isIncompleteArrayType())
      return failLeaf(Base, CErr::Flexible);
    const ConstantArrayType *CAT = Ctx.getAsConstantArrayType(F->getType());
    if (!CAT)
      return failLeaf(ASE, CErr::Form);
    QualType Elem = CAT->getElementType();
    if (Elem.isVolatileQualified() || Elem->isAtomicType())
      return failLeaf(Base, CErr::Volatile);
    if (!Elem->isIntegralOrEnumerationType())
      return failLeaf(ASE, CErr::Type);
    CLeaf L;
    L.K = CLeaf::Each;
    L.FD = F;
    return L;
  }

  std::optional<CLeaf> failLeaf(const Expr *E, CErr R) {
    fail(E, R);
    return std::nullopt;
  }
  bool fail(const Expr *E, CErr R) {
    if (Err == CErr::None) {
      Bad = E;
      Err = R;
    }
    return false;
  }

  /// Adds Factor * E to L and KA.
  bool lin(const Expr *E, int64_t Factor, Lin &L, int64_t &KA) {
    E = E->IgnoreParens();
    if (const auto *ICE = dyn_cast<ImplicitCastExpr>(E)) {
      switch (ICE->getCastKind()) {
      case CK_IntegralCast:
      case CK_LValueToRValue:
      case CK_NoOp:
      case CK_IntegralToBoolean:
        return lin(ICE->getSubExpr(), Factor, L, KA);
      case CK_AtomicToNonAtomic:
        return fail(ICE->getSubExpr()->IgnoreParens(), CErr::Volatile);
      default:
        return fail(E, CErr::Form);
      }
    }
    const auto *BO = dyn_cast<BinaryOperator>(E);
    if (BO && BO->isAdditiveOp())
      return lin(BO->getLHS(), Factor, L, KA) &&
             lin(BO->getRHS(), BO->getOpcode() == BO_Add ? Factor : -Factor, L,
                 KA);
    if (const auto *UO = dyn_cast<UnaryOperator>(E);
        UO && (UO->getOpcode() == UO_Minus || UO->getOpcode() == UO_Plus))
      return lin(UO->getSubExpr(),
                 UO->getOpcode() == UO_Minus ? -Factor : Factor, L, KA);
    const auto *DRE = dyn_cast<DeclRefExpr>(E);
    if (isa<IntegerLiteral, CharacterLiteral, UnaryExprOrTypeTraitExpr>(E) ||
        (DRE && isa<EnumConstantDecl>(DRE->getDecl())) ||
        (BO &&
         (BO->isMultiplicativeOp() || BO->isShiftOp() || BO->isBitwiseOp()))) {
      const bool Product = BO && BO->getOpcode() == BO_Mul;
      const std::optional<int64_t> Exact = Product ? exactly(E) : std::nullopt;
      if (Product && !Exact)
        for (auto [Times, Of] : {std::pair(BO->getLHS(), BO->getRHS()),
                                 std::pair(BO->getRHS(), BO->getLHS())})
          if (std::optional<int64_t> By = exactly(Times)) {
            int64_t Both;
            if (llvm::MulOverflow(Factor, *By, Both) ||
                std::abs(Both) > MostFactors)
              return fail(E, CErr::Big);
            return lin(Of, Both, L, KA);
          }
      const std::optional<llvm::APSInt> V =
          Exact ? llvm::APSInt::get(*Exact) : constant(E);
      if (!V || (Product && !Exact))
        return fail(E, V || (Product &&
                             (constant(BO->getLHS()) || constant(BO->getRHS())))
                           ? CErr::Big
                           : CErr::Form);
      if (V->isSigned() ? V->getSignificantBits() > 61
                        : V->getActiveBits() > 60)
        return fail(E, CErr::Big);
      int64_t Added;
      if (llvm::MulOverflow(Factor, V->getExtValue(), Added) ||
          llvm::AddOverflow(KA, Added, KA) ||
          KA == std::numeric_limits<int64_t>::min())
        return fail(E, CErr::Big);
      return true;
    }
    if (auto Lf = leaf(E)) {
      L.push_back({*Lf, Factor});
      if (Lf->K == CLeaf::Each)
        EachUses.push_back({*Lf, E});
      return true;
    }
    return fail(E, elementRange(E) ? CErr::RangePlace : CErr::Form);
  }
  /// The value of E, which names nothing, with its sums and products as
  /// mathematical integers: '0u - 1' is -1.
  std::optional<int64_t> exactly(const Expr *E) const {
    E = E->IgnoreParenImpCasts();
    int64_t Out;
    if (const auto *UO = dyn_cast<UnaryOperator>(E);
        UO && (UO->getOpcode() == UO_Minus || UO->getOpcode() == UO_Plus)) {
      const std::optional<int64_t> V = exactly(UO->getSubExpr());
      if (!V || llvm::MulOverflow(
                    *V, int64_t(UO->getOpcode() == UO_Minus ? -1 : 1), Out))
        return std::nullopt;
      return Out;
    }
    if (const auto *BO = dyn_cast<BinaryOperator>(E);
        BO && (BO->isAdditiveOp() || BO->getOpcode() == BO_Mul)) {
      const std::optional<int64_t> A = exactly(BO->getLHS());
      const std::optional<int64_t> B = A ? exactly(BO->getRHS()) : std::nullopt;
      if (!B || (BO->getOpcode() == BO_Mul   ? llvm::MulOverflow(*A, *B, Out)
                 : BO->getOpcode() == BO_Add ? llvm::AddOverflow(*A, *B, Out)
                                             : llvm::SubOverflow(*A, *B, Out)))
        return std::nullopt;
      return Out;
    }
    const std::optional<llvm::APSInt> V = constant(E);
    if (!V || (V->isSigned() ? V->getSignificantBits() > 61
                             : V->getActiveBits() > 60))
      return std::nullopt;
    return V->getExtValue();
  }
  std::optional<llvm::APSInt> constant(const Expr *E) const {
    return E->isValueDependent() ? std::nullopt
                                 : E->getIntegerConstantExpr(Ctx);
  }
};
} // namespace

/// The conditions of the attributes of kind A on D, read; false if one does
/// not read (it was reported where it was written).
template <typename A>
static bool readContracts(const ASTContext &Ctx, SafeCContractKind K,
                          ContractOwner D, CCond &Out,
                          llvm::SmallVectorImpl<CLeaf> &Terminated,
                          CExtra *Extra = nullptr) {
  llvm::SmallVector<const Expr *, 2> Conds;
  if (const auto *T = dyn_cast_if_present<const FunctionProtoType *>(D)) {
    FunctionType::FunctionTypeExtraAttributeInfo Info =
        T->getExtraAttributeInfo();
    if constexpr (std::is_same_v<A, SafeCPreAttr>)
      Conds.append(Info.SafeCPre.begin(), Info.SafeCPre.end());
    else if constexpr (std::is_same_v<A, SafeCPostAttr>)
      Conds.append(Info.SafeCPost.begin(), Info.SafeCPost.end());
  } else if (const auto *Dl = dyn_cast_if_present<const Decl *>(D)) {
    if constexpr (std::is_same_v<A, SafeCInvariantAttr>)
      for (const auto *At : Dl->specific_attrs<A>())
        Conds.push_back(At->getCond());
  }
  for (const Expr *Cond : Conds) {
    CondReader R(Ctx, K, D);
    if (!R.read(Cond, Out))
      return false;
    Terminated.append(R.Terminated);
    if (Extra) {
      Extra->TerminatedIfNonZero.append(R.TerminatedIfNonZero);
      Extra->IfNonZero.append(R.IfNonZero);
      Extra->HasWrites |= R.HasWrites;
      Extra->Writes.append(R.Writes);
      Extra->WritesZero.append(R.WritesZero);
      Extra->WritesGlobals.append(R.WritesGlobals);
      Extra->WritesRanges.append(R.WritesRanges);
      Extra->SumUses.append(R.SumUses);
    }
  }
  if (Extra) {
    llvm::sort(Extra->Writes);
    Extra->Writes.erase(llvm::unique(Extra->Writes), Extra->Writes.end());
    llvm::sort(Extra->WritesZero);
    Extra->WritesZero.erase(llvm::unique(Extra->WritesZero),
                            Extra->WritesZero.end());
    llvm::erase_if(Extra->WritesZero, [&](unsigned I) {
      return llvm::is_contained(Extra->Writes, I);
    });
  }
  return true;
}

void safec::libraryPost(const ASTContext &Ctx, const FunctionDecl *FD,
                        FnContracts &C) {
  std::optional<SafeCLibraryPost> Fact = safeCLibraryPost(Ctx, FD);
  if (!Fact)
    return;
  if (std::holds_alternative<SafeCLibraryByte>(*Fact)) {
    CLeaf R{CLeaf::Result, 0, nullptr};
    CCmp Lo, Hi;
    Lo.Atoms.push_back({{{R, -1}}, 1, false});
    Hi.Atoms.push_back({{{R, 1}}, 255, false});
    C.Post.push_back(Lo);
    C.Post.push_back(Hi);
    return;
  }
  const auto &F = std::get<SafeCLibraryCount>(*Fact);
  CLeaf R{CLeaf::Result, 0, nullptr}, N{CLeaf::Param, F.Count, nullptr};
  CCmp Cmp;
  Cmp.Atoms.push_back({{{R, 1}, {N, -1}}, 0, false});
  if (F.MinusOne)
    Cmp.Atoms.push_back({{{R, -1}}, 1, false});
  C.Post.push_back(Cmp);
}

FnContracts safec::readFnContracts(const ASTContext &Ctx, ContractOwner Owner) {
  FnContracts C;
  if (!readContracts<SafeCPreAttr>(Ctx, SafeCContractKind::Pre, Owner, C.Pre,
                                   C.PreTerminated)) {
    C.Pre.clear();
    C.PreTerminated.clear();
  }
  CExtra X;
  if (readContracts<SafeCPostAttr>(Ctx, SafeCContractKind::Post, Owner, C.Post,
                                   C.PostTerminated, &X)) {
    C.PostTerminatedIfNonZero = X.TerminatedIfNonZero;
    C.PostIfNonZero = X.IfNonZero;
    C.HasWrites = X.HasWrites;
    C.Writes = X.Writes;
    C.WritesZero = X.WritesZero;
    C.WritesGlobals = X.WritesGlobals;
    C.WritesRanges = X.WritesRanges;
    C.PostSumUses = X.SumUses;
  } else {
    C.Post.clear();
    C.PostTerminated.clear();
  }
  return C;
}

const ValueDecl *safec::calleeNamed(const CallExpr *CE) {
  if (const FunctionDecl *FD = CE->getDirectCallee())
    return FD;
  const Expr *E = CE->getCallee();
  for (;;) {
    E = E->IgnoreParenImpCasts();
    const auto *UO = dyn_cast<UnaryOperator>(E);
    if (!UO || UO->getOpcode() != UO_Deref)
      break;
    E = UO->getSubExpr();
  }
  if (const auto *DRE = dyn_cast<DeclRefExpr>(E))
    return DRE->getDecl();
  if (const auto *ME = dyn_cast<MemberExpr>(E))
    return ME->getMemberDecl();
  return nullptr;
}

CCond safec::invariantOf(const ASTContext &Ctx, const RecordDecl *RD) {
  CCond C;
  RD = RD ? RD->getDefinition() : nullptr;
  if (!RD || !RD->hasAttr<SafeCInvariantAttr>())
    return C;
  llvm::SmallVector<CLeaf, 1> NoTerminated;
  if (!readContracts<SafeCInvariantAttr>(Ctx, SafeCContractKind::Invariant, RD,
                                         C, NoTerminated))
    C.clear();
  return C;
}

bool safec::invariantUses(const CCond &C, CLeaf::Kind K, const FieldDecl *FD) {
  CLeaf L;
  L.K = K;
  L.FD = FD;
  return llvm::any_of(C, [&](const CCmp &Cmp) { return Cmp.uses(L); });
}

bool safec::satisfies(
    const CCond &C,
    llvm::function_ref<std::optional<llvm::APInt>(const CLeaf &)> ValueOf) {
  constexpr unsigned Bits = 128;
  return llvm::all_of(C, [&](const CCmp &Cmp) {
    return llvm::all_of(Cmp.Atoms, [&](const CAtom &A) {
      llvm::APInt Sum(Bits, 0);
      for (const CTerm &T : A.Terms) {
        const std::optional<llvm::APInt> V = ValueOf(T.Of);
        if (!V)
          return false;
        Sum += *V * llvm::APInt(Bits, T.Times, /*isSigned=*/true);
      }
      const llvm::APInt By(Bits, A.C, /*isSigned=*/true);
      return A.NE ? Sum != By : Sum.sle(By);
    });
  });
}

bool safec::zeroSatisfies(const CCond &C) {
  return satisfies(C, [](const CLeaf &) { return llvm::APInt(128, 0); });
}

bool safec::readsNoMemory(const Expr *E) {
  E = E->IgnoreParens();
  auto ChildrenReadNoMemory = [&] {
    return llvm::all_of(E->children(), [](const Stmt *C) {
      return !C || (isa<Expr>(C) && readsNoMemory(cast<Expr>(C)));
    });
  };
  if (const auto *L = dyn_cast<InitListExpr>(E))
    return llvm::all_of(L->inits(), readsNoMemory) &&
           (!L->hasArrayFiller() || readsNoMemory(L->getArrayFiller()));
  if (isa<ImplicitValueInitExpr, IntegerLiteral, CharacterLiteral,
          FloatingLiteral>(E))
    return true;
  if (const auto *CE = dyn_cast<CastExpr>(E)) {
    if (CE->getCastKind() == CK_ArrayToPointerDecay)
      if (const auto *DRE =
              dyn_cast<DeclRefExpr>(CE->getSubExpr()->IgnoreParens()))
        return isa<VarDecl>(DRE->getDecl()) &&
               DRE->getType()->isConstantArrayType();
    const auto *EC = dyn_cast<ExplicitCastExpr>(CE);
    return (!EC || !EC->getTypeAsWritten()->isVariablyModifiedType()) &&
           readsNoMemory(CE->getSubExpr());
  }
  if (const auto *TE = dyn_cast<UnaryExprOrTypeTraitExpr>(E))
    return !TE->getTypeOfArgument()->isVariablyModifiedType();
  if (const auto *DRE = dyn_cast<DeclRefExpr>(E))
    return isa<EnumConstantDecl>(DRE->getDecl()) ||
           (isa<VarDecl>(DRE->getDecl()) && DRE->getType()->isScalarType() &&
            !DRE->getType().isVolatileQualified());
  if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E))
    return OVE->getSourceExpr() && readsNoMemory(OVE->getSourceExpr());
  if (const auto *BO = dyn_cast<BinaryOperator>(E))
    return !BO->isAssignmentOp() && ChildrenReadNoMemory();
  if (const auto *UO = dyn_cast<UnaryOperator>(E))
    return !UO->isIncrementDecrementOp() && UO->getOpcode() != UO_Deref &&
           UO->getOpcode() != UO_AddrOf && ChildrenReadNoMemory();
  if (isa<ConditionalOperator, BoundsCheckExpr, MaterializeSequenceExpr,
          AssumptionExpr, BoundsSafetyPointerPromotionExpr, GetBoundExpr>(E))
    return ChildrenReadNoMemory();
  return false;
}

llvm::SmallVector<const VarDecl *, 2> safec::setAgainByGoto(const Stmt *Body) {
  struct Finder : RecursiveASTVisitor<Finder> {
    struct Local {
      const VarDecl *VD;
      size_t FirstLabel, LabelsBefore;
      bool SetAgain = false;
    };
    llvm::SmallVector<const LabelDecl *, 4> Labels;
    llvm::SmallVector<Local, 4> Locals;
    llvm::SmallPtrSet<const Decl *, 8> AddressTaken;
    size_t LabelsBeforeBlock = 0;

    bool TraverseCompoundStmt(CompoundStmt *CS) {
      llvm::SaveAndRestore<size_t> Outer(LabelsBeforeBlock, Labels.size());
      return RecursiveASTVisitor::TraverseCompoundStmt(CS);
    }

    bool VisitLabelStmt(LabelStmt *LS) {
      Labels.push_back(LS->getDecl());
      return true;
    }
    bool VisitVarDecl(VarDecl *VD) {
      const QualType T = VD->getType();
      if (VD->hasLocalStorage() && VD->getInit() &&
          (T->isRecordType() || T->isArrayType()) &&
          !readsNoMemory(VD->getInit()))
        Locals.push_back({VD, LabelsBeforeBlock, Labels.size()});
      return true;
    }
    bool VisitGotoStmt(GotoStmt *GS) {
      for (Local &L : Locals)
        L.SetAgain |=
            llvm::is_contained(llvm::ArrayRef(Labels).slice(
                                   L.FirstLabel, L.LabelsBefore - L.FirstLabel),
                               GS->getLabel());
      return true;
    }
    bool VisitUnaryOperator(UnaryOperator *UO) {
      if (UO->getOpcode() == UO_AddrOf)
        takeAddress(UO->getSubExpr());
      return true;
    }
    bool VisitImplicitCastExpr(ImplicitCastExpr *ICE) {
      if (ICE->getCastKind() == CK_ArrayToPointerDecay)
        takeAddress(ICE->getSubExpr());
      return true;
    }
    void takeAddress(const Expr *E) {
      while (true) {
        E = E->IgnoreParenImpCasts();
        if (const auto *ME = dyn_cast<MemberExpr>(E); ME && !ME->isArrow())
          E = ME->getBase();
        else if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(E))
          E = ASE->getBase();
        else
          break;
      }
      if (const auto *DRE = dyn_cast<DeclRefExpr>(E))
        AddressTaken.insert(DRE->getDecl());
    }
  } Found;
  Found.TraverseStmt(const_cast<Stmt *>(Body));
  llvm::SmallVector<const VarDecl *, 2> Out;
  for (const Finder::Local &L : Found.Locals)
    if (L.SetAgain && Found.AddressTaken.contains(L.VD))
      Out.push_back(L.VD);
  return Out;
}

llvm::SmallVector<ListedElement, 8>
safec::listedElements(const InitListExpr *List) {
  llvm::SmallVector<ListedElement, 8> Elements;
  for (const Expr *Init : List->inits()) {
    const auto *Embed =
        Init ? dyn_cast<EmbedExpr>(Init->IgnoreParenImpCasts()) : nullptr;
    if (!Embed) {
      Elements.push_back({Init, std::nullopt});
      continue;
    }
    for (unsigned I = 0; I < Embed->getDataElementCount(); ++I)
      Elements.push_back({Init, Embed->getDataStringLiteral()->getCodeUnit(
                                    Embed->getStartingElementPos() + I)});
  }
  return Elements;
}

bool safec::hasCheckedRestrict(const FunctionDecl *FD) {
  return !FD->isExternallyVisible() &&
         llvm::any_of(FD->getFirstDecl()->parameters(),
                      [](const ParmVarDecl *P) {
                        return P->getType()->isPointerType() &&
                               P->getType().isRestrictQualified();
                      });
}

const Expr *safec::writtenLValue(const Expr *E) {
  if (const auto *BO = dyn_cast<BinaryOperator>(E); BO && BO->isAssignmentOp())
    return BO->getLHS();
  if (const auto *UO = dyn_cast<UnaryOperator>(E);
      UO && UO->isIncrementDecrementOp())
    return UO->getSubExpr();
  return nullptr;
}

const Expr *safec::readLValue(const Expr *E) {
  if (const auto *C = dyn_cast<ImplicitCastExpr>(E);
      C && C->getCastKind() == CK_LValueToRValue)
    return C->getSubExpr();
  return writtenLValue(E);
}

std::string safec::spelled(const ASTContext &Ctx, const Expr *E) {
  const SourceManager &SM = Ctx.getSourceManager();
  if (const auto *ME = dyn_cast<MemberExpr>(E->IgnoreParenImpCasts());
      ME && ME->getMemberLoc().isInvalid())
    return spelled(Ctx, ME->getBase()) + (ME->isArrow() ? "->" : ".") +
           ME->getMemberDecl()->getNameAsString();
  if (isa<EmbedExpr>(E->IgnoreParenImpCasts()))
    return "#embed";
  SourceRange R = E->getSourceRange();
  if (R.isValid() && !R.getBegin().isMacroID() && !R.getEnd().isMacroID()) {
    StringRef T = Lexer::getSourceText(CharSourceRange::getTokenRange(R), SM,
                                       Ctx.getLangOpts());
    if (!T.empty() && T.size() < 60)
      return T.str();
  }
  std::string Out;
  llvm::raw_string_ostream OS(Out);
  E->printPretty(OS, nullptr, Ctx.getPrintingPolicy());
  return Out;
}

std::string safec::spelledOperand(const ASTContext &Ctx, const Expr *E) {
  const Expr *Inner = E->IgnoreImpCasts();
  const auto *BO = dyn_cast<BinaryOperator>(Inner);
  const bool Loose = isa<AbstractConditionalOperator>(Inner) ||
                     (BO && !BO->isMultiplicativeOp() && !BO->isAdditiveOp() &&
                      !BO->isShiftOp());
  return Loose ? "(" + spelled(Ctx, E) + ")" : spelled(Ctx, E);
}

bool safec::isRepeatable(const ASTContext &Ctx, const Expr *E) {
  E = safeCAsWritten(E);
  if (E->isGLValue() &&
      (E->getType().isVolatileQualified() || E->getType()->isAtomicType() ||
       E->refersToBitField() || safeCThreadVariable(E)))
    return false;
  if (isa<DeclRefExpr>(E) ||
      (!E->isValueDependent() && E->isIntegerConstantExpr(Ctx)))
    return true;
  if (const auto *From = dyn_cast<TerminatedByFromIndexableExpr>(E))
    return isRepeatable(Ctx, From->getPointer());
  if (const auto *CE = dyn_cast<CallExpr>(E)) {
    const FunctionDecl *FD = CE->getDirectCallee();
    return FD && FD->getIdentifier() && FD->getName() == "strlen" &&
           isWrittenByLibrary(Ctx, FD) && CE->getNumArgs() == 1 &&
           isRepeatable(Ctx, CE->getArg(0));
  }
  if (const auto *ME = dyn_cast<MemberExpr>(E))
    return isRepeatable(Ctx, ME->getBase());
  if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(E))
    return isRepeatable(Ctx, ASE->getBase()) &&
           isRepeatable(Ctx, ASE->getIdx());
  const auto *UO = dyn_cast<UnaryOperator>(E);
  return UO && UO->getOpcode() == UO_Deref &&
         isRepeatable(Ctx, UO->getSubExpr());
}

std::string
safec::renderCond(const ASTContext &Ctx, const Expr *E, ContractOwner Owner,
                  SafeCContractKind K,
                  llvm::function_ref<std::string(const CLeaf &)> Leaf,
                  bool Negate) {
  CondReader R(Ctx, K, Owner);
  std::function<std::string(const Expr *, bool)> Go = [&](const Expr *E,
                                                          bool Top) {
    if (const auto *PE = dyn_cast<ParenExpr>(E))
      return "(" + Go(PE->getSubExpr(), false) + ")";
    if (const auto Range = elementRange(E))
      if (const auto Of = elementOfParam(E))
        return Leaf({CLeaf::Pointee, Of->Param->getFunctionScopeIndex(),
                     Of->Field}) +
               "[" + Go(Range->Lo, false) + " ... " + Go(Range->Hi, false) +
               "]";
    if (const auto *ICE = dyn_cast<ImplicitCastExpr>(E))
      return Go(ICE->getSubExpr(), Top);
    if (const auto *BO = dyn_cast<BinaryOperator>(E)) {
      BinaryOperatorKind Op = BO->getOpcode();
      if (Top && Negate && BO->isComparisonOp())
        Op = BinaryOperator::negateComparisonOp(Op);
      return Go(BO->getLHS(), false) + " " +
             BinaryOperator::getOpcodeStr(Op).str() + " " +
             Go(BO->getRHS(), false);
    }
    if (const auto *UO = dyn_cast<UnaryOperator>(E))
      return UnaryOperator::getOpcodeStr(UO->getOpcode()).str() +
             Go(UO->getSubExpr(), false);
    if (const auto *DRE = dyn_cast<DeclRefExpr>(E);
        (DRE && !isa<EnumConstantDecl>(DRE->getDecl())) ||
        isa<ArraySubscriptExpr, MemberExpr>(E) ||
        (isa<UnaryOperator>(E) &&
         cast<UnaryOperator>(E)->getOpcode() == UO_Deref))
      if (auto L = E->getType()->isPointerType() ? R.name(E) : R.leaf(E)) {
        std::string T = Leaf(*L);
        std::string Plain = T;
        for (size_t P; (P = Plain.find("->")) != std::string::npos;)
          Plain.erase(P, 2);
        if (Plain.find_first_of(" +-*/%<>=!&|^?:,") != std::string::npos)
          return "(" + T + ")";
        return T;
      }
    return spelled(Ctx, E);
  };
  return Go(E, true);
}

std::string
safec::checkFor(const ASTContext &Ctx, const CCmp &Cmp, unsigned Atom,
                ContractOwner Owner, SafeCContractKind K,
                llvm::function_ref<std::string(const CLeaf &)> Leaf) {
  bool Arith = false;
  std::function<void(const Expr *)> Scan = [&](const Expr *E) {
    E = E->IgnoreParenImpCasts();
    if (const auto *BO = dyn_cast<BinaryOperator>(E)) {
      Arith |= BO->isAdditiveOp();
      Scan(BO->getLHS());
      Scan(BO->getRHS());
    } else if (const auto *UO = dyn_cast<UnaryOperator>(E)) {
      Arith = true;
      Scan(UO->getSubExpr());
    }
  };
  Scan(Cmp.Src);
  if (!Arith || Atom >= Cmp.Atoms.size())
    return renderCond(Ctx, Cmp.Src, Owner, K, Leaf, /*Negate=*/true);
  const CAtom &A = Cmp.Atoms[Atom];
  auto Side = [&](const CLeaf &L) {
    std::string T = Leaf(L);
    std::string Plain = T;
    for (size_t P; (P = Plain.find("->")) != std::string::npos;)
      Plain.erase(P, 2);
    return Plain.find_first_of(" +-*/%<>=!&|^?:,") == std::string::npos
               ? T
               : "(" + T + ")";
  };
  std::string C = std::to_string(A.C), MinusC = std::to_string(-A.C);
  llvm::SmallVector<std::string, 2> Added, Subtracted;
  for (const CTerm &T : A.Terms) {
    if (std::abs(T.Times) != 1)
      return renderCond(Ctx, Cmp.Src, Owner, K, Leaf, /*Negate=*/true);
    (T.Times == 1 ? Added : Subtracted).push_back(Side(T.Of));
  }
  if (Added.size() == 1 && Subtracted.empty())
    return Added[0] + (A.NE ? " == " : " > ") + C;
  if (Added.empty() && Subtracted.size() == 1)
    return Subtracted[0] + (A.NE ? " == " : " < ") + MinusC;
  if (Subtracted.size() != 1 || (Added.size() > 1 && (A.NE || A.C > 0)))
    return renderCond(Ctx, Cmp.Src, Owner, K, Leaf, /*Negate=*/true);
  std::string X = Added[0], Y = Subtracted[0];
  if (A.NE)
    return X + " == " + Y + (A.C ? (A.C > 0 ? " + " + C : " - " + MinusC) : "");
  if (Added.size() == 1 && A.C >= 0)
    return X + " > " + Y + (A.C ? " + " + C : "");
  if (A.C < 0)
    Added.insert(Added.begin(), MinusC);
  std::string Test, Left = Y;
  for (const std::string &Part : llvm::ArrayRef(Added).drop_back()) {
    Test += Left + " < " + Part + " || ";
    Left += " - " + Part;
  }
  return Test + Added.back() + " > " + Left;
}

static std::string srcText(Sema &S, const Expr *E) {
  const SourceManager &SM = S.getSourceManager();
  SourceRange R = E->getSourceRange();
  if (R.isValid()) {
    CharSourceRange CR = Lexer::makeFileCharRange(
        CharSourceRange::getTokenRange(R), SM, S.getLangOpts());
    if (CR.isInvalid())
      CR = CharSourceRange::getTokenRange(
          SM.getExpansionRange(R.getBegin()).getBegin(),
          SM.getExpansionRange(R.getEnd()).getEnd());
    StringRef T = Lexer::getSourceText(CR, SM, S.getLangOpts());
    if (!T.empty() && T.size() < 80)
      return T.str();
  }
  std::string Out;
  llvm::raw_string_ostream OS(Out);
  E->printPretty(OS, nullptr, S.getASTContext().getPrintingPolicy());
  return Out;
}

/// What the struct's _Invariant says of each element of the array makes Range
/// true.
static bool invariantImplies(const ASTContext &Ctx, const CRange &Range) {
  const std::optional<llvm::APSInt> Bound =
      Range.Bound->getIntegerConstantExpr(Ctx);
  if (!Bound || Bound->getSignificantBits() > 63)
    return false;
  const auto *Array =
      cast<FieldDecl>(cast<MemberExpr>(Range.Of.Array)->getMemberDecl());
  std::optional<int64_t> Lo, Hi;
  for (const CCmp &Cmp : invariantOf(Ctx, Array->getParent()))
    for (const CAtom &A : Cmp.Atoms) {
      if (A.NE || A.Terms.size() != 1 || A.Terms[0].Of.K != CLeaf::Each ||
          A.Terms[0].Of.FD->getCanonicalDecl() != Array->getCanonicalDecl())
        continue;
      if (A.Terms[0].Times == 1)
        Hi = Hi ? std::min(*Hi, A.C) : A.C;
      else if (A.Terms[0].Times == -1)
        Lo = Lo ? std::max(*Lo, -A.C) : -A.C;
    }
  const int64_t With = Bound->getExtValue();
  switch (Range.Kind) {
  case BO_LT:
    return Hi && *Hi < With;
  case BO_LE:
    return Hi && *Hi <= With;
  case BO_GT:
    return Lo && *Lo > With;
  case BO_GE:
    return Lo && *Lo >= With;
  case BO_NE:
    return (Hi && *Hi < With) || (Lo && *Lo > With);
  default:
    return Lo && Hi && *Lo == With && *Hi == With;
  }
}

bool clang::checkSafeCContractAttr(Sema &S, Decl *D, SafeCContractKind K,
                                   Expr *Cond) {
  if (K != SafeCContractKind::Invariant && K != SafeCContractKind::Loop &&
      !protoOf(D)) {
    S.SafeCDiag(Cond->getExprLoc(), "contract-target");
    return false;
  }
  CondReader R(S.getASTContext(), K, D);
  CCond C;
  int Which = int(K);
  if (!R.read(Cond, C)) {
    const Expr *Bad = R.Bad ? R.Bad : Cond;
    switch (R.Err) {
    case CErr::Type:
      S.SafeCDiag(Bad->getExprLoc(), "contract-type") << srcText(S, Bad);
      break;
    case CErr::BitField:
    case CErr::Volatile:
    case CErr::Flexible:
    case CErr::Guarded:
    case CErr::MayBeNull:
      S.SafeCDiag(Bad->getExprLoc(), "contract-field")
          << srcText(S, Bad) << Which
          << (R.Err == CErr::Volatile    ? 1
              : R.Err == CErr::Flexible  ? 2
              : R.Err == CErr::Guarded   ? 3
              : R.Err == CErr::MayBeNull ? 4
                                         : 0);
      break;
    case CErr::EachNotConst:
      S.SafeCDiag(Bad->getExprLoc(), "contract-each")
          << srcText(S, Bad)
          << cast<DeclRefExpr>(cast<ArraySubscriptExpr>(Bad)
                                   ->getBase()
                                   ->IgnoreParenImpCasts())
                 ->getDecl()
                 ->getName();
      break;
    case CErr::RangeOf:
    case CErr::RangeInStruct:
    case CErr::RangePlace:
    case CErr::RangeAgain:
      S.SafeCDiag(Bad->getExprLoc(), "contract-range")
          << srcText(S, Bad) << int(R.Err) - int(CErr::RangeOf);
      break;
    case CErr::Big:
      S.SafeCDiag(Bad->getExprLoc(), "contract-big") << srcText(S, Bad);
      break;
    case CErr::Writes:
    case CErr::WritesZero:
      S.SafeCDiag(Bad->getExprLoc(), "contract-writes")
          << int(R.Err == CErr::WritesZero);
      break;
    case CErr::WritesThread:
      S.SafeCDiag(Bad->getExprLoc(), "contract-writes-thread");
      break;
    case CErr::Unused:
      S.SafeCDiag(Bad->getExprLoc(), "contract-unused") << Which;
      break;
    default:
      S.SafeCDiag(Bad->getExprLoc(), "contract-cond")
          << srcText(S, Bad) << Which;
      break;
    }
    return false;
  }
  if (auto P = protoOf(D)) {
    bool UsesResult = llvm::any_of(C, [](const CCmp &Cmp) {
      return Cmp.uses(CLeaf{CLeaf::Result, 0, nullptr});
    });
    if (UsesResult && !P->Ret->isIntegralOrEnumerationType()) {
      S.SafeCDiag(Cond->getExprLoc(), "contract-return-type")
          << cast<NamedDecl>(D);
      return false;
    }
  }
  if (const auto *FD = dyn_cast_if_present<FunctionDecl>(D)) {
    if (K == SafeCContractKind::Pre && FD->isMain()) {
      S.SafeCDiag(Cond->getExprLoc(), "contract-main");
      return false;
    }
  }
  for (const CRange &Range : R.Ranges)
    if (invariantImplies(S.getASTContext(), Range))
      S.Diag(Range.Src->getExprLoc(), diag::warn_safe_c_redundant_range)
          << srcText(S, Range.Src);
  return true;
}

const RecordDecl *clang::safeCInvariantIn(const ASTContext &Ctx, QualType T) {
  while (true) {
    if (const ArrayType *AT = Ctx.getAsArrayType(T))
      T = AT->getElementType();
    else if (const auto *At = T->getAs<AtomicType>())
      T = At->getValueType();
    else
      break;
  }
  const RecordDecl *RD = T->getAsRecordDecl();
  RD = RD ? RD->getDefinition() : nullptr;
  if (!RD)
    return nullptr;
  if (RD->hasAttr<SafeCInvariantAttr>())
    return RD;
  for (const FieldDecl *F : RD->fields())
    if (const RecordDecl *In = safeCInvariantIn(Ctx, F->getType()))
      return In;
  return nullptr;
}

const RecordDecl *clang::safeCInvariantZeroFails(const ASTContext &Ctx,
                                                 QualType T) {
  while (true) {
    if (const ArrayType *AT = Ctx.getAsArrayType(T))
      T = AT->getElementType();
    else if (const auto *At = T->getAs<AtomicType>())
      T = At->getValueType();
    else
      break;
  }
  const RecordDecl *RD = T->getAsRecordDecl();
  RD = RD ? RD->getDefinition() : nullptr;
  if (!RD || !safeCInvariantIn(Ctx, T))
    return nullptr;
  if (RD->hasAttr<SafeCInvariantAttr>() && !zeroSatisfies(invariantOf(Ctx, RD)))
    return RD;
  for (const FieldDecl *F : RD->fields()) {
    if (const RecordDecl *In = safeCInvariantZeroFails(Ctx, F->getType()))
      return In;
    if (RD->isUnion())
      break;
  }
  return nullptr;
}

bool clang::checkSafeCInvariantZero(Sema &S, SourceLocation Loc, QualType T) {
  const ASTContext &Ctx = S.getASTContext();
  const RecordDecl *RD = safeCInvariantZeroFails(Ctx, T);
  if (!RD)
    return true;
  const CCmp *Bad = nullptr;
  CCond C = invariantOf(Ctx, RD);
  for (const CCmp &Cmp : C)
    if (!zeroSatisfies(CCond{Cmp}))
      Bad = &Cmp;
  S.SafeCDiag(Loc, "invariant-zero")
      << Ctx.getCanonicalTagType(RD)
      << (Bad && Bad->Src ? srcText(S, Bad->Src) : std::string("?"));
  if (Bad && Bad->Src)
    S.SafeCDiag(Bad->Src->getExprLoc(), "invariant-note");
  return false;
}

std::optional<SafeCLibraryPost>
clang::safeCLibraryPost(const ASTContext &Ctx, const FunctionDecl *FD) {
  if (!FD->getIdentifier() || !FD->isExternC() ||
      !FD->getReturnType()->isIntegerType())
    return std::nullopt;
  struct Fact {
    const char *Name;
    unsigned NParams, Count;
    bool MinusOne;
  };
  static const Fact Facts[] = {
      {"read", 3, 2, true},     {"pread", 4, 2, true},  {"recv", 4, 2, true},
      {"recvfrom", 6, 2, true}, {"fread", 4, 2, false}, {"fwrite", 4, 2, false},
      {"strnlen", 2, 1, false},
  };
  static const std::pair<const char *, unsigned> Bytes[] = {
      {"getc", 1},
      {"fgetc", 1},
      {"getchar", 0},
      {"getc_unlocked", 1},
      {"getchar_unlocked", 0},
  };
  for (auto [Name, NParams] : Bytes) {
    if (FD->getName() != Name || FD->getNumParams() != NParams ||
        !Ctx.hasSameType(FD->getReturnType(), Ctx.IntTy))
      continue;
    return SafeCLibraryByte{};
  }
  for (const Fact &F : Facts) {
    if (FD->getName() != F.Name || FD->getNumParams() != F.NParams ||
        !FD->getParamDecl(F.Count)->getType()->isUnsignedIntegerType())
      continue;
    return SafeCLibraryCount{F.Count, F.MinusOne};
  }
  return std::nullopt;
}

bool clang::safeCIsCtypeCall(const CallExpr *CE) {
  const FunctionDecl *FD = CE->getDirectCallee();
  if (!FD || !FD->getIdentifier() || !FD->isExternC() ||
      CE->getNumArgs() != 1 || FD->getNumParams() != 1 ||
      !FD->getParamDecl(0)->getType()->isSpecificBuiltinType(
          BuiltinType::Int) ||
      !FD->getReturnType()->isSpecificBuiltinType(BuiltinType::Int))
    return false;
  return llvm::is_contained({"isalnum", "isalpha", "isblank", "iscntrl",
                             "isdigit", "isgraph", "islower", "isprint",
                             "ispunct", "isspace", "isupper", "isxdigit",
                             "tolower", "toupper"},
                            FD->getName());
}

bool clang::safeCIsWidePointer(QualType T) {
  const auto *PT = T->getAs<PointerType>();
  return PT && !PT->hasRawPointerLayout();
}

bool clang::safeCIsInvariantValueField(const ASTContext &Ctx,
                                       const FieldDecl *FD) {
  return invariantUses(invariantOf(Ctx, FD->getParent()), CLeaf::Field, FD);
}

bool clang::safeCOwnershipChecked() {
  auto &Opts = llvm::cl::getRegisteredOptions();
  auto It = Opts.find("safe-c-ownership");
  return It != Opts.end() &&
         static_cast<llvm::cl::opt<bool> *>(It->second)->getValue();
}

bool clang::safeCIsInvariantEachField(const ASTContext &Ctx,
                                      const FieldDecl *FD) {
  return invariantUses(invariantOf(Ctx, FD->getParent()), CLeaf::Each, FD);
}

std::optional<std::pair<int64_t, int64_t>>
clang::safeCConstTableRange(const ASTContext &Ctx, const Expr *L,
                            SafeCTableRanges &Ranges) {
  const auto *ASE = dyn_cast<ArraySubscriptExpr>(L->IgnoreParens());
  if (!ASE || !ASE->getType()->isIntegralOrEnumerationType() ||
      !ASE->getType().isConstQualified() ||
      ASE->getType().isVolatileQualified())
    return std::nullopt;
  const auto *DRE =
      dyn_cast<DeclRefExpr>(ASE->getBase()->IgnoreParenImpCasts());
  const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
  if (!VD || !VD->hasGlobalStorage() || VD->isWeak())
    return std::nullopt;
  auto [It, New] = Ranges.try_emplace(VD);
  if (!New)
    return It->second;
  const VarDecl *InitDecl = nullptr;
  const auto *ILE =
      dyn_cast_or_null<InitListExpr>(VD->getAnyInitializer(InitDecl));
  const ConstantArrayType *CAT =
      ILE ? Ctx.getAsConstantArrayType(VD->getType()) : nullptr;
  if (!CAT)
    return std::nullopt;
  std::optional<int64_t> Lo, Hi;
  auto Include = [&](int64_t X) {
    Lo = Lo ? std::min(*Lo, X) : X;
    Hi = Hi ? std::max(*Hi, X) : X;
  };
  for (const Expr *Init : ILE->inits()) {
    Expr::EvalResult R;
    if (!Init->EvaluateAsInt(R, Ctx))
      return std::nullopt;
    const llvm::APSInt &X = R.Val.getInt();
    if (X.isSigned() ? X.getSignificantBits() > 62 : X.getActiveBits() > 61)
      return std::nullopt;
    Include(X.isSigned() ? X.getSExtValue() : int64_t(X.getZExtValue()));
  }
  if (CAT->getSize().ugt(ILE->getNumInits()))
    Include(0);
  if (Lo)
    It->second = std::make_pair(*Lo, *Hi);
  return It->second;
}

const Expr *clang::safeCAsWritten(const Expr *E) {
  while (true) {
    E = E->IgnoreParenImpCasts();
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E);
        OVE && OVE->getSourceExpr())
      E = OVE->getSourceExpr();
    else if (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(E))
      E = MSE->getWrappedExpr();
    else if (const auto *BCE = dyn_cast<BoundsCheckExpr>(E))
      E = BCE->getGuardedExpr();
    else if (const auto *PE = dyn_cast<BoundsSafetyPointerPromotionExpr>(E))
      E = PE->getPointer();
    else
      return E;
  }
}

const DeclRefExpr *clang::safeCThreadVariable(const Expr *L) {
  L = safeCAsWritten(L);
  while (const auto *ME = dyn_cast<MemberExpr>(L)) {
    if (ME->isArrow())
      return nullptr;
    L = safeCAsWritten(ME->getBase());
  }
  if (const auto *UO = dyn_cast<UnaryOperator>(L);
      UO && UO->getOpcode() == UO_Deref)
    if (const auto *CE = dyn_cast<CallExpr>(safeCAsWritten(UO->getSubExpr())))
      L = CE->getCallee()->IgnoreParenImpCasts();
  const auto *DRE = dyn_cast<DeclRefExpr>(L);
  return DRE && safec::threadVariable(DRE->getDecl()) ? DRE : nullptr;
}

bool clang::safeCIsInvariantField(const ASTContext &Ctx, const FieldDecl *FD) {
  return llvm::any_of(invariantOf(Ctx, FD->getParent()), [&](const CCmp &C) {
    return llvm::any_of(C.Atoms, [&](const CAtom &A) {
      return llvm::any_of(A.Terms,
                          [&](const CTerm &T) { return T.Of.FD == FD; });
    });
  });
}

void clang::noteSafeCInvariantBytes(Sema &S, SourceLocation Loc, QualType T) {
  if (const RecordDecl *RD = safeCInvariantIn(S.getASTContext(), T))
    S.SafeCDiag(Loc, "invariant-note-bytes")
        << S.getASTContext().getCanonicalTagType(RD);
}

static const Expr *boundArgument(const Stmt *C) {
  const auto *A = dyn_cast_or_null<Expr>(C);
  if (!A)
    return nullptr;
  const auto *OVE = dyn_cast<OpaqueValueExpr>(A->IgnoreImpCasts());
  return OVE ? OVE->getSourceExpr() : nullptr;
}

static void findUnsequenced(
    const Stmt *S,
    llvm::function_ref<std::optional<std::string>(const Expr *)> Place,
    llvm::function_ref<bool(const std::string &, const std::string &)> Overlap,
    llvm::DenseSet<const OpaqueValueExpr *> &Bound, SafeCUnsequenced &Found) {
  if (!S)
    return;
  if (const auto *OVE = dyn_cast<OpaqueValueExpr>(S)) {
    if (Bound.insert(OVE).second)
      findUnsequenced(OVE->getSourceExpr(), Place, Overlap, Bound, Found);
    return;
  }
  for (const Stmt *C : S->children())
    findUnsequenced(C, Place, Overlap, Bound, Found);
  const auto *Call = dyn_cast<CallExpr>(S);
  const auto *E = dyn_cast<Expr>(S);
  const auto *BO = dyn_cast_or_null<BinaryOperator>(E);
  if (!E || isa<AbstractConditionalOperator, StmtExpr>(E) ||
      (BO && (BO->isLogicalOp() || BO->isCommaOp())))
    return;
  llvm::SmallVector<std::vector<std::pair<const Expr *, std::string>>, 4>
      Stores;
  llvm::SmallVector<std::vector<std::pair<const Expr *, std::string>>, 4> Reads;
  llvm::DenseSet<const OpaqueValueExpr *> Walked;
  for (const Stmt *C : E->children()) {
    auto &W = Stores.emplace_back();
    auto &R = Reads.emplace_back();
    std::function<void(const Stmt *)> Walk = [&](const Stmt *X) {
      if (!X)
        return;
      auto WalkBound = [&](auto OpaqueValues) {
        for (const OpaqueValueExpr *OVE : OpaqueValues)
          if (Walked.insert(OVE).second)
            Walk(OVE->getSourceExpr());
      };
      if (const auto *BC = dyn_cast<BoundsCheckExpr>(X))
        WalkBound(BC->opaquevalues());
      if (const auto *MS = dyn_cast<MaterializeSequenceExpr>(X);
          MS && MS->isBinding())
        WalkBound(
            llvm::make_range(MS->opaquevalues_begin(), MS->opaquevalues_end()));
      if (const auto *XE = dyn_cast<Expr>(X)) {
        if (auto K = Place(writtenLValue(XE)))
          W.push_back({XE, *K});
        if (auto K = Place(readLValue(XE)))
          R.push_back({XE, *K});
      }
      for (const Stmt *Y : X->children())
        Walk(Y);
    };
    const Expr *Argument = Call ? boundArgument(C) : nullptr;
    Walk(Argument ? Argument : C);
  }
  if (auto OwnKey = Place(writtenLValue(E)))
    for (const auto &Operand : Stores)
      for (const auto &[W, WK] : Operand)
        if (Overlap(*OwnKey, WK)) {
          Found.Stores.insert(W);
          Found.Stores.insert(E);
        }
  for (size_t I = 0; I < Stores.size(); ++I)
    for (size_t J = 0; J < Stores.size(); ++J) {
      if (I == J)
        continue;
      for (const auto &[W, WK] : Stores[I]) {
        for (const auto &[R, RK] : Reads[J])
          if (Overlap(WK, RK))
            Found.Reads.insert(R);
        for (const auto &[V, VK] : Stores[J])
          if (Overlap(WK, VK))
            Found.Stores.insert(W);
      }
    }
}

SafeCUnsequenced clang::safeCUnsequenced(
    const Stmt *S,
    llvm::function_ref<std::optional<std::string>(const Expr *)> Place,
    llvm::function_ref<bool(const std::string &, const std::string &)>
        Overlap) {
  SafeCUnsequenced Found;
  llvm::DenseSet<const OpaqueValueExpr *> Bound;
  findUnsequenced(S, Place, Overlap, Bound, Found);
  return Found;
}

/// The pointer E is a step from, or E.
static const Expr *steppedFrom(const Expr *E) {
  while (true) {
    E = safeCAsWritten(E);
    if (const auto *UO = dyn_cast<UnaryOperator>(E);
        UO && UO->isIncrementDecrementOp())
      E = UO->getSubExpr();
    else if (const auto *BO = dyn_cast<BinaryOperator>(E);
             BO && BO->isAdditiveOp() && BO->getType()->isPointerType())
      E = BO->getLHS()->getType()->isPointerType() ? BO->getLHS()
                                                   : BO->getRHS();
    else
      return E;
  }
}

static std::optional<WrittenPlace> writtenThrough(const Expr *Pointer);

static std::optional<WrittenPlace> writtenAsLValue(const Expr *L) {
  llvm::SmallVector<const FieldDecl *, 2> Path;
  while (true) {
    L = safeCAsWritten(L);
    if (const auto *ME = dyn_cast<MemberExpr>(L)) {
      const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
      if (!FD)
        return std::nullopt;
      if (ME->isArrow())
        return writtenThrough(ME->getBase());
      if (FD->getParent()->isUnion())
        Path.clear();
      else
        Path.push_back(FD->getCanonicalDecl());
      L = ME->getBase();
    } else if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(L)) {
      const Expr *Base = safeCAsWritten(ASE->getBase());
      if (!Base->getType()->isArrayType())
        return writtenThrough(Base);
      Path.clear();
      L = Base;
    } else if (const auto *UO = dyn_cast<UnaryOperator>(L);
               UO && UO->getOpcode() == UO_Deref) {
      return writtenThrough(UO->getSubExpr());
    } else {
      break;
    }
  }
  const auto *DRE = dyn_cast<DeclRefExpr>(L);
  const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
  if (!VD)
    return std::nullopt;
  std::reverse(Path.begin(), Path.end());
  return WrittenPlace{VD->getCanonicalDecl(), std::move(Path), false};
}

static std::optional<WrittenPlace> writtenThrough(const Expr *Pointer) {
  const Expr *From = steppedFrom(Pointer);
  if (const auto *UO = dyn_cast<UnaryOperator>(From);
      UO && UO->getOpcode() == UO_AddrOf)
    return writtenAsLValue(UO->getSubExpr());
  if (From->getType()->isArrayType())
    return writtenAsLValue(From);
  const auto *DRE = dyn_cast<DeclRefExpr>(From);
  const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
  if (!VD)
    return std::nullopt;
  return WrittenPlace{VD->getCanonicalDecl(), {}, /*Pointee=*/true};
}

static void checkWrites(Sema &S, const FunctionDecl *FD) {
  ASTContext &Ctx = S.getASTContext();
  const FnContracts C = readFnContracts(Ctx, contractType(FD));
  if (!C.HasWrites)
    return;
  const Stmt *Bad = nullptr;
  const ParmVarDecl *NonZero = nullptr;
  auto InRange = [&](const ParmVarDecl *P) {
    return llvm::any_of(C.WritesRanges, [&](const ElementRange &R) {
      return elementOfParam(R.At)->Param->getFunctionScopeIndex() ==
             P->getFunctionScopeIndex();
    });
  };
  auto Unlisted = [&](const Stmt *At) {
    if (S.isInSafeCUnsafeRegion(At->getBeginLoc()))
      S.SafeCDiag(At->getBeginLoc(), "contract-writes-body") << FD;
    else
      Bad = At;
  };
  auto Listed = [&](const ParmVarDecl *P, bool Zero) {
    unsigned I = P->getFunctionScopeIndex();
    return llvm::is_contained(C.Writes, I) ||
           (Zero && llvm::is_contained(C.WritesZero, I));
  };
  auto ListedGlobal = [&](const WrittenPlace &W) {
    return llvm::any_of(C.WritesGlobals, [&](const WrittenPlace &G) {
      return G.Root == W.Root && G.Pointee == W.Pointee &&
             G.Path.size() <= W.Path.size() &&
             std::equal(G.Path.begin(), G.Path.end(), W.Path.begin());
    });
  };
  auto Write = [&](const Stmt *At, const std::optional<WrittenPlace> &W,
                   bool Zero, bool StepsPointer) {
    if (!W) {
      Unlisted(At);
      return;
    }
    const auto *P = dyn_cast<ParmVarDecl>(W->Root);
    if (!W->Root->hasLocalStorage()) {
      const bool Repoints = !StepsPointer && !W->Pointee && W->Path.empty() &&
                            ListedGlobal({W->Root, {}, /*Pointee=*/true});
      if (Repoints || !ListedGlobal(*W))
        Unlisted(At);
    } else if (W->Root->getDeclContext() != FD) {
      Unlisted(At);
    } else if (!W->Pointee) {
      if (P && W->Path.empty() &&
          ((!StepsPointer && Listed(P, true)) || InRange(P)))
        Unlisted(At);
    } else if (P && !Listed(P, Zero) && Listed(P, true) &&
               !S.isInSafeCUnsafeRegion(At->getBeginLoc())) {
      NonZero = P;
    } else if (!P || !Listed(P, Zero)) {
      Unlisted(At);
    }
  };
  auto IsZero = [&](const Expr *R) {
    Expr::EvalResult Value;
    return !R->isValueDependent() && !R->HasSideEffects(Ctx) &&
           R->EvaluateAsInt(Value, Ctx) && Value.Val.getInt() == 0;
  };
  auto Store = [&](const Expr *L, const Expr *R, bool Plain) {
    if (const auto Of = elementOfParam(L);
        Of && Of->Param->getDeclContext() == FD && C.writesElementsOf(*Of))
      return;
    if (!safeCThreadVariable(L))
      Write(L, writtenAsLValue(L), Plain && IsZero(R), /*StepsPointer=*/!Plain);
  };
  std::function<void(const Stmt *)> Walk = [&](const Stmt *S0) {
    if (!S0 || Bad || NonZero)
      return;
    if (isa<GCCAsmStmt, MSAsmStmt, AtomicExpr, PseudoObjectExpr>(S0)) {
      Unlisted(S0);
      return;
    }
    if (const auto *BO = dyn_cast<BinaryOperator>(S0);
        BO && BO->isAssignmentOp())
      Store(BO->getLHS(), BO->getRHS(), BO->getOpcode() == BO_Assign);
    if (const auto *UO = dyn_cast<UnaryOperator>(S0);
        UO && UO->isIncrementDecrementOp())
      Store(UO->getSubExpr(), nullptr, false);
    if (const auto *CE = dyn_cast<CallExpr>(S0)) {
      const FunctionDecl *Callee = CE->getDirectCallee();
      const FunctionProtoType *Type = contractType(CE);
      const unsigned BuiltinID = CE->getBuiltinCallee();
      const bool CompilerBuiltin =
          BuiltinID && !Ctx.BuiltinInfo.isPredefinedLibFunction(BuiltinID);
      if ((!Type && !CompilerBuiltin) ||
          BuiltinID == Builtin::BI__builtin_safec_take) {
        Unlisted(CE);
        return;
      }
      const bool Zeros = (BuiltinID == Builtin::BI__builtin_memset ||
                          BuiltinID == Builtin::BImemset) &&
                         CE->getNumArgs() == 3 &&
                         IsZero(safeCAsWritten(CE->getArg(1)));
      if (CompilerBuiltin)
        for (unsigned I = 0; I < CE->getNumArgs(); ++I) {
          QualType T = Callee && I < Callee->getNumParams()
                           ? Callee->getParamDecl(I)->getType()
                           : CE->getArg(I)->getType();
          if (!T->isPointerType() || T->getPointeeType().isConstQualified())
            continue;
          Write(CE, writtenThrough(CE->getArg(I)), Zeros,
                /*StepsPointer=*/false);
        }
      if (!CompilerBuiltin) {
        const FnContracts CC = readFnContracts(Ctx, Type);
        if (!CC.HasWrites) {
          Unlisted(CE);
          return;
        }
        for (bool Zero : {false, true})
          for (unsigned I : Zero ? CC.WritesZero : CC.Writes) {
            const Expr *Arg = I < CE->getNumArgs() ? CE->getArg(I) : nullptr;
            if (Arg && Arg->isNullPointerConstant(
                           Ctx, Expr::NPC_ValueDependentIsNotNull))
              continue;
            Write(CE, Arg ? writtenThrough(Arg) : std::nullopt, Zero || Zeros,
                  /*StepsPointer=*/false);
          }
        for (const ElementRange &R : CC.WritesRanges) {
          const ParamField Of = *elementOfParam(R.At);
          const unsigned I = Of.Param->getFunctionScopeIndex();
          const Expr *Arg = I < CE->getNumArgs() ? CE->getArg(I) : nullptr;
          const auto *DRE =
              Arg ? dyn_cast<DeclRefExpr>(safeCAsWritten(Arg)) : nullptr;
          const auto *P = DRE ? dyn_cast<ParmVarDecl>(DRE->getDecl()) : nullptr;
          if (P && P->getDeclContext() == FD &&
              C.writesElementsOf({P, Of.Field}))
            continue;
          Write(CE, Arg ? writtenThrough(Arg) : std::nullopt, /*Zero=*/false,
                /*StepsPointer=*/false);
        }
        for (const WrittenPlace &G : CC.WritesGlobals)
          Write(CE, G, /*Zero=*/false,
                /*StepsPointer=*/false);
      }
    }
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(S0))
      Walk(OVE->getSourceExpr());
    for (const Stmt *Ch : S0->children())
      Walk(Ch);
  };
  Walk(FD->getBody());
  if (NonZero)
    S.SafeCDiag(FD->getLocation(), "contract-writes-zero")
        << FD << NonZero->getName();
  else if (Bad)
    S.SafeCDiag(Bad->getBeginLoc(), "contract-writes-body") << FD;
}

llvm::SmallVector<SafeCParamWrite, 1>
clang::safeCPostParamWrites(const ASTContext &Ctx, const FunctionDecl *FD) {
  const FnContracts C = readFnContracts(Ctx, contractType(FD));
  llvm::SmallVector<const ParmVarDecl *, 4> Named;
  auto Name = [&](const CLeaf &L) {
    if ((L.K == CLeaf::Param || L.K == CLeaf::Pointee) &&
        L.Idx < FD->getNumParams() &&
        !llvm::is_contained(Named, FD->getParamDecl(L.Idx)))
      Named.push_back(FD->getParamDecl(L.Idx));
  };
  for (const CLeaf &L : C.PostTerminated)
    Name(L);
  for (const CLeaf &L : C.PostTerminatedIfNonZero)
    Name(L);
  for (const CLeaf &L : C.PostSumUses)
    Name(L);
  for (const CCond *Said : {&C.Post, &C.PostIfNonZero})
    for (const CCmp &Cmp : *Said)
      for (const CAtom &A : Cmp.Atoms)
        for (const CTerm &T : A.Terms)
          Name(T.Of);
  if (Named.empty())
    return {};
  llvm::DenseMap<const ParmVarDecl *, SafeCParamWrite> First;
  auto Write = [&](const Expr *L, bool Address) {
    if (const auto *DRE = dyn_cast<DeclRefExpr>(L->IgnoreParens()))
      if (const auto *P = dyn_cast<ParmVarDecl>(DRE->getDecl()))
        First.try_emplace(P, SafeCParamWrite{P, DRE->getExprLoc(), Address});
  };
  llvm::DenseSet<const Stmt *> Seen;
  std::function<void(const Stmt *)> Walk = [&](const Stmt *X) {
    if (!X || !Seen.insert(X).second || isa<OffsetOfExpr, BlockExpr>(X))
      return;
    if (const auto *UE = dyn_cast<UnaryExprOrTypeTraitExpr>(X)) {
      if (UE->getKind() == UETT_SizeOf && UE->isArgumentType())
        for (const auto *AT =
                 dyn_cast<ArrayType>(UE->getArgumentType().getTypePtr());
             AT; AT = dyn_cast<ArrayType>(AT->getElementType().getTypePtr()))
          if (const auto *VAT = dyn_cast<VariableArrayType>(AT))
            Walk(VAT->getSizeExpr());
      return;
    }
    if (const auto *GSE = dyn_cast<GenericSelectionExpr>(X))
      return Walk(GSE->isResultDependent() ? nullptr : GSE->getResultExpr());
    if (const auto *CE = dyn_cast<ChooseExpr>(X))
      return Walk(CE->getChosenSubExpr());
    if (const auto *UO = dyn_cast<UnaryOperator>(X);
        UO && (UO->getOpcode() == UO_AddrOf || UO->isIncrementDecrementOp()))
      Write(UO->getSubExpr(), UO->getOpcode() == UO_AddrOf);
    if (const auto *BO = dyn_cast<BinaryOperator>(X);
        BO && BO->isAssignmentOp())
      Write(BO->getLHS(), false);
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(X))
      Walk(OVE->getSourceExpr());
    for (const Stmt *Y : X->children())
      Walk(Y);
  };
  Walk(FD->getBody());
  llvm::SmallVector<SafeCParamWrite, 1> Out;
  for (const ParmVarDecl *P : Named)
    if (auto It = First.find(P); It != First.end())
      Out.push_back(It->second);
  return Out;
}

void clang::checkSafeCContractBody(Sema &S, const FunctionDecl *FD) {
  checkWrites(S, FD);
  for (const SafeCParamWrite &W : safeCPostParamWrites(S.getASTContext(), FD))
    S.SafeCDiag(W.At, "contract-post-param")
        << W.Param << FD << (W.TakesAddress ? 1 : 0);
}
