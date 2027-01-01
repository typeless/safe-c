//===--- SemaSafeCReport.cpp - Safe C bounds errors -----------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// Records the core prover's verdicts for CodeGen, and writes an error for each
// check it did not prove, with the check to write in the source.
//
//===----------------------------------------------------------------------===//

#include "SemaSafeCReport.h"
#include "SemaSafeCBounds.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/ParentMap.h"
#include "clang/AST/SafeCTypes.h"
#include "clang/Basic/Builtins.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Sema/Sema.h"
#include "llvm/ADT/StringExtras.h"

using namespace clang;
using namespace clang::safec;
using namespace clang::safec::core;

namespace {

/// _Take(lv) where lv is a __counted_by field: lv, and the count fields the
/// take sets to 0 (a write to each): none if lv may be null, which any count
/// fits.
static const MemberExpr *
takenCounts(const CallExpr *CE,
            llvm::SmallVectorImpl<const FieldDecl *> *Counts = nullptr) {
  const FunctionDecl *FD = CE->getDirectCallee();
  if (!FD || FD->getBuiltinID() != Builtin::BI__builtin_safec_take ||
      CE->getNumArgs() != 1)
    return nullptr;
  const auto *ME = dyn_cast<MemberExpr>(CE->getArg(0)->IgnoreParens());
  const auto *CAT = ME ? ME->getType()->getAs<CountAttributedType>() : nullptr;
  if (!CAT || CAT->isOrNull())
    return nullptr;
  for (const TypeCoupledDeclRefInfo &I : CAT->dependent_decls())
    if (const auto *F = dyn_cast<FieldDecl>(I.getDecl()); F && Counts)
      Counts->push_back(F);
  return ME;
}

/// The node the CFG lists for a wrapper CodeGen checks before evaluating.
static const Stmt *triggerOf(const Expr *E) {
  while (true) {
    E = E->IgnoreParens();
    if (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(E))
      E = MSE->getWrappedExpr();
    else if (const auto *BCE = dyn_cast<BoundsCheckExpr>(E))
      E = BCE->getGuardedExpr();
    else if (const auto *PBCE = dyn_cast<PredefinedBoundsCheckExpr>(E))
      E = PBCE->getGuardedExpr();
    else if (const auto *FE = dyn_cast<FullExpr>(E))
      E = FE->getSubExpr();
    else
      return E;
  }
}

/// How the size of a pointer's bounds reads in the source.
struct HeldCount {
  std::string Text;
  int64_t ElementBytes;
};

/// The atom of an equality ('X <= Y', then 'Y <= X') that How says failed.
static unsigned failedAtom(Outcome How) {
  return How == Outcome::LowerFails ? 1 : 0;
}

/// The comparison C holds for Atom, if Atom is one.
static const CCmp *comparison(const CCond &C, const Expr *Atom) {
  if (!Atom)
    return nullptr;
  auto It = llvm::find_if(C, [&](const CCmp &Cmp) {
    return Cmp.Src == Atom->IgnoreParenImpCasts();
  });
  return It == C.end() ? nullptr : &*It;
}

/// The pointer or array E is, under casts and opaque values.
static const Expr *underCasts(const Expr *E) {
  while (true) {
    E = E->IgnoreParenCasts();
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E))
      E = OVE->getSourceExpr();
    else if (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(E))
      E = MSE->getWrappedExpr();
    else
      return E;
  }
}

/// A and B, in one expression, name the same place.
static bool samePlace(const Expr *A, const Expr *B) {
  A = underCasts(A);
  B = underCasts(B);
  if (A == B)
    return true;
  const auto *MA = dyn_cast<MemberExpr>(A), *MB = dyn_cast<MemberExpr>(B);
  if (MA && MB)
    return MA->getMemberDecl() == MB->getMemberDecl() &&
           samePlace(MA->getBase(), MB->getBase());
  const auto *DA = dyn_cast<DeclRefExpr>(A), *DB = dyn_cast<DeclRefExpr>(B);
  return DA && DB && DA->getDecl() == DB->getDecl();
}

class Reporter {
  Sema &S;
  ASTContext &Ctx;
  const Decl *D;
  const ParentMap &Parents;
  llvm::ArrayRef<ParmVarDecl *> Params;

public:
  Reporter(Sema &S, const Decl *D, const ParentMap &Parents)
      : S(S), Ctx(S.getASTContext()), D(D), Parents(Parents) {
    if (const auto *FD = dyn_cast<FunctionDecl>(D))
      Params = FD->parameters();
    else if (const auto *BD = dyn_cast<BlockDecl>(D))
      Params = BD->parameters();
  }

  void report(const Verdict &V);

  /// The named fields of RD in the order an initializer list holds them.
  static llvm::SmallVector<const FieldDecl *, 8>
  initFields(const RecordDecl *RD) {
    llvm::SmallVector<const FieldDecl *, 8> Fs;
    for (const FieldDecl *F : RD->fields())
      if (!F->isUnnamedBitField())
        Fs.push_back(F);
    return Fs;
  }

  /// A struct whose _Invariant the parts ILE leaves zero break, or null.
  const RecordDecl *zeroPartBreaks(const InitListExpr *ILE) const {
    for (const Expr *I : ILE->inits())
      if (isa<ImplicitValueInitExpr>(I))
        if (const RecordDecl *RD = safeCInvariantZeroFails(Ctx, I->getType()))
          return RD;
    if (ILE->hasArrayFiller())
      if (const RecordDecl *RD =
              safeCInvariantZeroFails(Ctx, ILE->getArrayFiller()->getType()))
        return RD;
    const RecordDecl *RD = ILE->getType()->getAsRecordDecl();
    if (!RD || RD->isUnion())
      return nullptr;
    auto Fs = initFields(RD);
    for (unsigned I = ILE->getNumInits(); I < Fs.size(); ++I)
      if (const RecordDecl *Zero =
              safeCInvariantZeroFails(Ctx, Fs[I]->getType()))
        return Zero;
    return nullptr;
  }

private:
  std::string text(const Expr *E) const { return spelled(Ctx, E); }

  std::string operandText(const Expr *E, bool Nested) const {
    const bool Compound =
        isa<BinaryOperator, AbstractConditionalOperator>(E) && Nested;
    return Compound ? "(" + text(E) + ")" : text(E);
  }
  /// The arithmetic of a count, whose operands may be a call's arguments.
  std::string countText(const Expr *E, bool Nested = false) const {
    E = E->IgnoreParenImpCasts();
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E);
        OVE && OVE->getSourceExpr())
      return operandText(OVE->getSourceExpr()->IgnoreParenImpCasts(), Nested);
    const auto *BO = dyn_cast<BinaryOperator>(E);
    if (!BO)
      return text(E);
    std::string Out = countText(BO->getLHS(), true) + " " +
                      BO->getOpcodeStr().str() + " " +
                      countText(BO->getRHS(), true);
    return Nested ? "(" + Out + ")" : Out;
  }

  int64_t bytesOf(QualType T) const {
    if (T.isNull() || T->isIncompleteType() || T->isFunctionType() ||
        T->isSizelessType() || T->isVoidType() || !T->isConstantSizeType())
      return 0;
    return Ctx.getTypeSizeInChars(T).getQuantity();
  }

  std::optional<HeldCount> heldCount(const Expr *P) const;
  std::optional<HeldCount>
  countOfUpper(const BoundsSafetyPointerPromotionExpr *PPE) const;

  /// '*Arg', or 'Arg->FD' where FD is set.
  std::string pointeeText(const Expr *Arg, const FieldDecl *FD) const {
    Arg = safeCAsWritten(Arg);
    const auto *UO = dyn_cast<UnaryOperator>(Arg);
    if (UO && UO->getOpcode() == UO_AddrOf)
      return text(UO->getSubExpr()) + (FD ? "." + FD->getNameAsString() : "");
    const bool Primary =
        isa<DeclRefExpr, MemberExpr, ArraySubscriptExpr, CallExpr>(Arg);
    const std::string P = Primary ? text(Arg) : "(" + text(Arg) + ")";
    return FD ? P + "->" + FD->getNameAsString() : "*" + P;
  }
  static bool names(const Stmt *X, unsigned Param) {
    const auto *DRE = dyn_cast<DeclRefExpr>(X);
    const auto *P = DRE ? dyn_cast<ParmVarDecl>(DRE->getDecl()) : nullptr;
    return (P && P->getFunctionScopeIndex() == Param) ||
           llvm::any_of(X->children(),
                        [&](const Stmt *Y) { return Y && names(Y, Param); });
  }
  /// Where the function leaves with the _Post of V not proven.
  SourceLocation leavesAt(const Verdict &V) const {
    if (!V.Exit)
      return Parents.getParentIgnoreParens(V.E)->getBeginLoc();
    return isa<ReturnStmt>(V.Exit) ? V.Exit->getBeginLoc()
                                   : V.Exit->getEndLoc();
  }
  void reportContract(const Verdict &V);
  /// A conjunct that is no comparison: '_Terminated(p)', or 'return == 0 ||
  /// _Terminated(p)'. Any other is a condition Sema refused where it is
  /// written, reported here only where no error stops the compilation.
  void reportConjunct(const Verdict &V);

  /// The field an invariant write writes, and its value after.
  struct InvWriteInfo {
    const MemberExpr *ME = nullptr;
    /// The field written, an invariant names; ME's own field, except for
    /// _Take, which writes ME's count fields (all of Counts, to 0).
    const FieldDecl *FD = nullptr;
    const FieldDecl *Self = nullptr;
    llvm::SmallVector<const FieldDecl *, 2> Counts;
    const ArraySubscriptExpr *Element = nullptr;
  };
  InvWriteInfo invWriteOf(const Expr *E) {
    InvWriteInfo I;
    if (const auto *CE = dyn_cast<CallExpr>(E)) {
      I.ME = takenCounts(CE, &I.Counts);
      I.Self = cast<FieldDecl>(I.ME->getMemberDecl());
      for (const FieldDecl *F : I.Counts)
        if (safeCIsInvariantValueField(Ctx, F)) {
          I.FD = F;
          break;
        }
      return I;
    }
    const Expr *L = isa<BinaryOperator>(E)
                        ? cast<BinaryOperator>(E)->getLHS()
                        : cast<UnaryOperator>(E)->getSubExpr();
    L = L->IgnoreParens();
    if ((I.Element = dyn_cast<ArraySubscriptExpr>(L)))
      L = I.Element->getBase()->IgnoreParenImpCasts();
    I.ME = cast<MemberExpr>(L);
    I.FD = I.Self = cast<FieldDecl>(I.ME->getMemberDecl());
    return I;
  }
};
} // namespace

/// The count in the upper bound 'q + count' of PPE, where q is its pointer, or
/// in that of the struct whose flexible array PPE's pointer is.
std::optional<HeldCount>
Reporter::countOfUpper(const BoundsSafetyPointerPromotionExpr *PPE) const {
  const Expr *P = PPE->getPointer();
  const Expr *Upper = PPE->getUpperBound();
  if (!Upper)
    return std::nullopt;
  Upper = Upper->IgnoreParenImpCasts();
  if (const auto *GB = dyn_cast<GetBoundExpr>(Upper)) {
    const auto *Outer = dyn_cast<BoundsSafetyPointerPromotionExpr>(
        GB->getSubExpr()->IgnoreParens());
    if (GB->getBoundKind() != GetBoundExpr::BK_Upper || !Outer ||
        !Outer->getUpperBound())
      return std::nullopt;
    Upper = Outer->getUpperBound()->IgnoreParenImpCasts();
  }
  const auto *BO = dyn_cast<BinaryOperator>(Upper);
  if (!BO || BO->getOpcode() != BO_Add ||
      !BO->getLHS()->getType()->isPointerType() || !samePlace(BO->getLHS(), P))
    return std::nullopt;
  const Expr *Count = BO->getRHS()->IgnoreParenImpCasts();
  if (const auto *AE = dyn_cast<AssumptionExpr>(Count))
    Count = AE->getWrappedExpr()->IgnoreParenImpCasts();
  if (const auto *OVE = dyn_cast<OpaqueValueExpr>(Count))
    Count = OVE->getSourceExpr()->IgnoreParenImpCasts();
  return HeldCount{text(Count),
                   bytesOf(BO->getLHS()->getType()->getPointeeType())};
}

/// The count that pointer P's bounds have in the source, where P points to
/// their lower end: an array's, a __counted_by's, a forge's, or 1.
std::optional<HeldCount> Reporter::heldCount(const Expr *P) const {
  P = P->IgnoreParens();
  if (const auto *OVE = dyn_cast<OpaqueValueExpr>(P))
    return heldCount(OVE->getSourceExpr());
  if (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(P))
    return heldCount(MSE->getWrappedExpr());
  if (const auto *BCE = dyn_cast<BoundsCheckExpr>(P))
    return heldCount(BCE->getGuardedExpr());
  if (const auto *FE = dyn_cast<FullExpr>(P))
    return heldCount(FE->getSubExpr());
  if (const auto *FP = dyn_cast<ForgePtrExpr>(P); FP && FP->getSize())
    return HeldCount{text(FP->getSize()), 1};
  if (const auto *PPE = dyn_cast<BoundsSafetyPointerPromotionExpr>(P))
    return countOfUpper(PPE);
  if (const auto *BO = dyn_cast<BinaryOperator>(P);
      BO && BO->getOpcode() == BO_Comma)
    return heldCount(BO->getRHS());
  if (const auto *UO = dyn_cast<UnaryOperator>(P);
      UO && UO->getOpcode() == UO_AddrOf) {
    const Expr *L = UO->getSubExpr()->IgnoreParens();
    if (isa<DeclRefExpr, MemberExpr, CompoundLiteralExpr>(L))
      return HeldCount{"1", bytesOf(L->getType())};
    return std::nullopt;
  }
  const auto *CE = dyn_cast<CastExpr>(P);
  if (!CE)
    return std::nullopt;
  const Expr *From = CE->getSubExpr();
  switch (CE->getCastKind()) {
  case CK_ArrayToPointerDecay: {
    const ArrayType *AT = Ctx.getAsArrayType(From->getType());
    const int64_t Bytes = bytesOf(AT->getElementType());
    if (const auto *VAT = dyn_cast<VariableArrayType>(AT))
      return HeldCount{text(VAT->getSizeExpr()), Bytes};
    if (const auto *CAT = dyn_cast<ConstantArrayType>(AT))
      return HeldCount{std::to_string(CAT->getZExtSize()), Bytes};
    return std::nullopt;
  }
  case CK_BitCast:
  case CK_NoOp:
  case CK_BoundsSafetyPointerCast:
    if (safeCIsWidePointer(From->getType()) ||
        isa<BoundsSafetyPointerPromotionExpr>(From->IgnoreParens()))
      return heldCount(From);
    if (CE->getCastKind() == CK_BoundsSafetyPointerCast &&
        From->getType()->isSinglePointerType() &&
        !From->getType()->isBoundsAttributedType())
      return HeldCount{"1", bytesOf(From->getType()->getPointeeType())};
    return std::nullopt;
  default:
    return std::nullopt;
  }
}

/// P reads, or steps, a local variable that carries its pointer's bounds.
static bool readsWideLocal(const Expr *P) {
  P = underCasts(P);
  if (const auto *UO = dyn_cast<UnaryOperator>(P);
      UO && UO->isIncrementDecrementOp())
    P = UO->getSubExpr()->IgnoreParens();
  const auto *DRE = dyn_cast<DeclRefExpr>(P);
  const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
  return VD && VD->hasLocalStorage() && safeCIsWidePointer(VD->getType());
}

/// P reads a parameter that carries bounds no part of the function states.
static bool readsWideParameter(const Expr *P) {
  const auto *DRE = dyn_cast<DeclRefExpr>(underCasts(P));
  return DRE && isa<ParmVarDecl>(DRE->getDecl()) &&
         safeCIsWidePointer(DRE->getDecl()->getType());
}

/// The pointer an access goes through, or null for another check.
static const Expr *accessedThrough(const Verdict &V) {
  switch (V.Kind) {
  case CheckKind::Subscript:
    return cast<ArraySubscriptExpr>(V.E)->getBase();
  case CheckKind::Deref:
    return cast<UnaryOperator>(V.E)->getSubExpr();
  case CheckKind::Member:
    return cast<MemberExpr>(V.E)->getBase();
  case CheckKind::ToSingle:
    return cast<CastExpr>(V.E)->getSubExpr();
  default:
    return nullptr;
  }
}

namespace {
/// The operands of a suggested check: a repeatable one as written, any other
/// computed once, in a variable the check reads and the code then uses.
class TestedOperands {
  struct Stored {
    const Expr *Of;
    std::string Value, Name;
  };
  const ASTContext &Ctx;
  llvm::SmallVector<Stored, 2> Held;
  std::string Declarations;
  unsigned Tried = 0;

  std::string unusedName() {
    std::string Name;
    do
      Name = ++Tried == 1 ? "checked" : "checked" + std::to_string(Tried);
    while (Ctx.Idents.find(Name) != Ctx.Idents.end());
    return Name;
  }

  std::string spelledType(QualType T) const {
    T = T.getAtomicUnqualifiedType();
    if (const auto *ED = T->getAsEnumDecl();
        ED && !ED->getIdentifier() && !ED->getTypedefNameForAnonDecl())
      T = ED->getIntegerType();
    std::string Name = T.getAsString(Ctx.getPrintingPolicy());
    return StringRef(Name).starts_with("__")
               ? T.getCanonicalType().getAsString(Ctx.getPrintingPolicy())
               : Name;
  }

  bool keepsValue(QualType From, QualType To) const {
    const bool Signed = From->isSignedIntegerOrEnumerationType();
    const uint64_t Bits = Ctx.getIntWidth(From), ToBits = Ctx.getIntWidth(To);
    return To->isSignedIntegerOrEnumerationType() == Signed
               ? ToBits >= Bits
               : !Signed && ToBits > Bits;
  }

public:
  explicit TestedOperands(const ASTContext &Ctx) : Ctx(Ctx) {}

  /// Of as the check reads it, in the type its conversions give it.
  std::string operand(const Expr *Of) {
    const Expr *Written = Of->IgnoreImpCasts();
    std::string Value = spelled(Ctx, Written);
    if (isRepeatable(Ctx, Written) &&
        (Written->isIntegerConstantExpr(Ctx) ||
         keepsValue(Written->getType(), Of->getType())))
      return Value;
    return store(Of, Of->getType(), Value);
  }

  std::string store(const Expr *Of, QualType T, const std::string &Value) {
    for (const Stored &S : Held)
      if (S.Of == Of)
        return S.Name;
    std::string Name = unusedName();
    Declarations += spelledType(T) + " " + Name + " = " + Value + "; ";
    Held.push_back({Of, Value, Name});
    return Name;
  }

  std::string check(const std::string &Cond) const {
    return Declarations + "if (" + Cond + ") return -1;";
  }

  std::string checkAndUse(const std::string &Cond) const {
    std::string Out = check(Cond);
    for (const Stored &S : Held)
      Out += (&S == &Held.front() ? " and use '" : " and '") + S.Name +
             "' in place of '" + S.Value + "'";
    return Out;
  }
};
} // namespace

void Reporter::report(const Verdict &V) {
  const Expr *E = V.E;
  const Expr *Through = accessedThrough(V);
  const bool BoundsKnown =
      V.How != Outcome::Unproven || (Through && readsWideLocal(Through));
  const bool IndexUnsigned =
      V.Kind == CheckKind::Subscript && cast<ArraySubscriptExpr>(E)
                                            ->getIdx()
                                            ->IgnoreImpCasts()
                                            ->getType()
                                            ->isUnsignedIntegerType();
  const bool LowerFails = !IndexUnsigned && (V.How == Outcome::LowerFails ||
                                             V.How == Outcome::BothFail);
  const bool UpperFails = IndexUnsigned || V.How == Outcome::UpperFails ||
                          V.How == Outcome::BothFail;
  const unsigned Why =
      !BoundsKnown ? 0
      : (V.How == Outcome::Unproven || V.How == Outcome::UpperFails) &&
              Through && readsWideParameter(Through)
          ? 2
          : 1;
  SourceLocation Loc = E->getExprLoc();
  auto Note = [&](StringRef Key) { return S.SafeCDiag(Loc, Key); };
  auto NoteWhy = [&](const Expr *P) {
    if (Why == 2)
      Note("bounds-note-extent") << text(underCasts(P));
    else
      Note(Why == 1 ? "bounds-note-offset" : "bounds-note-unknown");
  };
  switch (V.Kind) {
  case CheckKind::Subscript: {
    const auto *ASE = cast<ArraySubscriptExpr>(E);
    const Expr *Index = ASE->getIdx()->IgnoreImpCasts();
    std::string I = spelledOperand(Ctx, Index);
    std::string Base = text(ASE->getBase()->IgnoreImpCasts());
    std::optional<HeldCount> Held =
        V.How == Outcome::Unproven ? std::nullopt : heldCount(ASE->getBase());
    if (Held && Held->ElementBytes == bytesOf(ASE->getType())) {
      const std::string &N = Held->Text;
      bool Num = llvm::all_of(N, llvm::isDigit);
      TestedOperands Operands(Ctx);
      const std::string T = Operands.operand(Index);
      std::string Cond, Check;
      if (LowerFails && UpperFails) {
        Cond = "0 <= " + I + " && " + I + " < " + N;
        Check = Operands.checkAndUse(T + " < 0 || " + T + " >= " + N);
      } else if (LowerFails) {
        Cond = I + " >= 0";
        Check = Operands.checkAndUse(T + " < 0");
      } else {
        Cond = I + " < " + N;
        Check = Operands.checkAndUse(T + " >= " + N);
      }
      S.SafeCDiag(Loc, "bounds-subscript")
          << Cond << text(ASE)
          << (" ('" + Base + "' holds " + (Num ? N : "'" + N + "'") +
              (N == "1" ? " element)" : " elements)"));
      if (!V.Hard.empty())
        return;
      const Expr *Idx = ASE->getIdx()->IgnoreParenImpCasts();
      const auto *DRE = dyn_cast<DeclRefExpr>(Idx);
      auto IsParamName = [&](StringRef T) {
        return llvm::any_of(Params, [&](const ParmVarDecl *P) {
          return P->getIdentifier() && P->getName() == T;
        });
      };
      if (DRE && isa<ParmVarDecl>(DRE->getDecl())) {
        const auto *FD = dyn_cast<FunctionDecl>(D);
        if (FD && !FD->isMain() && (Num || IsParamName(N)))
          Note("bounds-note-param-pre") << I << Check << Cond;
        else
          Note("bounds-note-param") << I << Check << Base;
        return;
      }
      if (const auto *ME = dyn_cast<MemberExpr>(Idx)) {
        const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
        std::string Obj = text(ME->getBase()->IgnoreImpCasts()) +
                          (ME->isArrow() ? "->" : ".");
        std::string M = Num                             ? N
                        : StringRef(N).starts_with(Obj) ? N.substr(Obj.size())
                                                        : std::string();
        if (FD && FD->getIdentifier() && !FD->getParent()->isUnion() &&
            !M.empty() && llvm::all_of(M, [](char C) {
              return llvm::isAlnum(C) || C == '_';
            })) {
          std::string Name = FD->getNameAsString();
          std::string Inv = LowerFails && UpperFails
                                ? "0 <= " + Name + " && " + Name + " < " + M
                            : LowerFails ? Name + " >= 0"
                                         : Name + " < " + M;
          QualType RT = ME->getBase()->getType();
          if (ME->isArrow())
            RT = RT->getPointeeType();
          Note("bounds-note-field") << Check << RT.getUnqualifiedType() << Inv;
          return;
        }
      }
      const CallExpr *Call = dyn_cast<CallExpr>(Idx);
      if (DRE)
        if (const auto *VD = dyn_cast<VarDecl>(DRE->getDecl());
            VD && VD->hasLocalStorage() && VD->getInit())
          Call = dyn_cast<CallExpr>(VD->getInit()->IgnoreParenImpCasts());
      if (Call && Call->getDirectCallee() &&
          !safec::isLibraryFunction(Ctx, Call->getDirectCallee())) {
        Note("bounds-note-result") << Check << Call->getDirectCallee();
        return;
      }
      Note("bounds-note-check") << Check;
      return;
    }
    const bool HugeIndex =
        IndexUnsigned && Ctx.getTypeSize(ASE->getIdx()->getType()) >=
                             Ctx.getTypeSize(Ctx.getSizeType());
    const unsigned End = V.How == Outcome::Unproven                  ? 1
                         : V.How == Outcome::LowerFails              ? 3
                         : V.How == Outcome::UpperFails || HugeIndex ? 4
                                                                     : 5;
    S.SafeCDiag(Loc, "bounds-subscript-unknown")
        << text(ASE) << Base << (Why == 1 ? End : Why);
    if (V.Hard.empty())
      NoteWhy(ASE->getBase());
    return;
  }
  case CheckKind::Deref:
  case CheckKind::Member:
  case CheckKind::ToSingle: {
    const Expr *Ptr =
        V.Kind == CheckKind::Deref    ? cast<UnaryOperator>(E)->getSubExpr()
        : V.Kind == CheckKind::Member ? cast<MemberExpr>(E)->getBase()
                                      : cast<CastExpr>(E)->getSubExpr();
    StringRef Key = V.Kind == CheckKind::Deref    ? "bounds-deref"
                    : V.Kind == CheckKind::Member ? "bounds-member"
                                                  : "bounds-single";
    if (V.Kind == CheckKind::ToSingle)
      Loc = Ptr->getExprLoc();
    S.SafeCDiag(Loc, Key) << text(V.Kind == CheckKind::ToSingle ? Ptr : E)
                          << text(Ptr->IgnoreImpCasts()) << Why;
    if (V.Hard.empty())
      NoteWhy(Ptr);
    return;
  }
  case CheckKind::ToIndexable:
  case CheckKind::IndexableArith:
    S.SafeCDiag(Loc, "bounds-indexable") << text(E);
    return;
  case CheckKind::BoundsCheck: {
    const Stmt *Guard = triggerOf(E);
    if (V.Atom) {
      if (const auto *GE = dyn_cast<Expr>(Guard))
        Loc = GE->getExprLoc();
      S.SafeCDiag(Loc, "bounds-count-wraps")
          << countText(V.Atom) << V.Atom->getType();
      Note("bounds-note-count-wraps");
      return;
    }
    if (const auto *CE = dyn_cast<CallExpr>(Guard)) {
      const FunctionDecl *FD = CE->getDirectCallee();
      Loc = CE->getExprLoc();
      S.SafeCDiag(Loc, "bounds-call")
          << (safec::isLibraryFunction(Ctx, FD) ? 1 : 0)
          << (FD ? FD->getName() : StringRef("this function"));
      Note("bounds-note-call");
      return;
    }
    if (const auto *GE = dyn_cast<Expr>(Guard))
      Loc = GE->getExprLoc();
    S.SafeCDiag(Loc, "bounds-count-assign");
    Note("bounds-note-count-assign");
    return;
  }
  case CheckKind::Ctype: {
    const auto *CE = cast<CallExpr>(E);
    std::string Arg = text(CE->getArg(0)->IgnoreImpCasts());
    S.SafeCDiag(Loc, "bounds-ctype") << CE->getDirectCallee()->getName();
    Note("bounds-note-ctype") << Arg;
    return;
  }
  case CheckKind::FlexCount:
    if (const auto *GE = dyn_cast<Expr>(triggerOf(E)))
      Loc = GE->getExprLoc();
    S.SafeCDiag(Loc, "bounds-flex");
    return;
  case CheckKind::TermStep:
    S.SafeCDiag(Loc, "bounds-term-step") << text(E);
    return;
  case CheckKind::TermAssign:
    S.SafeCDiag(Loc, "bounds-term-assign") << text(E);
    return;
  case CheckKind::TermFromIndexable:
    S.SafeCDiag(Loc, "bounds-term-from");
    return;
  case CheckKind::Pre:
  case CheckKind::Post:
  case CheckKind::InvWrite:
  case CheckKind::InvInit:
  case CheckKind::LoopInv:
    reportContract(V);
    return;
  case CheckKind::Writes:
    S.SafeCDiag(Loc, "contract-writes-range")
        << isa<CallExpr>(E) << text(V.Atom) << cast<NamedDecl>(D);
    return;
  case CheckKind::Restrict:
    S.SafeCDiag(V.Atom->getExprLoc(), "restrict-overlap")
        << text(V.Atom->IgnoreImpCasts()) << text(V.Element->IgnoreImpCasts())
        << cast<CallExpr>(E)->getDirectCallee();
    return;
  }
}

void Reporter::reportConjunct(const Verdict &V) {
  const auto *Either = dyn_cast<BinaryOperator>(V.Atom);
  const Expr *Conjunct =
      Either && Either->getOpcode() == BO_LOr ? Either->getRHS() : V.Atom;
  std::string Cond = text(V.Atom);
  if (const auto *Call = dyn_cast<CallExpr>(Conjunct->IgnoreParenImpCasts());
      Call &&
      Call->getBuiltinCallee() == Builtin::BI__builtin_safec_terminated) {
    const Expr *Arg = Call->getArg(0)->IgnoreParenImpCasts();
    const auto *Named = dyn_cast<DeclRefExpr>(Arg);
    const auto *Param =
        Named ? dyn_cast<ParmVarDecl>(Named->getDecl()) : nullptr;
    std::string Of = "?";
    if (const auto *CE = dyn_cast<CallExpr>(V.E);
        !Named && V.Kind == CheckKind::Pre)
      Of = renderCond(
          Ctx, Arg, contractType(CE), SafeCContractKind::Pre,
          [&](const CLeaf &L) -> std::string {
            if (L.Idx >= CE->getNumArgs())
              return "?";
            return L.K == CLeaf::Pointee
                       ? pointeeText(CE->getArg(L.Idx), L.FD)
                       : text(CE->getArg(L.Idx)->IgnoreImpCasts());
          },
          false);
    else if (!Named)
      Of = renderCond(
          Ctx, Arg, contractType(cast<FunctionDecl>(D)),
          SafeCContractKind::Post,
          [&](const CLeaf &L) -> std::string {
            if (L.K == CLeaf::Result)
              return text(V.E->IgnoreImpCasts());
            const std::string P =
                D->getAsFunction()->getParamDecl(L.Idx)->getNameAsString();
            if (L.K != CLeaf::Pointee)
              return P;
            return L.FD ? P + "->" + L.FD->getNameAsString() : "*" + P;
          },
          false);
    else if (V.Kind == CheckKind::Post)
      Of = Param ? D->getAsFunction()
                       ->getParamDecl(Param->getFunctionScopeIndex())
                       ->getNameAsString()
                 : text(V.E->IgnoreImpCasts());
    else if (const auto *CE = dyn_cast<CallExpr>(V.E);
             CE && Param && Param->getFunctionScopeIndex() < CE->getNumArgs())
      Of = text(CE->getArg(Param->getFunctionScopeIndex())->IgnoreImpCasts());
    Cond = "_Terminated(" + Of + ")";
  } else if (safec::comparedRange(V.Atom)) {
    if (const auto *CE = dyn_cast<CallExpr>(V.E);
        CE && V.Kind == CheckKind::Pre)
      Cond = renderCond(
          Ctx, V.Atom, contractType(CE), SafeCContractKind::Pre,
          [&](const CLeaf &L) -> std::string {
            if (L.Idx >= CE->getNumArgs())
              return "?";
            return L.K == CLeaf::Pointee
                       ? pointeeText(CE->getArg(L.Idx), L.FD)
                       : text(CE->getArg(L.Idx)->IgnoreImpCasts());
          },
          false);
  } else if (Conjunct == V.Atom && S.getDiagnostics().hasErrorOccurred()) {
    return;
  }
  if (V.Kind == CheckKind::Post) {
    S.SafeCDiag(leavesAt(V), "contract-post") << Cond << cast<FunctionDecl>(D);
    return;
  }
  if (V.Kind == CheckKind::Pre) {
    const auto *CE = cast<CallExpr>(V.E);
    if (const ValueDecl *Callee = calleeNamed(CE))
      S.SafeCDiag(CE->getExprLoc(), "pre-unproven") << Cond << Callee;
    else
      S.SafeCDiag(CE->getExprLoc(), "contract-pre-unnamed") << Cond;
    return;
  }
  const InvWriteInfo W = invWriteOf(V.E);
  QualType RT = W.ME->getBase()->getType();
  if (W.ME->isArrow())
    RT = RT->getPointeeType();
  S.SafeCDiag(V.E->getExprLoc(), "invariant-write")
      << Cond << text(W.ME) << RT.getUnqualifiedType();
}

void Reporter::reportContract(const Verdict &V) {
  const Expr *E = V.E;
  auto Field = [&](const MemberExpr *ME, const FieldDecl *FD) {
    return text(ME->getBase()->IgnoreImpCasts()) +
           (ME->isArrow() ? "->" : ".") + FD->getNameAsString();
  };
  switch (V.Kind) {
  case CheckKind::LoopInv: {
    const auto *Call = dyn_cast<CallExpr>(V.Atom->IgnoreParenImpCasts());
    const bool Terminated = Call && Call->getBuiltinCallee() ==
                                        Builtin::BI__builtin_safec_terminated;
    S.SafeCDiag(V.Atom->getExprLoc(), "contract-loop")
        << (Terminated ? "_Terminated(" + text(Call->getArg(0)) + ")"
                       : text(V.Atom));
    return;
  }
  case CheckKind::Pre: {
    const auto *CE = cast<CallExpr>(E);
    const FunctionProtoType *Owner = contractType(CE);
    const CCond C = readFnContracts(Ctx, Owner).Pre;
    const CCmp *Cmp = comparison(C, V.Atom);
    if (!Cmp)
      return reportConjunct(V);
    auto Leaf = [&](const CLeaf &L) -> std::string {
      if (L.K == CLeaf::Param && L.Idx < CE->getNumArgs())
        return text(CE->getArg(L.Idx)->IgnoreImpCasts());
      if (L.K == CLeaf::Pointee && L.Idx < CE->getNumArgs())
        return pointeeText(CE->getArg(L.Idx), L.FD);
      return "?";
    };
    std::string Cond =
        renderCond(Ctx, Cmp->Src, Owner, SafeCContractKind::Pre, Leaf, false);
    if (const ValueDecl *Named = calleeNamed(CE))
      S.SafeCDiag(CE->getExprLoc(), "pre-unproven") << Cond << Named;
    else
      S.SafeCDiag(CE->getExprLoc(), "contract-pre-unnamed") << Cond;
    SourceLocation PreAt = Cmp->Src->getExprLoc();
    if (const FunctionDecl *FD = CE->getDirectCallee())
      PreAt = writtenAt<SafeCPreAttr>(Ctx.getSourceManager(), FD,
                                      Owner->getExtraAttributeInfo().SafeCPre,
                                      Cmp->Src);
    S.SafeCDiag(PreAt, "pre-note");
    TestedOperands Operands(Ctx);
    auto Tested = [&](const CLeaf &L) -> std::string {
      if (L.K == CLeaf::Pointee && L.Idx < CE->getNumArgs())
        return pointeeText(CE->getArg(L.Idx), L.FD);
      if (L.K != CLeaf::Param || L.Idx >= CE->getNumArgs())
        return "?";
      return Operands.operand(CE->getArg(L.Idx));
    };
    const std::string Test = checkFor(Ctx, *Cmp, failedAtom(V.How), Owner,
                                      SafeCContractKind::Pre, Tested);
    S.SafeCDiag(CE->getExprLoc(), "contract-note-pre-check")
        << Operands.checkAndUse(Test);
    return;
  }
  case CheckKind::Post: {
    const auto *FD = cast<FunctionDecl>(D);
    if (llvm::any_of(safeCPostParamWrites(Ctx, FD),
                     [&](const SafeCParamWrite &W) {
                       return !S.isInSafeCUnsafeRegion(W.At) &&
                              names(V.Atom, W.Param->getFunctionScopeIndex());
                     }))
      return;
    if (isa_and_nonnull<CompoundStmt>(V.Exit)) {
      S.SafeCDiag(leavesAt(V), "contract-post-end") << FD;
      return;
    }
    const FunctionProtoType *Owner = contractType(FD);
    const FnContracts C = readFnContracts(Ctx, Owner);
    const CCmp *Always = comparison(C.Post, V.Atom);
    const CCmp *Cmp = Always ? Always : comparison(C.PostIfNonZero, V.Atom);
    if (!Cmp)
      return reportConjunct(V);
    auto Leaf = [&](const CLeaf &L) -> std::string {
      if (L.K == CLeaf::Result)
        return text(E->IgnoreImpCasts());
      if (L.K == CLeaf::Param && L.Idx < FD->getNumParams())
        return FD->getParamDecl(L.Idx)->getNameAsString();
      if (L.K == CLeaf::Pointee && L.Idx < FD->getNumParams()) {
        const std::string P = FD->getParamDecl(L.Idx)->getNameAsString();
        return L.FD ? P + "->" + L.FD->getNameAsString() : "*" + P;
      }
      return "?";
    };
    const std::string Unless =
        Always || E->getIntegerConstantExpr(Ctx)
            ? ""
            : "(" + text(E->IgnoreImpCasts()) + ") == 0 || ";
    S.SafeCDiag(leavesAt(V), "contract-post")
        << Unless + renderCond(Ctx, Cmp->Src, Owner, SafeCContractKind::Post,
                               Leaf, false)
        << FD;
    SourceLocation PostAt = writtenAt<SafeCPostAttr>(
        Ctx.getSourceManager(), FD, Owner->getExtraAttributeInfo().SafeCPost,
        Cmp->Src);
    S.SafeCDiag(PostAt, "contract-note-post");
    S.SafeCDiag(V.Exit ? leavesAt(V) : E->getExprLoc(),
                "contract-note-post-check")
        << renderCond(Ctx, Cmp->Src, Owner, SafeCContractKind::Post, Leaf, true)
        << !isRepeatable(Ctx, E) << text(E->IgnoreImpCasts());
    return;
  }
  case CheckKind::InvWrite: {
    InvWriteInfo W = invWriteOf(E);
    const RecordDecl *RD = W.FD->getParent();
    const CCond C = invariantOf(Ctx, RD);
    const CCmp *Cmp = comparison(C, V.Atom);
    if (!Cmp)
      return reportConjunct(V);
    std::string Self = W.Element ? text(W.Element) : Field(W.ME, W.FD), New;
    if (isa<CallExpr>(E)) {
      auto Leaf = [&](const CLeaf &L) -> std::string {
        if (L.K != CLeaf::Field)
          return "?";
        return llvm::is_contained(W.Counts, L.FD) ? "0" : Field(W.ME, L.FD);
      };
      std::string Set;
      for (const CAtom &A : Cmp->Atoms)
        for (const CTerm &T : A.Terms)
          if (T.Of.K == CLeaf::Field &&
              !llvm::is_contained(W.Counts, T.Of.FD)) {
            std::string One = Field(W.ME, T.Of.FD) + " = 0";
            if (Set.find(One) == std::string::npos)
              Set += (Set.empty() ? "" : "; ") + One;
          }
      QualType RT = W.ME->getBase()->getType();
      if (W.ME->isArrow())
        RT = RT->getPointeeType();
      S.SafeCDiag(E->getExprLoc(), "invariant-write")
          << renderCond(Ctx, Cmp->Src, RD->getDefinition(),
                        SafeCContractKind::Invariant, Leaf, false)
          << Self << RT.getUnqualifiedType();
      S.SafeCDiag(Cmp->Src->getExprLoc(), "invariant-note");
      S.SafeCDiag(E->getExprLoc(), "invariant-note-take")
          << Field(W.ME, W.Self) << Self
          << (Set.empty() ? std::string("the other fields") : "'" + Set + ";'");
      return;
    }
    const auto *Assigned = dyn_cast<BinaryOperator>(E);
    const bool Plain = Assigned && Assigned->getOpcode() == BO_Assign;
    if (const BinaryOperator *BO = Assigned) {
      std::string RHS = text(BO->getRHS()->IgnoreImpCasts());
      New = BO->getOpcode() == BO_Assign
                ? RHS
                : Self + " " +
                      BinaryOperator::getOpcodeStr(
                          BinaryOperator::getOpForCompoundAssignment(
                              BO->getOpcode()))
                          .str() +
                      " " + RHS;
    } else {
      New = Self + (cast<UnaryOperator>(E)->isIncrementOp() ? " + 1" : " - 1");
    }
    auto Leaf = [&](const CLeaf &L) -> std::string {
      if (L.K == CLeaf::Each)
        return L.FD == W.FD ? New : "?";
      if (L.K != CLeaf::Field)
        return "?";
      return L.FD == W.FD ? New : Field(W.ME, L.FD);
    };
    const RecordDecl *Def = RD->getDefinition();
    QualType RT = W.ME->getBase()->getType();
    if (W.ME->isArrow())
      RT = RT->getPointeeType();
    S.SafeCDiag(E->getExprLoc(), "invariant-write")
        << renderCond(Ctx, Cmp->Src, Def, SafeCContractKind::Invariant, Leaf,
                      false)
        << Self << RT.getUnqualifiedType();
    S.SafeCDiag(Cmp->Src->getExprLoc(), "invariant-note");
    const Expr *Target =
        Assigned ? Assigned->getLHS() : cast<UnaryOperator>(E)->getSubExpr();
    if (!Plain && Target->HasSideEffects(Ctx))
      return;
    TestedOperands Operands(Ctx);
    New = Plain ? Operands.operand(Assigned->getRHS())
                : Operands.store(E, Target->getType(), New);
    const std::string Test = checkFor(Ctx, *Cmp, failedAtom(V.How), Def,
                                      SafeCContractKind::Invariant, Leaf);
    S.SafeCDiag(E->getExprLoc(), "invariant-note-check")
        << (Plain ? Operands.checkAndUse(Test)
                  : Operands.check(Test) + " and write '" + Self + " = " + New +
                        "'");
    return;
  }
  case CheckKind::InvInit: {
    const auto *ILE = cast<InitListExpr>(E);
    if (const RecordDecl *Zero = zeroPartBreaks(ILE)) {
      checkSafeCInvariantZero(S, ILE->getBeginLoc(),
                              Ctx.getCanonicalTagType(Zero));
      return;
    }
    const RecordDecl *RD = ILE->getType()->getAsRecordDecl();
    const CCond C = RD ? invariantOf(Ctx, RD) : CCond();
    const CCmp *Cmp = comparison(C, V.Atom);
    if (!Cmp) {
      S.SafeCDiag(ILE->getBeginLoc(), "invariant-init-unknown")
          << ILE->getType().getUnqualifiedType();
      return;
    }
    auto Fs = initFields(RD);
    auto Leaf = [&](const CLeaf &L) -> std::string {
      if (L.K == CLeaf::Each)
        return V.Element ? text(V.Element->IgnoreImpCasts()) : "0";
      if (L.K != CLeaf::Field)
        return "?";
      unsigned J = llvm::find(Fs, L.FD) - Fs.begin();
      if (J >= ILE->getNumInits() ||
          isa<ImplicitValueInitExpr>(ILE->getInit(J)))
        return "0";
      return text(ILE->getInit(J)->IgnoreImpCasts());
    };
    S.SafeCDiag(ILE->getBeginLoc(), "invariant-init")
        << renderCond(Ctx, Cmp->Src, RD->getDefinition(),
                      SafeCContractKind::Invariant, Leaf, false)
        << ILE->getType().getUnqualifiedType();
    S.SafeCDiag(Cmp->Src->getExprLoc(), "invariant-note");
    return;
  }
  default:
    return;
  }
}

void clang::reportSafeCVerdicts(Sema &S, const Decl *D,
                                const ParentMap &Parents,
                                llvm::ArrayRef<Verdict> Verdicts) {
  ASTContext &Ctx = S.getASTContext();
  const SourceManager &SM = Ctx.getSourceManager();
  llvm::DenseSet<std::pair<const Stmt *, int>> Reported;
  auto Place = [](const Verdict &V) {
    return V.Exit ? V.Exit->getEndLoc() : V.E->getExprLoc();
  };
  llvm::SmallVector<const Verdict *, 4> Failed;
  const bool BoundsToo = safec::boundsProven(D);
  for (const Verdict &V : Verdicts) {
    if (!BoundsToo && !isContract(V.Kind))
      continue;
    const bool Proven = V.How == Outcome::Proven;
    if (Proven && !V.Hard.empty())
      S.noteSafeCUnsafeRegionUsed(V.E->getBeginLoc());
    if (!isContract(V.Kind) && !(Proven && SafeCBoundsDropProofs)) {
      auto [It, New] = Ctx.SafeCBoundsVerdicts.try_emplace(
          V.E, ASTContext::SafeCBoundsVerdict::Proven);
      if (!Proven)
        It->second = ASTContext::SafeCBoundsVerdict::Runtime;
    }
    if (Proven || SM.isInSystemHeader(Place(V)))
      continue;
    if (Reported
            .insert(
                {V.Exit ? V.Exit : V.E, isContract(V.Kind) ? int(V.Kind) : -1})
            .second)
      Failed.push_back(&V);
  }
  llvm::stable_sort(Failed, [&](const Verdict *A, const Verdict *B) {
    const SourceLocation LA = Place(*A), LB = Place(*B);
    if (LA.isInvalid() || LB.isInvalid())
      return LA.isValid() && LB.isInvalid();
    return SM.isBeforeInTranslationUnit(LA, LB);
  });
  Reporter R(S, D, Parents);
  for (const Verdict *V : Failed) {
    R.report(*V);
    for (const BinaryOperator *BO : V->Hard) {
      const BinaryOperatorKind Of =
          BO->isCompoundAssignmentOp()
              ? BinaryOperator::getOpForCompoundAssignment(BO->getOpcode())
              : BO->getOpcode();
      S.SafeCDiag(BO->getOperatorLoc(), "bounds-note-hard-index")
          << spelled(Ctx, BO)
          << (Of == BO_And   ? 0
              : Of == BO_Div ? 1
              : Of == BO_Rem ? 2
                             : 3);
    }
  }
}

/// Checks the initializer List of a global or static variable against the
/// _Invariant of its struct, whose integers are constants, and reports the
/// first comparison they break.
static void checkGlobalList(Sema &S, const InitListExpr *List, Reporter &R) {
  ASTContext &Ctx = S.getASTContext();
  if (List->isTransparent())
    return;
  if (R.zeroPartBreaks(List))
    return R.report({CheckKind::InvInit, List, Outcome::Unproven});
  const RecordDecl *RD = List->getType()->getAsRecordDecl();
  if (!RD || RD->isUnion())
    return;
  QualType ElementType;
  auto Given = [&](const FieldDecl *FD) -> const Expr * {
    auto Fields = Reporter::initFields(RD);
    const unsigned At = llvm::find(Fields, FD) - Fields.begin();
    const Expr *Init = At < List->getNumInits() ? List->getInit(At) : nullptr;
    return Init && !isa<ImplicitValueInitExpr>(Init) ? Init : nullptr;
  };
  auto Constant = [&](const ListedElement &Of) -> std::optional<llvm::APInt> {
    const Expr *Init = Of.Init;
    Expr::EvalResult Value;
    if (!Init || isa<ImplicitValueInitExpr>(Init))
      return llvm::APInt(128, 0);
    if (Of.Byte) {
      if (!Init->getType()->isIntegralOrEnumerationType())
        return std::nullopt;
      const llvm::APSInt K = Ctx.MakeIntValue(
          ElementType->isBooleanType() ? *Of.Byte != 0 : *Of.Byte, ElementType);
      return K.isSigned() ? K.sext(128) : K.zext(128);
    }
    if (!Init->EvaluateAsInt(Value, Ctx))
      return std::nullopt;
    const llvm::APSInt &K = Value.Val.getInt();
    if (K.isSigned() ? K.getSignificantBits() > 128 : K.getActiveBits() > 127)
      return std::nullopt;
    return K.isSigned() ? K.sextOrTrunc(128) : K.zextOrTrunc(128);
  };
  for (const CCmp &Cmp : invariantOf(Ctx, RD)) {
    llvm::SmallVector<ListedElement, 8> Elements{{}};
    ElementType = QualType();
    for (const CAtom &A : Cmp.Atoms)
      for (const CTerm &T : A.Terms)
        if (T.Of.K == CLeaf::Each)
          if (const Expr *Init = Given(T.Of.FD)) {
            const auto *Listed = dyn_cast<InitListExpr>(Init);
            const auto *CAT = Ctx.getAsConstantArrayType(T.Of.FD->getType());
            if (Listed && CAT) {
              ElementType = CAT->getElementType();
              Elements = listedElements(Listed);
              if (CAT->getZExtSize() > Elements.size())
                Elements.push_back({Listed->getArrayFiller(), std::nullopt});
            } else {
              Elements.assign({{Init, std::nullopt}});
            }
          }
    for (const ListedElement &Element : Elements) {
      if (satisfies(CCond{Cmp},
                    [&](const CLeaf &L) -> std::optional<llvm::APInt> {
                      if (L.K == CLeaf::Each)
                        return Constant(Element);
                      if (L.K == CLeaf::Field)
                        return Constant({Given(L.FD), std::nullopt});
                      return std::nullopt;
                    }))
        continue;
      const bool IsZero =
          !Element.Init || isa<ImplicitValueInitExpr>(Element.Init);
      return R.report({CheckKind::InvInit, List, Outcome::Unproven, Cmp.Src,
                       IsZero ? nullptr : Element.Init});
    }
  }
}

void clang::checkSafeCInvariantGlobal(Sema &S, const VarDecl *VD,
                                      bool EndOfTU) {
  ASTContext &Ctx = S.getASTContext();
  if (!VD->hasGlobalStorage() ||
      S.getSourceManager().isInSystemHeader(VD->getLocation()) ||
      !safeCInvariantIn(Ctx, VD->getType()))
    return;
  if (VD->isFileVarDecl() && !VD->getInit()) {
    if (!EndOfTU || VD != VD->getCanonicalDecl() || VD->getAnyInitializer() ||
        VD->hasDefinition() == VarDecl::DeclarationOnly)
      return;
  } else if (EndOfTU) {
    return;
  }
  if (!VD->getInit()) {
    checkSafeCInvariantZero(S, VD->getLocation(), VD->getType());
    return;
  }
  const ParentMap Parents(const_cast<Expr *>(VD->getInit()));
  Reporter R(S, VD, Parents);
  llvm::SmallVector<const Stmt *, 16> Work{VD->getInit()};
  while (!Work.empty()) {
    const Stmt *E = Work.pop_back_val();
    if (!E)
      continue;
    if (const auto *List = dyn_cast<InitListExpr>(E);
        List && safeCInvariantIn(Ctx, List->getType()))
      checkGlobalList(S, List, R);
    for (const Stmt *Child : E->children())
      Work.push_back(Child);
  }
}
