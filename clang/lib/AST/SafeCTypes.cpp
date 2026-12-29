//===- SafeCTypes.cpp - what a Safe C type promises --------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
#include "clang/AST/SafeCTypes.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Attr.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecordLayout.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/Basic/Builtins.h"
#include "clang/Basic/SourceManager.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringSwitch.h"
#include <functional>

namespace clang::safec {

const Expr *peel(const Expr *E) {
  while (true) {
    E = E->IgnoreParenImpCasts();
    const auto *OVE = dyn_cast<OpaqueValueExpr>(E);
    if (!OVE || !OVE->getSourceExpr())
      return E;
    E = OVE->getSourceExpr();
  }
}

bool boundsProven(const Decl *D) {
  const auto *FD = dyn_cast_or_null<FunctionDecl>(D);
  if (!FD)
    return false;
  auto Marked = [&](StringRef Name) {
    return llvm::any_of(
        FD->specific_attrs<AnnotateAttr>(),
        [&](const AnnotateAttr *A) { return A->getAnnotation() == Name; });
  };
  if (Marked("safec_bounds_unproven"))
    return false;
  if (Marked("safec_bounds_proven"))
    return true;
  // -fsafe-c-bounds=proven covers every function the program defines, not
  // inline functions from system headers, which are not the program's to fix.
  const ASTContext &Ctx = FD->getASTContext();
  return (Ctx.getLangOpts().SafeC || Ctx.getLangOpts().SafeCXX) &&
         Ctx.getLangOpts().getSafeCBounds() == LangOptions::SafeCBoundsMode::Proven &&
         !Ctx.getSourceManager().isInSystemHeader(FD->getLocation());
}

const Expr *peelBounds(const Expr *E) {

  for (unsigned I = 0; E && I < 16; ++I) {
    E = E->IgnoreParenCasts();
    if (const auto *O = dyn_cast<OpaqueValueExpr>(E); O && O->getSourceExpr())
      E = O->getSourceExpr();
    else if (const auto *P = dyn_cast<BoundsSafetyPointerPromotionExpr>(E))
      E = P->getPointer();
    else if (const auto *B = dyn_cast<BoundsCheckExpr>(E))
      E = B->getGuardedExpr();
    else if (const auto *B = dyn_cast<PredefinedBoundsCheckExpr>(E))
      E = B->getGuardedExpr();
    else if (const auto *M = dyn_cast<MaterializeSequenceExpr>(E))
      E = M->getWrappedExpr();
    else if (const auto *T = dyn_cast<TerminatedByFromIndexableExpr>(E))
      E = T->getPointer();
    else
      return E;
  }
  return E;
}

/// An expression as text two files can compare. Every node adds its kind, so
/// one with no case here still tells '-n' from '!n'; parameters go by
/// position, since each file may name them differently.
static std::string exprKey(const ASTContext &Ctx, const Expr *E) {
  Expr::EvalResult R;
  if (!E->isValueDependent() && E->EvaluateAsInt(R, Ctx))
    return llvm::toString(R.Val.getInt(), 10) + ",";
  struct Printer : RecursiveASTVisitor<Printer> {
    std::string Out;
    bool VisitStmt(Stmt *S) {
      if (isa<ParenExpr, ImplicitCastExpr>(S))
        return true;
      Out += S->getStmtClassName();
      if (const auto *E = dyn_cast<DeclRefExpr>(S)) {
        if (const auto *P = dyn_cast<ParmVarDecl>(E->getDecl()))
          Out += "#" + std::to_string(P->getFunctionScopeIndex());
        else
          Out += E->getDecl()->getNameAsString();
      } else if (const auto *E = dyn_cast<MemberExpr>(S)) {
        Out += (E->isArrow() ? "->" : ".") +
               E->getMemberDecl()->getNameAsString();
      } else if (const auto *E = dyn_cast<IntegerLiteral>(S)) {
        Out += llvm::toString(E->getValue(), 10, false);
      } else if (const auto *E = dyn_cast<CharacterLiteral>(S)) {
        Out += std::to_string(E->getValue());
      } else if (const auto *E = dyn_cast<StringLiteral>(S)) {
        Out += E->getBytes().str();
      } else if (const auto *E = dyn_cast<UnaryOperator>(S)) {
        Out += UnaryOperator::getOpcodeStr(E->getOpcode()).str();
      } else if (const auto *E = dyn_cast<BinaryOperator>(S)) {
        Out += E->getOpcodeStr().str();
      } else if (const auto *E = dyn_cast<UnaryExprOrTypeTraitExpr>(S)) {
        Out += std::to_string(int(E->getKind())) +
               E->getTypeOfArgument().getCanonicalType().getAsString();
      } else if (const auto *E = dyn_cast<ExplicitCastExpr>(S)) {
        Out += E->getType().getCanonicalType().getAsString();
      } else if (const auto *E = dyn_cast<CallExpr>(S)) {
        Out += std::to_string(E->getNumArgs());
      }
      Out += ",";
      return true;
    }
  } P;
  P.TraverseStmt(const_cast<Expr *>(E));
  return P.Out;
}

/// What a pointer type promises a caller, beyond its C type: the ownership
/// kind, and its bounds (with the parameters a count names, by position).
std::string promise(const ASTContext &Ctx, QualType T) {
  std::string Out = pointerMark(T);
  if (const auto *CAT = T->getAs<CountAttributedType>()) {
    Out += "|count" + std::to_string(int(CAT->getKind())) + ":" +
           exprKey(Ctx, CAT->getCountExpr());
  } else if (T->isBoundsAttributedType()) {
    Out += "|bounds";
  } else if (const auto *VT = T->getAs<ValueTerminatedType>()) {
    // '__null_terminated' and '__terminated_by(0)' are one promise.
    const Expr *E = VT->getTerminatorExpr()->IgnoreParenImpCasts();
    Out += "|terminated";
    if (const auto *I = dyn_cast<IntegerLiteral>(E))
      Out += llvm::toString(I->getValue(), 10, false);
    else if (const auto *C = dyn_cast<CharacterLiteral>(E))
      Out += std::to_string(C->getValue());
    else
      Out += "?";
  }
  if (T->isPointerType() && T->getPointeeType()->isPointerType())
    Out += "*" + promise(Ctx, T->getPointeeType());
  return Out;
}

namespace {
/// Builds the text two files compare. A struct is described once and named by
/// its number after that: no depth limit is needed, and a struct whose
/// callback takes the struct by value ends.
struct Signature {
  const ASTContext &Ctx;
  /// Name structs, but leave out what they hold.
  bool Opaque = false;
  std::string Out;
  llvm::DenseMap<const TagDecl *, unsigned> Seen;

  void addType(QualType T);
  void addRecord(QualType T);
};
} // namespace

/// What a pointer, an array or an '_Atomic' holds: '_Atomic(struct s *)' hands
/// a struct s to the other file as much as 'struct s *' does.
static bool stepInto(QualType &T, bool *ByValue = nullptr) {
  if (const auto *AT = T->getAs<AtomicType>()) {
    T = AT->getValueType();
    return true;
  }
  if (!T->isPointerType() && !T->isArrayType())
    return false;
  if (ByValue)
    *ByValue &= !T->isPointerType();
  T = T->isPointerType() ? T->getPointeeType()
                         : QualType(T->getPointeeOrArrayElementType(), 0);
  return true;
}

static std::string typeName(QualType T) {
  PrintingPolicy Policy{LangOptions()};
  Policy.AnonymousTagNameStyle =
      llvm::to_underlying(PrintingPolicy::AnonymousTagMode::Plain);
  return T.getCanonicalType().getAsString(Policy);
}

void Signature::addType(QualType T) {
  Out += typeName(T) + promise(Ctx, T);
  if (auto N = T->getNullability())
    Out += "|null" + std::to_string(int(*N));
  if (!Opaque)
    addRecord(T);
  QualType P = T;
  while (stepInto(P))
    ;
  // No marker can name an unnamed struct, so what points to it describes it.
  if (const TagDecl *TD = P->getAsTagDecl();
      TD && !Opaque && TD->getName().empty() && !TD->getTypedefNameForAnonDecl())
    addRecord(P);
  // What a function pointer's own parameters promise.
  if (const auto *FT = P->getAs<FunctionProtoType>(); FT && !Opaque) {
    Out += "(*" + FT->getExtraAttributeInfo().safeCContractKey();
    addType(FT->getReturnType());
    for (QualType A : FT->param_types()) {
      Out += ",";
      addType(A);
    }
    Out += ")";
  }
}
void Signature::addRecord(QualType T) {
  // An '_Atomic' struct held by value is laid out by its struct.
  while (true) {
    if (const auto *At = T->getAs<AtomicType>())
      T = At->getValueType();
    else if (const ArrayType *AT = T->getAsArrayTypeUnsafe())
      T = AT->getElementType();
    else
      break;
  }
  if (const auto *ED = T->getAsEnumDecl())
    if (const EnumDecl *Def = ED->getDefinition()) {
      Out += "=" + Def->getIntegerType().getCanonicalType().getAsString();
      for (const EnumConstantDecl *C : Def->enumerators())
        Out += "," + C->getNameAsString() + "=" +
               llvm::toString(C->getInitVal(), 10);
    }
  const RecordDecl *RD = T->getAsRecordDecl();
  RD = RD ? RD->getDefinition() : nullptr;
  if (!RD)
    return;
  if (auto [It, New] = Seen.try_emplace(RD, Seen.size()); !New) {
    Out += "{#" + std::to_string(It->second) + "}";
    return;
  }
  Out += "{";
  // Packing and alignment, however they were asked for.
  const ASTRecordLayout *L = nullptr;
  if (!RD->isInvalidDecl()) {
    L = &RD->getASTContext().getASTRecordLayout(RD);
    Out += std::to_string(L->getSize().getQuantity()) + "a" +
           std::to_string(L->getAlignment().getQuantity());
  }
  for (const auto *A : RD->specific_attrs<AnnotateAttr>()) {
    Out += A->getAnnotation().str();
    for (const Expr *Arg : A->args())
      Out += exprKey(Ctx, Arg);
  }
  for (const auto *A : RD->specific_attrs<SafeCInvariantAttr>())
    Out += "inv(" + conditionKey(A->getCond()) + ")";
  for (const FieldDecl *F : RD->fields()) {
    Out += F->getNameAsString() + ":";
    if (L)
      Out += std::to_string(L->getFieldOffset(F->getFieldIndex())) + ":";
    if (F->isBitField())
      Out += "b" + std::to_string(F->getBitWidthValue()) + ":";
    addType(F->getType());
    for (const auto *A : F->specific_attrs<AnnotateAttr>()) {
      Out += A->getAnnotation().str();
      for (const Expr *Arg : A->args())
        Out += exprKey(Ctx, Arg);
    }
    Out += ";";
  }
  Out += "}";
}

std::vector<std::pair<std::string, std::string>>
pointedStructs(const ValueDecl *VD) {
  std::vector<std::pair<std::string, std::string>> Out;
  llvm::SmallPtrSet<const TagDecl *, 8> Seen;
  // Every struct that can be reached from the symbol's type.
  std::function<void(QualType, bool)> Add = [&](QualType T, bool ByValue) {
    while (stepInto(T, &ByValue))
      ;
    if (const auto *FT = T->getAs<FunctionProtoType>()) {
      Add(FT->getReturnType(), false);
      for (QualType A : FT->param_types())
        Add(A, false);
      return;
    }
    const TagDecl *TD = T->getAsTagDecl();
    TD = TD ? TD->getDefinition() : nullptr;
    if (!TD || !Seen.insert(TD).second)
      return;
    const ASTContext &Ctx = VD->getASTContext();
    bool System = Ctx.getSourceManager().isInSystemHeader(TD->getLocation());
    if (const auto *RD = dyn_cast<RecordDecl>(TD); RD && !System)
      for (const FieldDecl *F : RD->fields())
        Add(F->getType(), true);
    // The type's own description already has what it holds by value.
    if (ByValue)
      return;
    std::string Name = TD->getNameAsString();
    if (Name.empty() && TD->getTypedefNameForAnonDecl())
      Name = TD->getTypedefNameForAnonDecl()->getNameAsString();
    // A system struct has the same meaning in every file, but a macro can set
    // its size (FD_SETSIZE and fd_set). Its field names may differ with the
    // feature macros, so only the size is described.
    if (System) {
      if (const auto *RD = dyn_cast<RecordDecl>(TD);
          RD && !Name.empty() && !RD->isInvalidDecl() &&
          !RD->hasFlexibleArrayMember())
        Out.push_back(
            {Name,
             "size" +
                 std::to_string(
                     Ctx.getASTRecordLayout(RD).getSize().getQuantity())});
      return;
    }
    if (!Name.empty()) {
      Signature Sig{VD->getASTContext()};
      Sig.addRecord(T);
      Out.push_back({Name, std::move(Sig.Out)});
    }
  };
  if (const auto *FD = dyn_cast<FunctionDecl>(VD)) {
    Add(FD->getReturnType(), true);
    for (const ParmVarDecl *P : FD->parameters())
      Add(P->getType(), true);
  } else {
    Add(VD->getType(), true);
  }
  return Out;
}

// Walks the same edges as pointedStructs, but also reports the structs this
// file cannot see into, and those it reaches only by value: a file that sees
// one opaque asks every symbol reaching it which definition it was built with.
std::vector<ReachedTag> reachedTags(const ValueDecl *VD) {
  std::vector<ReachedTag> Out;
  llvm::SmallPtrSet<const TagDecl *, 8> Seen;
  const SourceManager &SM = VD->getASTContext().getSourceManager();
  std::function<void(QualType)> Add = [&](QualType T) {
    while (stepInto(T))
      ;
    if (const auto *FT = T->getAs<FunctionProtoType>()) {
      Add(FT->getReturnType());
      for (QualType A : FT->param_types())
        Add(A);
      return;
    }
    const auto *RD = dyn_cast_or_null<RecordDecl>(T->getAsTagDecl());
    if (!RD || RD->getName().empty() ||
        !Seen.insert(RD->getCanonicalDecl()).second)
      return;
    const RecordDecl *Def = RD->getDefinition();
    ReachedTag R{RD->getNameAsString(), "", !Def,
                 SM.isInSystemHeader((Def ? Def : RD)->getLocation())};
    if (Def) {
      Signature Sig{VD->getASTContext()};
      Sig.addRecord(T);
      R.Contents = std::move(Sig.Out);
    }
    if (Def && !R.System)
      for (const FieldDecl *F : Def->fields())
        Add(F->getType());
    Out.push_back(std::move(R));
  };
  if (const auto *FD = dyn_cast<FunctionDecl>(VD)) {
    Add(FD->getReturnType());
    for (const ParmVarDecl *P : FD->parameters())
      Add(P->getType());
  } else {
    Add(VD->getType());
  }
  return Out;
}

std::string signature(const ValueDecl *VD, bool Opaque) {
  const ASTContext &Ctx = VD->getASTContext();
  Signature Sig{Ctx, Opaque};
  std::string &Out = Sig.Out;
  const auto *FD = dyn_cast<FunctionDecl>(VD);
  if (!FD) {
    // An array's own size is the caller's to compare: a declaration may leave
    // it out.
    QualType T = VD->getType();
    while (const ArrayType *AT = T->getAsArrayTypeUnsafe())
      T = AT->getElementType();
    Sig.addType(T);
  } else {
    Sig.addType(FD->getReturnType());
    for (const ParmVarDecl *P : FD->parameters()) {
      Out += "(";
      Sig.addType(P->getType());
      Out += ")";
    }
    if (const auto *FT = FD->getType()->getAs<FunctionProtoType>())
      Out += "|contract" + FT->getExtraAttributeInfo().safeCContractKey();
  }
  // printPretty writes an expression argument as its address in this process.
  auto Lock = [&](const Attr *A, ArrayRef<const Expr *> Args) {
    Out += "|" + std::string(A->getSpelling()) + "(";
    for (const Expr *E : Args)
      Out += exprKey(Ctx, E);
    Out += ")";
  };
  auto Exprs = [](auto *A) {
    return SmallVector<const Expr *, 4>(A->args_begin(), A->args_end());
  };
  for (const Attr *A : VD->attrs())
    switch (A->getKind()) {
    case attr::GuardedBy:
      Lock(A, Exprs(cast<GuardedByAttr>(A)));
      break;
    case attr::PtGuardedBy:
      Lock(A, Exprs(cast<PtGuardedByAttr>(A)));
      break;
    case attr::RequiresCapability:
      Lock(A, Exprs(cast<RequiresCapabilityAttr>(A)));
      break;
    case attr::AcquireCapability:
      Lock(A, Exprs(cast<AcquireCapabilityAttr>(A)));
      break;
    case attr::ReleaseCapability:
      Lock(A, Exprs(cast<ReleaseCapabilityAttr>(A)));
      break;
    case attr::TryAcquireCapability:
      Lock(A, {cast<TryAcquireCapabilityAttr>(A)->getSuccessValue()});
      Lock(A, Exprs(cast<TryAcquireCapabilityAttr>(A)));
      break;
    case attr::AssertCapability:
      Lock(A, Exprs(cast<AssertCapabilityAttr>(A)));
      break;
    case attr::LocksExcluded:
      Lock(A, Exprs(cast<LocksExcludedAttr>(A)));
      break;
    case attr::ReturnsNonNull:
    // Promises the optimizer believes in the file that uses them (model
    // audit 2026-11-30: a noreturn, pure or malloc the definition never
    // made let -O2 drop a check, and freed a pointer twice).
    case attr::NoReturn:
    case attr::C11NoReturn:
    case attr::CXX11NoReturn:
    case attr::Pure:
    case attr::Const:
    case attr::Restrict:
    case attr::NonNull:
    case attr::AssumeAligned:
    case attr::AllocAlign:
    case attr::AllocSize: {
      llvm::raw_string_ostream OS(Out);
      A->printPretty(OS, VD->getASTContext().getPrintingPolicy());
      break;
    }
    // A caller relies on it, and only the definition's file checks it
    // (SemaSafeCCallback.cpp); so does '_Noescape' on 'cb'.
    case attr::Callback: {
      llvm::raw_string_ostream OS(Out);
      A->printPretty(OS, VD->getASTContext().getPrintingPolicy());
      if (std::optional<CallbackPair> P = callbackPair(FD); P && !P->Later)
        Out += " noescape";
      break;
    }
    default:
      break;
    }
  return Out;
}

/// Every byte of T is changed only atomically: an '_Atomic' type, or a struct
/// (atomic_flag) whose fields all are.
static bool allAtomic(const ASTContext &Ctx, QualType T) {
  T = Ctx.getBaseElementType(T);
  if (T->isAtomicType())
    return true;
  const RecordDecl *RD = T->getAsRecordDecl();
  if (!RD || !RD->getDefinition() || RD->field_empty())
    return false;
  return llvm::all_of(RD->getDefinition()->fields(), [&](const FieldDecl *F) {
    return !F->isBitField() && allAtomic(Ctx, F->getType());
  });
}

// Walks only what a struct holds by value, which cannot contain itself.
static bool holdsSyncAt(const ASTContext &Ctx, QualType T) {
  T = Ctx.getBaseElementType(T);
  const RecordDecl *RD = T->getAsRecordDecl();
  if (!RD)
    return false;
  if (RD->hasAttr<CapabilityAttr>())
    return true;
  RD = RD->getDefinition();
  if (!RD)
    return false;
  return llvm::any_of(RD->fields(), [&](const FieldDecl *F) {
    QualType FT = Ctx.getBaseElementType(F->getType());
    return FT->isAtomicType() || holdsSyncAt(Ctx, FT);
  });
}
bool holdsSync(const ASTContext &Ctx, QualType T) { return holdsSyncAt(Ctx, T); }

static bool holdsUncheckedAt(const ASTContext &Ctx, QualType T) {
  T = Ctx.getBaseElementType(T);
  const RecordDecl *RD = T->getAsRecordDecl();
  if (!RD || !(RD = RD->getDefinition()))
    return false;
  for (const TagDecl *R : RD->redecls())
    for (const auto *A : R->specific_attrs<AnnotateAttr>())
      if (A->getAnnotation() == "safec_nocopy")
        return true;
  // A library struct pointing at a struct only the library defines holds
  // state the library manages (png_image, jpeg_decompress_struct).
  if (Ctx.getSourceManager().isInSystemHeader(RD->getLocation()) &&
      llvm::any_of(RD->fields(), [](const FieldDecl *F) {
        QualType FT = F->getType();
        return FT->isPointerType() && FT->getPointeeType()->isRecordType() &&
               FT->getPointeeType()->isIncompleteType();
      }))
    return true;
  return llvm::any_of(RD->fields(), [&](const FieldDecl *F) {
    QualType FT = Ctx.getBaseElementType(F->getType());
    return (FT->isAnyPointerType() && pointerKind(FT) == "unchecked") ||
           holdsUncheckedAt(Ctx, FT);
  });
}
bool holdsUnchecked(const ASTContext &Ctx, QualType T) {
  return holdsUncheckedAt(Ctx, T);
}

bool readIsNullChecked(const ASTContext &Ctx, const Expr *E) {
  if (!E->getType()->isPointerType() ||
      E->getType()->isUnsafeIndexablePointerType())
    return false;
  const ValueDecl *D = nullptr;
  const Expr *Place = E->IgnoreParens();
  while (const auto *ASE = dyn_cast<ArraySubscriptExpr>(Place))
    Place = ASE->getBase()->IgnoreParenImpCasts();
  if (const auto *DRE = dyn_cast<DeclRefExpr>(Place))
    D = DRE->getDecl();
  else if (const auto *ME = dyn_cast<MemberExpr>(Place))
    D = ME->getMemberDecl();
  const auto *VD = dyn_cast_or_null<VarDecl>(D);
  if (VD && VD->hasLocalStorage() && VD->getType()->isPointerType())
    return false;
  // Unannotated means non-null in Safe C code (not in a library's).
  if (auto N = E->getType()->getNullability())
    return *N == NullabilityKind::NonNull;
  return D ? !Ctx.getSourceManager().isInSystemHeader(D->getLocation())
           : isa<ArraySubscriptExpr>(E->IgnoreParens());
}

unsigned initIndex(const FieldDecl *F) {
  unsigned Unnamed = 0;
  for (const FieldDecl *Before : F->getParent()->fields()) {
    if (Before == F)
      break;
    Unnamed += Before->isUnnamedBitField();
  }
  return F->getFieldIndex() - Unnamed;
}

bool isRegisterVariable(const VarDecl *VD) {
  return VD->getStorageClass() == SC_Register && VD->isFileVarDecl() &&
         VD->hasAttr<AsmLabelAttr>();
}

bool sharedGlobal(const VarDecl *VD, bool IgnoreUnsafe) {
  // An 'extern' declaration counts too: a library variable declared by hand
  // ('extern int opterr;') was caught only at link time, and never by
  // 'safecc -fsyntax-only' (blind thread round 16).
  if (!VD->hasGlobalStorage() || VD->getTLSKind())
    return false;
  // Any declaration may carry the guard: 'extern long later;' used before
  // 'long later _Guarded_by(lock);' is guarded.
  for (const VarDecl *R : VD->redecls())
    if (R->hasAttr<GuardedByAttr>() || R->hasAttr<PtGuardedByAttr>() ||
        R->getTLSKind())
      return false;
  // '__unsafe' on the declaration, Rust's 'static mut': the program promises
  // one thread changes it while no other runs (settings set before threads
  // start).
  if (!IgnoreUnsafe)
    for (const VarDecl *R : VD->redecls())
      if (llvm::any_of(R->attrs(), isUnsafeAttr))
        return false;
  QualType T = VD->getASTContext().getBaseElementType(VD->getType());
  const RecordDecl *RD = T->getAsRecordDecl();
  return !T.isConstQualified() && !allAtomic(VD->getASTContext(), T) &&
         !(RD && RD->hasAttr<CapabilityAttr>());
}

bool isUnsafeAttr(const Attr *A) {
  const auto *S = dyn_cast_or_null<SuppressAttr>(A);
  return S && llvm::is_contained(S->diagnosticIdentifiers(), "safe-c");
}

llvm::StringRef pointerKind(QualType T) {
  while (const ArrayType *AT = T->getAsArrayTypeUnsafe())
    T = AT->getElementType();
  // Walk this pointer's own sugar (typedefs, bounds and nullability
  // attributes), never into its pointee.
  for (const Type *Cur = T.getTypePtr();;) {
    if (const auto *AT = dyn_cast<AttributedType>(Cur)) {
      if (const auto *A = dyn_cast_or_null<AnnotateTypeAttr>(AT->getAttr()))
        if (A->getAnnotation().starts_with("safec_"))
          return A->getAnnotation().drop_front(6);
      Cur = AT->getModifiedType().getTypePtr();
      continue;
    }
    QualType Next = Cur->getLocallyUnqualifiedSingleStepDesugaredType();
    if (Next.getTypePtr() == Cur)
      return "";
    Cur = Next.getTypePtr();
  }
}

llvm::StringRef ownedBy(QualType T) {
  if (T.isNull())
    return "";
  while (const ArrayType *AT = T->getAsArrayTypeUnsafe())
    T = AT->getElementType();
  // (The mark's own sugar, walked as pointerKind walks it.)
  for (const Type *Cur = T.getTypePtr();;) {
    if (const auto *AT = dyn_cast<AttributedType>(Cur)) {
      if (const auto *A = dyn_cast_or_null<AnnotateTypeAttr>(AT->getAttr());
          A && A->getAnnotation().starts_with("safec_")) {
        if (A->getAnnotation() != "safec_owned" || A->args_size() != 1)
          return "";
        const auto *S =
            dyn_cast<StringLiteral>((*A->args_begin())->IgnoreParenImpCasts());
        // '_Owned_by(free)' is '_Owned'.
        return S && S->getString() != "free" ? S->getString() : "";
      }
      Cur = AT->getModifiedType().getTypePtr();
      continue;
    }
    QualType Next = Cur->getLocallyUnqualifiedSingleStepDesugaredType();
    if (Next.getTypePtr() == Cur)
      return "";
    Cur = Next.getTypePtr();
  }
}

std::string pointerMark(QualType T) {
  std::string Out = pointerKind(T).str();
  if (llvm::StringRef By = ownedBy(T); !By.empty())
    Out += "(" + By.str() + ")";
  return Out;
}

const VarDecl *rootVar(const Expr *E) {
  while (true) {
    E = peel(E);
    if (const auto *ME = dyn_cast<MemberExpr>(E))
      E = ME->getBase();
    else if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(E))
      E = ASE->getBase();
    else if (const auto *UO = dyn_cast<UnaryOperator>(E);
             UO && (UO->getOpcode() == UO_Deref || UO->getOpcode() == UO_AddrOf))
      E = UO->getSubExpr();
    else
      break;
  }
  const auto *DRE = dyn_cast<DeclRefExpr>(E);
  const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
  return VD && !VD->hasGlobalStorage() ? VD : nullptr;
}

bool sameStructWritten(const RecordDecl *A, const RecordDecl *B) {
  A = A->getDefinition();
  B = B->getDefinition();
  if (!A || !B || A->isUnion() != B->isUnion())
    return false;
  PrintingPolicy PP(A->getASTContext().getLangOpts());
  auto FA = A->field_begin(), FB = B->field_begin();
  for (; FA != A->field_end() && FB != B->field_end(); ++FA, ++FB)
    if (FA->getName() != FB->getName() ||
        FA->getType().getAsString(PP) != FB->getType().getAsString(PP) ||
        pointerMark(FA->getType()) != pointerMark(FB->getType()) ||
        FA->isBitField() != FB->isBitField() ||
        (FA->isBitField() &&
         FA->getBitWidthValue() != FB->getBitWidthValue()))
      return false;
  return FA == A->field_end() && FB == B->field_end();
}

bool threadVariable(const ValueDecl *D) {
  return D && llvm::any_of(D->redecls(), [](const Decl *R) {
           return llvm::any_of(
               R->specific_attrs<AnnotateAttr>(), [](const AnnotateAttr *A) {
                 return A->getAnnotation() == "safec_thread_variable";
               });
         });
}

bool isWrittenByLibrary(const ASTContext &Ctx, const ValueDecl *D) {
  return Ctx.getSourceManager().isInSystemHeader(D->getLocation()) ||
         llvm::any_of(
             D->specific_attrs<AnnotateAttr>(), [](const AnnotateAttr *A) {
               return !A->isInherited() && A->getAnnotation() == "safec_types";
             });
}

bool isLibraryDeclaration(const ASTContext &Ctx, const ValueDecl *D) {
  if (D->isImplicit()) {
    const auto *FD = dyn_cast<FunctionDecl>(D);
    return FD && FD->getBuiltinID() &&
           Ctx.BuiltinInfo.isPredefinedLibFunction(FD->getBuiltinID());
  }
  return isWrittenByLibrary(Ctx, D);
}

bool isLibraryFunction(const ASTContext &Ctx, const FunctionDecl *FD) {
  return FD && llvm::any_of(FD->redecls(), [&](const FunctionDecl *R) {
           return isLibraryDeclaration(Ctx, R);
         });
}

llvm::StringRef libName(llvm::StringRef N) {
  if (N.consume_front("__builtin_"))
    N.consume_front("___");
  N.consume_back("_chk");
  return N;
}

/// The C library functions Safe C has a rule for; any other library function
/// that takes or returns a pointer needs one from its header or a types file,
/// or is rejected. Every one that returns a pointer is classed for threads too
/// (the blind thread attack found each gap here, rounds 8-11):
///  - Owner, ZeroedOwner, Reallocs: fresh memory the caller owns.
///  - InsideFirst/InsideSecond: a borrow of that argument. The copies return
///    their writable destination; the searches (memchr, strchr, strrchr,
///    strstr, strpbrk, bsearch) are typed const when the searched text is
///    (SemaChecking.cpp, constSafeCSearchResult), and one inside a
///    '_Thread_local' stays the thread's (never '_Static').
///  - EndOut: strtol's end pointer, which may not point into const text.
///  - UntilNextCall: library storage; getenv, setlocale and strerror are typed
///    const; localtime, gmtime, ctime and asctime are banned outright.
/// A new entry that returns a pointer says which of these it is.
Lib libraryContract(StringRef N) {
  N = libName(N);
  return llvm::StringSwitch<Lib>(N)
      .Cases({"free", "fclose", "pclose", "closedir"}, Lib::Frees)
      .Case("realloc", Lib::Reallocs)
      .Cases({"qsort", "signal", "atexit"}, Lib::Callback)
      .Cases({"bsearch", "localtime_r", "gmtime_r"}, Lib::InsideSecond)
      .Cases({"strtol", "strtoul", "strtoll", "strtoull", "strtod", "strtof",
              "strtold"},
             Lib::EndOut)
      .Case("asprintf", Lib::OwnerOut)
      .Cases({"malloc", "strdup", "strndup", "fopen", "fdopen", "popen", "opendir", "tmpfile",
              "realpath"},
             Lib::Owner)
      .Case("calloc", Lib::ZeroedOwner)
      .Cases({"memset", "memcpy", "memmove", "memchr", "strchr", "strrchr",
              "strstr", "strpbrk", "strncpy", "strcpy", "strcat", "strncat",
              "fgets", "getcwd", "wmemcpy", "wmemmove", "wmemset"},
             Lib::InsideFirst)
      .Cases({"abort", "exit", "_exit", "__assert_rtn", "__assert_fail"}, Lib::Stops)
      .Cases({"strerror", "getenv", "localtime", "gmtime", "ctime", "asctime",
              "readdir", "setlocale"},
             Lib::UntilNextCall)
      .Cases({"printf", "fprintf", "dprintf", "snprintf", "sprintf", "puts",
              "fputs", "fputc", "putc", "perror", "fread", "fwrite", "fflush",
              "fseek", "ftell", "rewind", "feof", "ferror", "clearerr", "fileno",
              "fgetc", "getc", "ungetc", "sscanf", "scanf", "fscanf"},
             Lib::Reads)
      .Cases({"read", "write", "pread", "pwrite", "open", "close", "unlink",
              "remove", "rename", "mkdir", "rmdir", "access", "stat", "fstat",
              "lstat", "bind", "connect", "accept", "listen", "setsockopt",
              "getsockopt", "send", "recv", "sendto", "recvfrom", "select",
              "poll", "pipe", "waitpid", "system", "strcoll", "mkstemp",
              "getlogin_r", "ttyname_r", "ptsname_r", "mblen", "mbtowc", "wctomb",
              "mbstowcs", "wcstombs", "fgetpos", "fsetpos", "frexp", "wmemcmp"},
             Lib::Reads)
      .Cases({"strlen", "strnlen", "strcmp", "strncmp", "strcasecmp",
              "strncasecmp", "memcmp", "strcspn", "strspn", "strlcpy", "strlcat",
              "bzero", "atoi", "atol", "atof", "time", "clock_gettime",
              "setenv", "unsetenv", "gettimeofday", "mktime", "timegm", "strftime", "pthread_mutex_lock",
              "pthread_mutex_unlock", "pthread_mutex_trylock", "sigemptyset",
              "sigfillset", "sigaddset"},
             Lib::Reads)
      .Default(Lib::None);
}

bool compilerCalls(StringRef N) {
  return llvm::is_contained(
      {"memcpy", "memmove", "memset", "memcmp", "bcmp", "bzero", "memchr",
       "strlen", "strcpy", "stpcpy", "strncpy", "strcat", "strchr", "strcmp",
       "strncmp", "fflush", "dprintf"},
      N);
}

bool isTrustedLibraryName(StringRef N) {
  return libraryContract(N) != Lib::None ||
         llvm::StringSwitch<bool>(N)
             .Cases({"aligned_alloc", "abs", "labs", "llabs", "getchar",
                     "getc_unlocked", "getchar_unlocked"},
                    true)
             .Cases({"isalnum", "isalpha", "isblank", "iscntrl", "isdigit",
                     "isgraph", "islower", "isprint", "ispunct", "isspace",
                     "isupper", "isxdigit", "tolower", "toupper"},
                    true)
             .Default(false);
}

bool returnsOwner(const FunctionDecl *F) {
  if (!F)
    return false;
  for (const FunctionDecl *D : F->redecls()) {
    if (pointerKind(D->getReturnType()) == "owned")
      return true;
    for (const auto *A : D->specific_attrs<RestrictAttr>())
      if (A->getDeallocator())
        return true;
    for (const auto *A : D->specific_attrs<OwnershipAttr>())
      if (A->getOwnKind() == OwnershipAttr::Returns)
        return true;
  }
  // The table is for the C library only: a program's own 'malloc' is its own.
  if (!F->getBuiltinID() && !isLibraryFunction(F->getASTContext(), F))
    return false;
  Lib K = libraryContract(F->getName());
  return K == Lib::Owner || K == Lib::ZeroedOwner || K == Lib::Reallocs;
}

std::optional<CallbackPair> callbackPair(const FunctionDecl *F) {
  if (F)
    F = F->getMostRecentDecl();
  const CallbackAttr *A = F ? F->getAttr<CallbackAttr>() : nullptr;
  if (!A || A->encoding_size() < 2)
    return std::nullopt;
  int Cb = *A->encoding_begin();
  std::optional<CallbackPair> P;
  unsigned Pos = 0;
  for (const int *I = A->encoding_begin() + 1; I != A->encoding_end(); ++I, ++Pos) {
    if (*I < 0)
      continue;
    if (P || unsigned(*I) >= F->getNumParams())
      return std::nullopt;
    P = CallbackPair{unsigned(Cb), unsigned(*I), Pos, true};
  }
  if (!P || P->Callback >= F->getNumParams() ||
      !F->getParamDecl(P->User)->getType()->isVoidPointerType())
    return std::nullopt;
  const auto *Proto =
      F->getParamDecl(P->Callback)->getType()->getPointeeType()->getAs<FunctionProtoType>();
  if (!Proto || P->Position >= Proto->getNumParams() ||
      !Proto->getParamType(P->Position)->isVoidPointerType())
    return std::nullopt;
  // A null 'user' would reach a callback that takes it as non-null.
  auto Nullable = [](QualType T) {
    auto K = T->getNullability();
    return K && *K != NullabilityKind::NonNull;
  };
  if (Nullable(F->getParamDecl(P->User)->getType()) &&
      !Nullable(Proto->getParamType(P->Position)))
    return std::nullopt;
  for (const FunctionDecl *D : F->redecls())
    if (D->getNumParams() == F->getNumParams() &&
        D->getParamDecl(P->Callback)->hasAttr<NoEscapeAttr>())
      P->Later = false;
  return P;
}

bool checkedCallbackUser(const ParmVarDecl *P) {
  if (!P)
    return false;
  for (const auto *A : P->specific_attrs<AnnotateAttr>())
    if (A->getAnnotation() == CheckedCallbackUser)
      return true;
  return false;
}

const FunctionProtoType *contractType(const FunctionDecl *FD) {
  return FD->getCanonicalDecl()->getType()->getAs<FunctionProtoType>();
}

const FunctionProtoType *contractType(const CallExpr *CE) {
  if (const FunctionDecl *FD = CE->getDirectCallee())
    return contractType(FD);
  QualType T = CE->getCallee()->getType().getCanonicalType();
  if (T->isPointerType())
    T = T->getPointeeType().getCanonicalType();
  const auto *FPT = dyn_cast<FunctionProtoType>(T.getTypePtr());
  if (!FPT || !FPT->getExtraAttributeInfo().hasSafeCContract())
    return nullptr;
  return FPT;
}

bool isWritesAtom(const Expr *E) {
  const auto *Atom = dyn_cast<CallExpr>(E->IgnoreParens());
  return Atom &&
         (Atom->getBuiltinCallee() == Builtin::BI__builtin_safec_writes ||
          Atom->getBuiltinCallee() == Builtin::BI__builtin_safec_writes_zero);
}

std::optional<ElementRange> elementRange(const Expr *E) {
  const auto *ASE = dyn_cast<ArraySubscriptExpr>(E->IgnoreParenImpCasts());
  const auto *Index =
      ASE ? dyn_cast<CallExpr>(ASE->getIdx()->IgnoreParenImpCasts()) : nullptr;
  if (!Index || Index->getBuiltinCallee() != Builtin::BI__builtin_safec_range)
    return std::nullopt;
  return ElementRange{ASE, ASE->getBase()->IgnoreParenImpCasts(),
                      Index->getArg(0), Index->getArg(1)};
}

bool ParamField::operator==(const ParamField &O) const {
  return Param->getFunctionScopeIndex() == O.Param->getFunctionScopeIndex() &&
         Field == O.Field;
}

std::optional<ParamField> elementOfParam(const Expr *E) {
  const auto *ASE = dyn_cast<ArraySubscriptExpr>(E->IgnoreParenImpCasts());
  const auto *ME =
      ASE ? dyn_cast<MemberExpr>(ASE->getBase()->IgnoreParenImpCasts())
          : nullptr;
  const auto *DRE =
      ME && ME->isArrow()
          ? dyn_cast<DeclRefExpr>(ME->getBase()->IgnoreParenImpCasts())
          : nullptr;
  const auto *Param = DRE ? dyn_cast<ParmVarDecl>(DRE->getDecl()) : nullptr;
  const auto *Field = ME ? dyn_cast<FieldDecl>(ME->getMemberDecl()) : nullptr;
  if (!Param || !Field || !Field->getType()->isArrayType())
    return std::nullopt;
  return ParamField{Param, Field->getCanonicalDecl()};
}

/// Calls Read with each _Writes of FPT's contract.
static void forEachWrites(const FunctionProtoType *FPT,
                          llvm::function_ref<void(const CallExpr *)> Read) {
  std::function<void(const Expr *)> Split = [&](const Expr *E) {
    E = E->IgnoreParens();
    if (const auto *BO = dyn_cast<BinaryOperator>(E);
        BO && BO->getOpcode() == BO_LAnd) {
      Split(BO->getLHS());
      Split(BO->getRHS());
    } else if (isWritesAtom(E)) {
      Read(cast<CallExpr>(E));
    }
  };
  if (FPT)
    for (const Expr *C : FPT->getExtraAttributeInfo().SafeCPost)
      Split(C);
}

bool writesNothing(const FunctionProtoType *FPT) {
  bool Has = false, Names = false;
  forEachWrites(FPT, [&](const CallExpr *Writes) {
    Has = true;
    Names |= Writes->getNumArgs() != 0;
  });
  return Has && !Names;
}

std::optional<GlobalObject> globalObject(const Expr *E) {
  const auto *UO = dyn_cast<UnaryOperator>(E->IgnoreParenImpCasts());
  if (!UO || UO->getOpcode() != UO_AddrOf)
    return std::nullopt;
  GlobalObject Object{nullptr, {}};
  const Expr *Of = UO->getSubExpr()->IgnoreParens();
  while (const auto *ME = dyn_cast<MemberExpr>(Of)) {
    const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
    if (ME->isArrow() || !FD || FD->getParent()->isUnion())
      return std::nullopt;
    Object.Path.push_back(FD->getCanonicalDecl());
    Of = ME->getBase()->IgnoreParens();
  }
  std::reverse(Object.Path.begin(), Object.Path.end());
  const auto *DRE = dyn_cast<DeclRefExpr>(Of);
  const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
  if (!VD || !VD->hasGlobalStorage())
    return std::nullopt;
  Object.Root = VD->getCanonicalDecl();
  return Object;
}

QualType writtenPointee(const Expr *E) {
  if (const auto *UO = dyn_cast<UnaryOperator>(E->IgnoreParenImpCasts());
      UO && UO->getOpcode() == UO_AddrOf) {
    QualType Kept;
    const auto *ME = dyn_cast<MemberExpr>(UO->getSubExpr()->IgnoreParens());
    while (ME) {
      const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
      const RecordDecl *RD = FD ? FD->getParent()->getDefinition() : nullptr;
      if (RD && RD->hasAttr<SafeCInvariantAttr>())
        Kept = RD->getASTContext().getCanonicalTagType(RD);
      ME = ME->isArrow() ? nullptr
                         : dyn_cast<MemberExpr>(ME->getBase()->IgnoreParens());
    }
    if (!Kept.isNull())
      return Kept;
  }
  const QualType AsWritten = E->getType();
  QualType Pointee =
      AsWritten->isPointerType() ? AsWritten->getPointeeType()
      : AsWritten->isArrayType()
          ? QualType(AsWritten->getPointeeOrArrayElementType(), 0)
          : QualType();
  Pointee.removeLocalConst();
  return Pointee;
}

std::optional<llvm::SmallVector<CallEffect, 2>>
callEffects(const CallExpr *CE, const FunctionProtoType *FPT, ASTContext &Ctx) {
  llvm::SmallVector<CallEffect, 2> Effects;
  bool Has = false, Readable = true;
  forEachWrites(FPT, [&](const CallExpr *Writes) {
    Has = true;
    const bool Zeros =
        Writes->getBuiltinCallee() == Builtin::BI__builtin_safec_writes_zero;
    for (const Expr *P : Writes->arguments()) {
      const std::optional<ElementRange> Range = elementRange(P);
      if (const auto Of = Range ? elementOfParam(P) : std::nullopt) {
        const unsigned I = Of->Param->getFunctionScopeIndex();
        if (I >= CE->getNumArgs()) {
          Readable = false;
          return;
        }
        Effects.push_back({CE->getArg(I), I, Zeros, Range});
        continue;
      }
      const auto *DRE = dyn_cast<DeclRefExpr>(P->IgnoreParenImpCasts());
      if (const auto *Global =
              DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
          (Global && Global->hasGlobalStorage()) || globalObject(P)) {
        Effects.push_back({P, std::nullopt, Zeros});
        continue;
      }
      const auto *PVD = DRE ? dyn_cast<ParmVarDecl>(DRE->getDecl()) : nullptr;
      if (!PVD || PVD->getFunctionScopeIndex() >= CE->getNumArgs()) {
        Readable = false;
        return;
      }
      const unsigned I = PVD->getFunctionScopeIndex();
      const Expr *Arg = CE->getArg(I);
      if (!Arg->isNullPointerConstant(Ctx, Expr::NPC_ValueDependentIsNotNull))
        Effects.push_back({Arg, I, Zeros});
    }
  });
  if (!Has || !Readable)
    return std::nullopt;
  return Effects;
}

bool isPlainData(const ASTContext &Ctx, QualType T, bool VoidIsPlain) {
  // A terminated array is not any bytes: one of them is the terminator.
  if (T->getAs<ValueTerminatedType>())
    return false;
  T = Ctx.getCanonicalType(T).getUnqualifiedType();
  // Types whose values are fewer than their bytes, as 'bool'.
  if (const auto *ED = T->getAsEnumDecl())
    return !T->isIncompleteType() &&
           isPlainData(Ctx, ED->getIntegerType(), VoidIsPlain);
  if (const auto *BT = T->getAs<BitIntType>())
    if (BT->getNumBits() % 8)
      return false;
  if (const auto *AT = T->getAs<AtomicType>())
    return isPlainData(Ctx, AT->getValueType(), VoidIsPlain);
  if (T->isVoidType())
    return VoidIsPlain;
  if (T->isPointerType() || T->isBlockPointerType() ||
      T->isObjCObjectPointerType() || T->isFunctionType() || T->isBooleanType())
    return false;
  if (const auto *AT = Ctx.getAsArrayType(T))
    return isPlainData(Ctx, AT->getElementType(), VoidIsPlain);
  if (const auto *RD = T->getAsRecordDecl()) {
    const RecordDecl *Def = RD->getDefinition();
    if (!Def || Def->hasAttr<SafeCInvariantAttr>())
      return false;
    for (const FieldDecl *F : Def->fields())
      if (!isPlainData(Ctx, F->getType(), VoidIsPlain))
        return false;
    return true;
  }
  // Integers, enums, floating point, complex and vector values.
  return true;
}

bool mayHold(const ASTContext &Ctx, QualType T, const RecordDecl *RD) {
  T = T.getCanonicalType();
  if (T->isVoidType() || T->isIncompleteType())
    return true;
  if (const auto *AT = Ctx.getAsArrayType(T))
    return mayHold(Ctx, AT->getElementType(), RD);
  const RecordDecl *R = T->getAsRecordDecl();
  if (!R)
    return false;
  if (R->getCanonicalDecl() == RD->getCanonicalDecl())
    return true;
  R = R->getDefinition();
  return !R || llvm::any_of(R->fields(), [&](const FieldDecl *F) {
    return mayHold(Ctx, F->getType(), RD);
  });
}

bool mayWrite(const ASTContext &Ctx, QualType Written,
              const RecordDecl *Parent) {
  if (isPlainData(Ctx, Written))
    return false;
  if (Parent)
    return Written->isPointerType() || mayHold(Ctx, Written, Parent);
  std::function<bool(QualType)> HoldsPointer = [&](QualType T) {
    T = T.getCanonicalType();
    if (T->isVoidType() || T->isIncompleteType() || T->isPointerType() ||
        T->isBlockPointerType() || T->isNullPtrType())
      return true;
    if (const auto *AT = Ctx.getAsArrayType(T))
      return HoldsPointer(AT->getElementType());
    const RecordDecl *R = T->getAsRecordDecl();
    R = R ? R->getDefinition() : nullptr;
    return R && llvm::any_of(R->fields(), [&](const FieldDecl *F) {
             return HoldsPointer(F->getType());
           });
  };
  return HoldsPointer(Written);
}

} // namespace clang::safec
