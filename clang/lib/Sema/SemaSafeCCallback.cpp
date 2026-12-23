//===--- SemaSafeCCallback.cpp - Safe C: a callback's 'void *user' --------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// An API declared '__attribute__((callback(cb, user)))' hands its 'void *user'
// to 'cb' (inih's ini_parse, qsort_r, sqlite3_exec). The callback may turn its
// 'void *' back into 'T *' without '__unsafe' when it is 'static', every use
// of its address is the 'cb' of such a call (or a direct call) that passes a
// 'T *' of exactly that type, and it does nothing else with the 'void *'.
// Only the end of the translation unit shows every use, so the conversions
// wait until then. What the call does to '*user' (a callback may change it)
// is the ownership checker's (SafeCOwnership.cpp).
//
//===----------------------------------------------------------------------===//

#include "SafeCState.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Attr.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/SafeCTypes.h"
#include "clang/Basic/DiagnosticSema.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Sema/Sema.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/MapVector.h"
#include <functional>

using namespace clang;

namespace {

const DeclRefExpr *refTo(const Expr *E) {
  if (!E)
    return nullptr;
  E = safec::peelBounds(E);
  if (const auto *U = dyn_cast<UnaryOperator>(E); U && U->getOpcode() == UO_AddrOf)
    E = safec::peelBounds(U->getSubExpr());
  return dyn_cast<DeclRefExpr>(E);
}

const FunctionDecl *functionRef(const Expr *E) {
  const DeclRefExpr *R = refTo(E);
  return R ? dyn_cast<FunctionDecl>(R->getDecl()) : nullptr;
}

/// What the argument points to as written, before any conversion to
/// 'void *'.
QualType writtenPointee(const Expr *E) {
  QualType T = safec::peelBounds(E)->getType();
  return T->isPointerType() ? T->getPointeeType() : QualType();
}

/// The same type with the same qualifiers: a 'const T *' turned into a 'T *'
/// would let the callback write what the caller only lent to be read.
bool samePointee(ASTContext &Ctx, QualType A, QualType B) {
  return !A.isNull() && !B.isNull() &&
         Ctx.getCanonicalType(A) == Ctx.getCanonicalType(B);
}

/// A function whose 'void *' parameter has a deferred conversion, keyed by
/// canonical declaration.
struct Candidate {
  const FunctionDecl *Fn = nullptr;
  llvm::SmallVector<const SafeCState::CallbackCast *, 2> Casts;
};

/// Every call and every reference to a function, outside system headers.
struct Walk : RecursiveASTVisitor<Walk> {
  SourceManager &SM;
  explicit Walk(SourceManager &SM) : SM(SM) {}
  // Function names that are a call's callee or the callback of an annotated
  // call: any other is an address that may go anywhere.
  llvm::DenseSet<const DeclRefExpr *> Placed;
  struct Use {
    const CallExpr *Call;
    // The callback's parameter that receives 'user', or ~0u for a direct
    // call of the function itself.
    unsigned Position;
    const Expr *User;
  };
  llvm::DenseMap<const FunctionDecl *, llvm::SmallVector<Use, 2>> Uses;
  llvm::DenseMap<const FunctionDecl *, const DeclRefExpr *> Escapes;
  llvm::SmallVector<const FunctionDecl *, 4> Annotated;
  llvm::SmallVector<const CallExpr *, 4> AnnotatedCalls;

  bool TraverseDecl(Decl *D) {
    if (D && !isa<TranslationUnitDecl>(D) && SM.isInSystemHeader(D->getLocation()))
      return true;
    return RecursiveASTVisitor::TraverseDecl(D);
  }
  bool VisitFunctionDecl(FunctionDecl *F) {
    if (F->hasAttr<CallbackAttr>())
      Annotated.push_back(F);
    return true;
  }
  bool VisitCallExpr(CallExpr *C) {
    if (const DeclRefExpr *R = refTo(C->getCallee()))
      if (const auto *F = dyn_cast<FunctionDecl>(R->getDecl())) {
        Placed.insert(R);
        Uses[F->getCanonicalDecl()].push_back({C, ~0u, nullptr});
      }
    const FunctionDecl *Callee = C->getDirectCallee();
    std::optional<safec::CallbackPair> P = safec::callbackPair(Callee);
    if (!P || P->Callback >= C->getNumArgs() || P->User >= C->getNumArgs())
      return true;
    AnnotatedCalls.push_back(C);
    const DeclRefExpr *R = refTo(C->getArg(P->Callback));
    if (const auto *F = R ? dyn_cast<FunctionDecl>(R->getDecl()) : nullptr) {
      Placed.insert(R);
      Uses[F->getCanonicalDecl()].push_back({C, P->Position, C->getArg(P->User)});
    }
    return true;
  }
  // Bounds checks visit a call's arguments before the call, so a name is
  // judged once the whole file has been seen.
  llvm::SmallVector<const DeclRefExpr *, 16> Names;
  bool VisitDeclRefExpr(DeclRefExpr *E) {
    if (isa<FunctionDecl>(E->getDecl()))
      Names.push_back(E);
    return true;
  }
  void finish() {
    for (const DeclRefExpr *E : Names)
      if (!Placed.count(E))
        Escapes.try_emplace(cast<FunctionDecl>(E->getDecl())->getCanonicalDecl(), E);
  }
};

/// References to \p P in \p Body that are not one of \p Allowed.
struct ParamUses : RecursiveASTVisitor<ParamUses> {
  const ParmVarDecl *P;
  const llvm::DenseSet<const Expr *> &Allowed;
  const DeclRefExpr *Other = nullptr;
  ParamUses(const ParmVarDecl *P, const llvm::DenseSet<const Expr *> &Allowed)
      : P(P), Allowed(Allowed) {}
  bool VisitDeclRefExpr(DeclRefExpr *E) {
    if (E->getDecl() == P && !Allowed.count(E) && !Other)
      Other = E;
    return true;
  }
};

/// The body of an annotated function, unless '__unsafe': 'user' only goes to
/// 'cb', and 'cb' only gets 'user' (or both go on to another such call).
/// Otherwise the attribute would be a promise nothing keeps.
struct Promise : RecursiveASTVisitor<Promise> {
  Sema &S;
  explicit Promise(Sema &S) : S(S) {}
  const ParmVarDecl *Cb = nullptr, *User = nullptr;
  safec::CallbackPair Pair;
  llvm::DenseSet<const DeclRefExpr *> Allowed;
  const DeclRefExpr *Broken = nullptr;
  bool VisitCallExpr(CallExpr *C) {
    const DeclRefExpr *Callee = refTo(C->getCallee());
    if (Callee && Callee->getDecl() == Cb) {
      Allowed.insert(Callee);
      const DeclRefExpr *U = Pair.Position < C->getNumArgs()
                                 ? refTo(C->getArg(Pair.Position))
                                 : nullptr;
      if (U && U->getDecl() == User)
        Allowed.insert(U);
      else if (!Broken && !S.isInSafeCUnsafeRegion(C->getExprLoc()))
        Broken = Callee; // 'cb' called with another pointer than 'user'
      return true;
    }
    std::optional<safec::CallbackPair> Q = safec::callbackPair(C->getDirectCallee());
    if (!Q || Q->Position != Pair.Position || (!Pair.Later && Q->Later) ||
        Q->Callback >= C->getNumArgs() || Q->User >= C->getNumArgs())
      return true;
    const DeclRefExpr *F = refTo(C->getArg(Q->Callback)),
                      *U = refTo(C->getArg(Q->User));
    if (F && U && F->getDecl() == Cb && U->getDecl() == User) {
      Allowed.insert(F);
      Allowed.insert(U);
    }
    return true;
  }
  llvm::SmallVector<const DeclRefExpr *, 4> Refs;
  bool VisitDeclRefExpr(DeclRefExpr *E) {
    if (E->getDecl() == Cb || E->getDecl() == User)
      Refs.push_back(E);
    return true;
  }
  void finish() {
    // (An '__unsafe { }' block is the program's word, as a library's is.)
    for (const DeclRefExpr *E : Refs)
      if (!Allowed.count(E) && !Broken &&
          !S.isInSafeCUnsafeRegion(E->getExprLoc()))
        Broken = E;
  }
};

} // namespace

bool clang::deferSafeCCallbackCast(Sema &S, const Expr *Src, QualType To,
                                   SourceLocation Loc) {
  if (S.inSafeCUnsafeParse() || S.isInSafeCUnsafeRegion(Loc) ||
      !To->isPointerType())
    return false;
  const auto *R = dyn_cast<DeclRefExpr>(safec::peelBounds(Src));
  const auto *P = R ? dyn_cast<ParmVarDecl>(R->getDecl()) : nullptr;
  if (!P || !P->getType()->isVoidPointerType() ||
      !isa<FunctionDecl>(P->getDeclContext()))
    return false;
  S.safeC().CallbackCasts.push_back(
      {P, R, Src->getType(), To, Loc, Src->getSourceRange()});
  return true;
}

bool clang::isSafeCCallbackUserArg(const CallExpr *Call, unsigned Arg) {
  const FunctionDecl *F = Call->getDirectCallee();
  if (std::optional<safec::CallbackPair> P = safec::callbackPair(F))
    return P->User == Arg;
  return false;
}

void clang::checkSafeCCallbacks(Sema &S) {
  ASTContext &Ctx = S.Context;
  SourceManager &SM = S.getSourceManager();
  Walk W(SM);
  W.TraverseDecl(Ctx.getTranslationUnitDecl());
  W.finish();

  for (const FunctionDecl *F : W.Annotated) {
    std::optional<safec::CallbackPair> P = safec::callbackPair(F);
    if (!P) {
      S.SafeCDiag(F->getAttr<CallbackAttr>()->getLocation(), "callback-attr");
      continue;
    }
    const Stmt *Body = F->getBody();
    if (!F->doesThisDeclarationHaveABody() || !Body ||
        S.isInSafeCUnsafeRegion(Body->getBeginLoc()))
      continue;
    Promise Pr(S);
    Pr.Cb = F->getParamDecl(P->Callback);
    Pr.User = F->getParamDecl(P->User);
    Pr.Pair = *P;
    Pr.TraverseStmt(const_cast<Stmt *>(Body));
    Pr.finish();
    if (Pr.Broken)
      S.SafeCDiag(Pr.Broken->getExprLoc(), "callback-promise")
          << F << Pr.Cb << Pr.User;
  }

  // The conversions, by parameter.
  llvm::MapVector<const ParmVarDecl *, Candidate> ByParam;
  for (const SafeCState::CallbackCast &C : S.safeC().CallbackCasts) {
    Candidate &Cand = ByParam[C.Param];
    Cand.Fn = cast<FunctionDecl>(C.Param->getDeclContext());
    Cand.Casts.push_back(&C);
  }
  for (auto &[P, Cand] : ByParam) {
    const FunctionDecl *F = Cand.Fn;
    const SafeCState::CallbackCast &First = *Cand.Casts.front();
    QualType T = First.To->getPointeeType();
    // Why the conversion is not allowed: a note, given after its error.
    std::function<void()> Why;
    llvm::DenseSet<const Expr *> Refs;
    for (const auto *C : Cand.Casts)
      Refs.insert(C->Ref);
    if (F->isExternallyVisible() || !F->doesThisDeclarationHaveABody()) {
      Why = [&] { S.SafeCDiag(F->getLocation(), "callback-not-static") << F; };
    }
    for (const auto *C : Cand.Casts)
      if (!Why && !samePointee(Ctx, C->To->getPointeeType(), T))
        Why = [&, C] {
          S.SafeCDiag(C->Loc, "callback-two-types") << F << C->To;
        };
    if (!Why && F->getBody()) {
      ParamUses U(P, Refs);
      U.TraverseStmt(F->getBody());
      if (const DeclRefExpr *O = U.Other)
        Why = [&, O] {
          S.SafeCDiag(O->getExprLoc(), "callback-other-use") << F << First.To;
        };
    }
    if (!Why)
      if (auto It = W.Escapes.find(F->getCanonicalDecl()); It != W.Escapes.end()) {
        const DeclRefExpr *E = It->second;
        Why = [&, E] { S.SafeCDiag(E->getExprLoc(), "callback-escapes") << F; };
      }
    if (!Why)
      for (const Walk::Use &U : W.Uses.lookup(F->getCanonicalDecl())) {
        unsigned Index = P->getFunctionScopeIndex();
        const Expr *Arg = U.User;
        if (U.Position == ~0u)
          Arg = Index < U.Call->getNumArgs() ? U.Call->getArg(Index) : nullptr;
        else if (U.Position != Index) {
          Why = [&, U] {
            S.SafeCDiag(U.Call->getExprLoc(), "callback-wrong-position") << F;
          };
          break;
        }
        // A null user is never turned into anything the callback reads.
        if (!Arg || Arg->isNullPointerConstant(Ctx, Expr::NPC_ValueDependentIsNotNull))
          continue;
        QualType Got = writtenPointee(Arg);
        if (!samePointee(Ctx, Got, T)) {
          QualType Shown = safec::peelBounds(Arg)->getType();
          Why = [&, Arg, Shown] {
            S.SafeCDiag(Arg->getExprLoc(), "callback-wrong-user")
                << F << Shown << First.To;
          };
          break;
        }
      }
    if (!Why) {
      const_cast<ParmVarDecl *>(P)->addAttr(AnnotateAttr::CreateImplicit(
          Ctx, safec::CheckedCallbackUser, nullptr, 0));
      continue;
    }
    // Why it is not a checked callback, said only of a function some call
    // declared 'callback(...)' is given: any other is not meant as one.
    bool Paired = llvm::any_of(W.Uses.lookup(F->getCanonicalDecl()),
                               [](const Walk::Use &U) { return U.Position != ~0u; });
    for (const auto *C : Cand.Casts) {
      S.Diag(C->Loc, diag::warn_safe_c_void_pointer_cast)
          << C->From << C->To << C->Range;
      S.SafeCDiag(C->Loc, "void-cast-fix");
      if (Paired)
        Why();
    }
  }

  // A 'void *' that holds pointers is safe to hand over only to a callback
  // that reads it as its own type.
  for (const CallExpr *C : W.AnnotatedCalls) {
    std::optional<safec::CallbackPair> P = safec::callbackPair(C->getDirectCallee());
    const Expr *Arg = C->getArg(P->User);
    QualType T = writtenPointee(Arg);
    if (T.isNull() || T->isVoidType() || T->isIncompleteType() ||
        safec::isPlainData(Ctx, T, /*VoidIsPlain=*/true))
      continue;
    const FunctionDecl *Cb = functionRef(C->getArg(P->Callback));
    if (Cb && Cb->getDefinition())
      Cb = Cb->getDefinition();
    if (Cb && P->Position < Cb->getNumParams() &&
        safec::checkedCallbackUser(Cb->getParamDecl(P->Position)))
      continue;
    S.SafeCDiag(Arg->getExprLoc(), "void-param-holds-pointers")
        << T << C->getDirectCallee() << Arg->getSourceRange();
  }
}
