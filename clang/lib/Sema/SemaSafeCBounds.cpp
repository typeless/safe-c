//===--- SemaSafeCBounds.cpp - Safe C static bounds -----------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// Safe C static bounds (safe-c-notes/static-bounds.md), for a function whose
// bounds are proven (safec::boundsProven). Every expression in it at which
// CodeGen would emit a bounds check is an obligation. A flow-sensitive
// analysis over the CFG proves it from facts of the form 'x - y <= c' between
// integer variables (and ghost variables for the offset and count of local
// pointers), or reports it with the check to write. CodeGen emits no check for
// a proven obligation, keeps it for one in __unsafe code or a system header,
// and treats any other as a compiler bug.
//
// Values are mathematical integers. Signed arithmetic of int rank or more is
// exact because Safe C traps signed overflow; unsigned arithmetic is exact
// only where the facts show it does not wrap. Pointer offsets and counts are
// in bytes from the pointer's lower bound.
//
//===----------------------------------------------------------------------===//

#include "SafeCBoundsFacts.h"
#include "SemaSafeCBounds.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Attr.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ParentMap.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/SafeCTypes.h"
#include "clang/AST/StmtVisitor.h"
#include "clang/Analysis/AnalysisDeclContext.h"
#include "clang/Analysis/CFG.h"
#include "clang/Basic/Builtins.h"
#include "llvm/Support/MathExtras.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Lex/Lexer.h"
#include "clang/Sema/Sema.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/ScopeExit.h"
#include "llvm/ADT/SmallSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/SaveAndRestore.h"
#include "llvm/Support/raw_ostream.h"
#include <functional>
#include <map>
#include <optional>
#include <set>

using namespace clang;

// Forces the CodeGen backstop in tests: proofs are made but not recorded.
static llvm::cl::opt<bool> SafeCBoundsDropProofs(
    "safe-c-bounds-drop-proofs", llvm::cl::Hidden, llvm::cl::init(false),
    llvm::cl::desc("Safe C: do not record proven bounds obligations (tests "
                   "the CodeGen backstop)"));

namespace {

using VarId = safec::DiffFacts::VarId;
constexpr VarId Zero = safec::DiffFacts::Zero;
constexpr int64_t Big = safec::DiffFacts::Big;

/// S * V + C, or C alone when V is Zero. S > 0.
struct Term {
  bool Known = false;
  VarId V = Zero;
  int64_t S = 1;
  int64_t C = 0;
  static Term cst(int64_t C) { return {true, Zero, 1, C}; }
  static Term var(VarId V, int64_t C = 0) { return {true, V, 1, C}; }
  bool isConst() const { return Known && V == Zero; }
};

static bool addOv(int64_t A, int64_t B, int64_t &R) {
  return safec::DiffFacts::addOv(A, B, R);
}
static bool mulOv(int64_t A, int64_t B, int64_t &R) {
  return llvm::MulOverflow(A, B, R) || R > Big || R < -Big;
}

static int64_t floorDiv(int64_t A, int64_t B) {
  int64_t Q = A / B;
  if ((A % B != 0) && ((A < 0) != (B < 0)))
    --Q;
  return Q;
}

static Term addTerms(Term A, Term B) {
  if (!A.Known || !B.Known)
    return {};
  int64_t C;
  if (addOv(A.C, B.C, C))
    return {};
  if (A.V == Zero)
    return {true, B.V, B.S, C};
  if (B.V == Zero)
    return {true, A.V, A.S, C};
  return {};
}
static Term scaleTerm(Term A, int64_t K) {
  if (!A.Known || K <= 0)
    return {};
  Term R = A;
  if (mulOv(A.S, K, R.S) || mulOv(A.C, K, R.C))
    return {};
  return R;
}
static Term negConst(Term A) {
  if (!A.isConst())
    return {};
  return Term::cst(-A.C);
}

/// What is known at one point of the function.
struct State {
  bool Live = false;
  safec::DiffFacts D;
  /// Local pointers whose ghost offset and count are known, with the bytes one
  /// ghost step stands for.
  llvm::DenseMap<const VarDecl *, int64_t> Unit;
  /// For each variable, the derived variables that read it, with its
  /// coefficient there (Analyzer::derived). Every change to a variable goes
  /// through kill or shift, which carry it to them, so a fact on a derived
  /// variable is always a fact on the sum it stands for.
  using DepMap =
      llvm::DenseMap<VarId, llvm::SmallVector<std::pair<VarId, int64_t>, 2>>;
  const DepMap *Deps = nullptr;
  /// Local null-terminated pointers whose current element is known not to
  /// be the terminator, so one step forward stays within the string. Sorted.
  llvm::SmallVector<const VarDecl *, 2> NonTerm;
  bool nonTerm(const VarDecl *VD) const {
    return llvm::is_contained(NonTerm, VD);
  }
  void setNonTerm(const VarDecl *VD) {
    if (!nonTerm(VD))
      NonTerm.insert(llvm::lower_bound(NonTerm, VD), VD);
  }
  void dropNonTerm(const VarDecl *VD) { llvm::erase(NonTerm, VD); }
  void keepNonTermOf(const State &O) {
    llvm::erase_if(NonTerm, [&](const VarDecl *VD) { return !O.nonTerm(VD); });
    llvm::erase_if(TermPaths, [&](const auto &P) {
      return !llvm::is_contained(O.TermPaths, P);
    });
  }
  /// Pointer fields of locals (by path key, with the local) a branch showed
  /// hold a terminator within their bounds ('s.p[s.len - 1] == 0').
  llvm::SmallVector<std::pair<std::string, const VarDecl *>, 1> TermPaths;

  std::optional<int64_t> get(VarId X, VarId Y) const { return D.get(X, Y); }

  /// Adds x - y <= c and closes the set again.
  void addLE(VarId X, VarId Y, int64_t C) {
    if (!Live || C > Big || C < -Big)
      return;
    if (X == Y ? C < 0 : !D.add(X, Y, C))
      Live = false;
  }
  void kill(VarId X) {
    D.drop(X);
    if (Deps)
      if (auto It = Deps->find(X); It != Deps->end())
        for (auto [Dv, C] : It->second)
          kill(Dv);
  }
  /// x becomes x + k.
  void shift(VarId X, int64_t K) {
    D.shift(X, K);
    if (Deps)
      if (auto It = Deps->find(X); It != Deps->end())
        for (auto [Dv, C] : It->second)
          shift(Dv, C * K);
  }
  std::optional<int64_t> ub(VarId X) const { return get(X, Zero); }
  std::optional<int64_t> lb(VarId X) const {
    if (auto V = get(Zero, X))
      return -*V;
    return std::nullopt;
  }
  bool operator==(const State &O) const {
    if (Live != O.Live)
      return false;
    if (!Live)
      return true;
    return D == O.D && Unit == O.Unit && NonTerm == O.NonTerm &&
           TermPaths == O.TermPaths;
  }
};

/// Joins B into A (A becomes the weaker of the two).
static void joinInto(State &A, const State &B) {
  if (!B.Live)
    return;
  if (!A.Live) {
    A = B;
    return;
  }
  A.D.join(B.D);
  llvm::SmallVector<const VarDecl *, 4> DelU;
  for (auto &[VD, U] : A.Unit) {
    auto It = B.Unit.find(VD);
    if (It == B.Unit.end() || It->second != U)
      DelU.push_back(VD);
  }
  for (const VarDecl *VD : DelU)
    A.Unit.erase(VD);
  A.keepNonTermOf(B);
}

/// Keeps only what Old already said and New still says, unweakened: the facts
/// at a loop head are the ones the back edge preserves.
static void widen(State &New, const State &Old) {
  if (!Old.Live || !New.Live)
    return;
  New.D.widen(Old.D);
  New.keepNonTermOf(Old);
}

//===--- Library facts
//------------------------------------------------------===//
//
// A _Pre, and what Safe C knows of some C library results: comparisons read
// over mathematical integers ('off + 4 <= n' means it with off and n as plain
// numbers) into atoms 'X - Y <= C' or 'X - Y != C', each X and Y a parameter,
// the result or nothing (0). A caller proves exactly the atoms of a _Pre, and
// the callee assumes exactly them.

struct CLeaf {
  enum Kind : uint8_t { None, Param, Result } K = None;
  unsigned Idx = 0;
  bool operator==(const CLeaf &O) const { return K == O.K && Idx == O.Idx; }
};

/// X - Y <= C, or X - Y != C.
struct CAtom {
  CLeaf X, Y;
  int64_t C = 0;
  bool NE = false;
};

/// One comparison as written (null for a library fact) and what it says.
struct CCmp {
  const BinaryOperator *Src = nullptr;
  llvm::SmallVector<CAtom, 2> Atoms;
};
using CCond = llvm::SmallVector<CCmp, 2>;

enum class CErr {
  None,
  Form,  // not allowed in a condition
  Shape, // more than two values, or one twice
};

class CondReader {
  const ASTContext &Ctx;
  const FunctionDecl *Owner;

public:
  const Expr *Bad = nullptr;
  CErr Err = CErr::None;
  CondReader(const ASTContext &Ctx, const FunctionDecl *Owner)
      : Ctx(Ctx), Owner(Owner) {}

  bool read(const Expr *E, CCond &Out) {
    E = E->IgnoreParenImpCasts();
    const auto *BO = dyn_cast<BinaryOperator>(E);
    if (BO && BO->getOpcode() == BO_LAnd)
      return read(BO->getLHS(), Out) && read(BO->getRHS(), Out);
    if (!BO || !BO->isComparisonOp())
      return fail(E, CErr::Form);
    // A = LHS - RHS.
    Lin A;
    int64_t KA = 0;
    if (!lin(BO->getLHS(), 1, A, KA) || !lin(BO->getRHS(), -1, A, KA))
      return false;
    if (A.empty())
      return fail(BO, CErr::Form);
    CCmp C;
    C.Src = BO;
    // Sign * A <= Bound.
    auto Make = [&](int64_t Sign, int64_t Bound, bool NE) {
      llvm::SmallVector<std::pair<CLeaf, int64_t>, 4> Sum;
      for (auto &[Lf, Co] : A) {
        const CLeaf &L = Lf;
        auto It = llvm::find_if(Sum, [&L](auto &P) { return P.first == L; });
        if (It == Sum.end())
          Sum.push_back({L, Sign * Co});
        else
          It->second += Sign * Co;
      }
      CAtom At;
      At.NE = NE;
      for (auto &[L, Co] : Sum) {
        if (Co == 0)
          continue;
        if (Co == 1 && At.X.K == CLeaf::None)
          At.X = L;
        else if (Co == -1 && At.Y.K == CLeaf::None)
          At.Y = L;
        else
          return fail(BO, CErr::Shape);
      }
      if (At.X.K == CLeaf::None && At.Y.K == CLeaf::None)
        return fail(BO, CErr::Form);
      if (addOv(Bound, -Sign * KA, At.C))
        return fail(BO, CErr::Form);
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
      Out.push_back(std::move(C));
    return Ok;
  }

  /// What E names, if it is a leaf.
  std::optional<CLeaf> leaf(const Expr *E) {
    const auto *DRE = dyn_cast<DeclRefExpr>(E->IgnoreParenImpCasts());
    if (!DRE)
      return std::nullopt;
    const auto *P = dyn_cast<ParmVarDecl>(DRE->getDecl());
    if (!P || P->getFunctionScopeIndex() >= Owner->getNumParams() ||
        Owner->getParamDecl(P->getFunctionScopeIndex()) != P ||
        !P->getType()->isIntegralOrEnumerationType() ||
        P->getType().isVolatileQualified()) {
      fail(E, CErr::Form);
      return std::nullopt;
    }
    CLeaf L;
    L.K = CLeaf::Param;
    L.Idx = P->getFunctionScopeIndex();
    return L;
  }

private:
  using Lin = llvm::SmallVector<std::pair<CLeaf, int64_t>, 4>;

  bool fail(const Expr *E, CErr R) {
    if (Err == CErr::None) {
      Bad = E;
      Err = R;
    }
    return false;
  }

  bool lin(const Expr *E, int64_t Sign, Lin &L, int64_t &KA) {
    E = E->IgnoreParens();
    if (const auto *ICE = dyn_cast<ImplicitCastExpr>(E)) {
      switch (ICE->getCastKind()) {
      case CK_IntegralCast:
      case CK_LValueToRValue:
      case CK_NoOp:
      case CK_IntegralToBoolean:
        return lin(ICE->getSubExpr(), Sign, L, KA);
      default:
        return fail(E, CErr::Form);
      }
    }
    if (const auto *BO = dyn_cast<BinaryOperator>(E);
        BO && (BO->getOpcode() == BO_Add || BO->getOpcode() == BO_Sub))
      return lin(BO->getLHS(), Sign, L, KA) &&
             lin(BO->getRHS(), BO->getOpcode() == BO_Add ? Sign : -Sign, L, KA);
    if (const auto *UO = dyn_cast<UnaryOperator>(E);
        UO && (UO->getOpcode() == UO_Minus || UO->getOpcode() == UO_Plus))
      return lin(UO->getSubExpr(), UO->getOpcode() == UO_Minus ? -Sign : Sign,
                 L, KA);
    const auto *DRE = dyn_cast<DeclRefExpr>(E);
    if (isa<IntegerLiteral, CharacterLiteral, UnaryExprOrTypeTraitExpr>(E) ||
        (DRE && isa<EnumConstantDecl>(DRE->getDecl()))) {
      Expr::EvalResult R;
      if (E->isValueDependent() || !E->EvaluateAsInt(R, Ctx))
        return fail(E, CErr::Form);
      llvm::APSInt V = R.Val.getInt();
      if (V.isSigned() ? V.getSignificantBits() > 61 : V.getActiveBits() > 60)
        return fail(E, CErr::Form);
      if (addOv(KA, Sign * V.getExtValue(), KA))
        return fail(E, CErr::Form);
      return true;
    }
    if (auto Lf = leaf(E)) {
      L.push_back({*Lf, Sign});
      return true;
    }
    return fail(E, CErr::Form);
  }
};

/// The declaration that states the _Pre of a function, or null.
static const FunctionDecl *preDecl(const FunctionDecl *FD) {
  if (FD)
    for (const FunctionDecl *R : FD->redecls())
      if (R->hasAttr<SafeCPreAttr>())
        return R;
  return nullptr;
}

/// The _Pre of a function. One that does not read was reported where it was
/// written, and its attribute dropped.
static CCond preOf(const ASTContext &Ctx, const FunctionDecl *FD) {
  CCond C;
  if (const FunctionDecl *Stated = preDecl(FD))
    for (const auto *A : Stated->specific_attrs<SafeCPreAttr>())
      CondReader(Ctx, Stated).read(A->getCond(), C);
  return C;
}
static bool hasPre(const FunctionDecl *FD) { return preDecl(FD); }

/// Every call in a body to a function with a _Pre, wherever it is written (a
/// variable array's size inside a cast, say).
struct PreCalls : RecursiveASTVisitor<PreCalls> {
  llvm::SmallVector<const CallExpr *, 4> Calls;
  bool VisitCallExpr(CallExpr *CE) {
    if (hasPre(CE->getDirectCallee()))
      Calls.push_back(CE);
    return true;
  }
};

/// Results of C library functions (static-bounds.md, "Library facts"); true
/// for glibc, musl, picolibc and Apple's libc.
static void libraryPost(const ASTContext &Ctx, const FunctionDecl *FD,
                        CCond &C) {
  if (!FD->getIdentifier() || !FD->isExternC() ||
      !FD->getReturnType()->isIntegerType())
    return;
  struct Fact {
    const char *Name;
    unsigned NParams, Count;
    bool MinusOne; // the result is -1 on error, never below
  };
  static const Fact Facts[] = {
      {"read", 3, 2, true},     {"pread", 4, 2, true},  {"recv", 4, 2, true},
      {"recvfrom", 6, 2, true}, {"fread", 4, 2, false}, {"fwrite", 4, 2, false},
      {"strnlen", 2, 1, false},
  };
  // A byte read as unsigned char, or EOF (-1 in each of those libcs).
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
    CLeaf R{CLeaf::Result, 0};
    CCmp Lo, Hi;
    Lo.Atoms.push_back({CLeaf(), R, 1, false});   // return >= -1
    Hi.Atoms.push_back({R, CLeaf(), 255, false}); // return <= 255
    C.push_back(Lo);
    C.push_back(Hi);
    return;
  }
  for (const Fact &F : Facts) {
    if (FD->getName() != F.Name || FD->getNumParams() != F.NParams ||
        !FD->getParamDecl(F.Count)->getType()->isUnsignedIntegerType())
      continue;
    CLeaf R{CLeaf::Result, 0}, N{CLeaf::Param, F.Count};
    CCmp Cmp;
    Cmp.Atoms.push_back({R, N, 0, false}); // return <= count
    if (F.MinusOne)
      Cmp.Atoms.push_back({CLeaf(), R, 1, false}); // return >= -1
    C.push_back(Cmp);
    return;
  }
}

enum class OblKind {
  Subscript,
  Deref,
  Member,
  ToSingle,
  ToIndexable,
  IndexableArith,
  BoundsCheck,
  FlexCount,
  Ctype,
  TermStep,
  TermAssign,
  TermFromIndexable,
  Pre, // a call to a function with a _Pre
  // Safe C++: the checks hardened libc++ makes (and the ones CodeGen makes on
  // a const table or argv), which the optimizer removes once they are proven.
  CxxIndex,    // 'v[i]', 'table[i]', 'argv[i]': i < size
  CxxNonEmpty, // front(), back(), pop_back(): size >= 1
  CxxSlice,    // first(n), last(n), subspan(o, n), remove_prefix(n)
  CxxIter,     // an operator on a library iterator, outside a range-for
  CxxNoSize,   // 'd[i]', front(), pop() on a container with no ghost count
  CxxDefault,  // any of these in a default argument or member initializer
};

//===--- Safe C++ containers
//-----------------------------------------------===//
//
// A proven C++ function indexes std::vector, std::basic_string, std::span,
// std::basic_string_view and std::array. Each container a local or parameter
// names has a ghost count, its size(); std::array (and a span of fixed
// extent) has a constant one.

enum class CxxCont { None, Vector, String, Span, StringView, Array };

static const CXXRecordDecl *stdRecord(QualType T) {
  const auto *RD = T.getNonReferenceType()->getAsCXXRecordDecl();
  if (!RD || !RD->isInStdNamespace() || !RD->getIdentifier())
    return nullptr;
  // A class of that name outside the library is not the library's.
  const SourceManager &SM = RD->getASTContext().getSourceManager();
  const Decl *Where = RD;
  if (const auto *CTSD = dyn_cast<ClassTemplateSpecializationDecl>(RD))
    Where = CTSD->getSpecializedTemplate();
  if (!SM.isInSystemHeader(Where->getLocation()))
    return nullptr;
  return RD;
}

/// The container kind of T (or of what T refers to), and its constant size
/// when the type fixes it.
static CxxCont cxxContKind(QualType T, std::optional<int64_t> *Fixed = nullptr) {
  if (Fixed)
    *Fixed = std::nullopt;
  const CXXRecordDecl *RD = stdRecord(T);
  if (!RD)
    return CxxCont::None;
  StringRef N = RD->getName();
  CxxCont K = N == "vector"              ? CxxCont::Vector
              : N == "basic_string"      ? CxxCont::String
              : N == "span"              ? CxxCont::Span
              : N == "basic_string_view" ? CxxCont::StringView
              : N == "array"             ? CxxCont::Array
                                         : CxxCont::None;
  if (Fixed && (K == CxxCont::Array || K == CxxCont::Span))
    if (const auto *CTSD = dyn_cast<ClassTemplateSpecializationDecl>(RD)) {
      const TemplateArgumentList &A = CTSD->getTemplateArgs();
      if (A.size() >= 2 && A[1].getKind() == TemplateArgument::Integral) {
        llvm::APSInt V = A[1].getAsIntegral();
        // A span of dynamic_extent (size_t(-1)) has no fixed size.
        if (V.getActiveBits() <= 61)
          *Fixed = int64_t(V.getZExtValue());
      }
    }
  return K;
}

/// A library iterator (vector's bounded iterator, span's, a reverse
/// iterator, ...): its operators check bounds in hardened libc++.
static bool cxxIsIter(QualType T) {
  const CXXRecordDecl *RD = stdRecord(T);
  return RD && RD->getName().contains("iter");
}

/// A library class whose element access is checked when the program runs, and
/// whose size has no ghost count, so nothing here can be proven: std::deque,
/// std::list, std::queue, ... Not a map, whose 'm[k]' adds a missing key, and
/// not a smart pointer.
static bool cxxChecksUnknownSize(QualType T) {
  const CXXRecordDecl *RD = stdRecord(T);
  if (!RD || cxxContKind(T) != CxxCont::None || cxxIsIter(T) ||
      RD->getName().ends_with("_ptr"))
    return false;
  ASTContext &Ctx = RD->getASTContext();
  return RD->lookup(&Ctx.Idents.get("mapped_type")).empty();
}

/// What the library's API notes say a std member does: it reads the object
/// and leaves its structure (so its size) alone.
static bool cxxReads(const CXXMethodDecl *MD) {
  if (MD->isConst() || MD->isStatic())
    return true;
  const auto *A = MD->getAttr<SafeCXXEffectAttr>();
  return A && A->getEffect() == SafeCXXEffectAttr::Reads;
}

/// An object of type T can't change through a const lvalue: it is const and
/// has no mutable field.
static bool cxxConstObj(QualType T) {
  T = T.getNonReferenceType();
  if (!T.isConstQualified())
    return false;
  const auto *RD = T->getAsCXXRecordDecl();
  return !RD || !RD->hasDefinition() || !RD->hasMutableFields();
}

/// The type of the parameter argument I of a call or construction binds,
/// or null (a variadic argument, a call through a pointer). An overloaded
/// operator that is a member takes its object as argument 0.
static QualType cxxParamType(const Expr *Call, unsigned I) {
  const FunctionDecl *FD = nullptr;
  if (const auto *CE = dyn_cast<CXXConstructExpr>(Call))
    FD = CE->getConstructor();
  else if (const auto *CE = dyn_cast<CallExpr>(Call)) {
    FD = CE->getDirectCallee();
    if (isa<CXXOperatorCallExpr>(CE) && isa_and_nonnull<CXXMethodDecl>(FD) &&
        !cast<CXXMethodDecl>(FD)->isExplicitObjectMemberFunction()) {
      if (I == 0)
        return QualType();
      --I;
    }
  }
  if (!FD || I >= FD->getNumParams())
    return QualType();
  return FD->getParamDecl(I)->getType();
}

/// A parameter of type T may write what its argument names.
static bool cxxWritableRef(QualType T) {
  return T.isNull() || !T->isReferenceType() ||
         !cxxConstObj(T->getPointeeType());
}

/// 'v.operator[](i)', '(*it).operator*()': an operator called by its name is a
/// member call, not a CXXOperatorCallExpr. The operator, or OO_None.
static OverloadedOperatorKind cxxNamedOp(const Expr *E) {
  const auto *MCE = dyn_cast<CXXMemberCallExpr>(E);
  const CXXMethodDecl *MD = MCE ? MCE->getMethodDecl() : nullptr;
  return MD ? MD->getOverloadedOperator() : OO_None;
}

/// The container of a checked 'c[i]', in either spelling, or null for a
/// built-in subscript.
static const Expr *cxxSubscriptObj(const Expr *E) {
  if (const auto *OCE = dyn_cast<CXXOperatorCallExpr>(E))
    return OCE->getArg(0);
  if (const auto *MCE = dyn_cast<CXXMemberCallExpr>(E))
    return MCE->getImplicitObjectArgument();
  return nullptr;
}

struct Obligation {
  const Expr *E;
  OblKind Kind;
};

/// What is known about a pointer value: its offset from its lower bound and
/// the size of its bounds, both in bytes.
struct PtrVal {
  bool Known = false;
  bool Null = false;
  Term Off, Cnt;
  /// How the count reads in the source, in elements of CountElem bytes.
  std::string CountText;
  int64_t CountElem = 0;
  /// Bytes from the pointer to where CountText starts counting.
  int64_t CountOff = 0;
  /// Where the bounds come from (an opaque value, or a local pointer read
  /// in the current state); two pointers compare only if both come from the
  /// same one.
  const void *Root = nullptr;
};

static bool isCtypeCall(const CallExpr *CE) {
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

static bool isWidePtr(QualType T) {
  const auto *PT = T->getAs<PointerType>();
  return PT && !PT->hasRawPointerLayout();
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

/// Finds every obligation in a body, as CodeGen decides where to check.
class Collector {
public:
  llvm::SmallVector<Obligation, 32> Obls;
  llvm::DenseSet<const VarDecl *> AddressTaken;
  llvm::DenseSet<const Stmt *> Seen;
  /// Where a parameter is first assigned, incremented or has its address
  /// taken.
  llvm::DenseMap<const ParmVarDecl *, std::pair<SourceLocation, bool>>
      ParamWrites;
  /// Safe C++: the function, its parents, and the iterator operators a
  /// range-for writes for itself (checked by the loop's own condition).
  bool CXX = false;
  const Decl *D = nullptr;
  const ParentMap *PM = nullptr;
  llvm::DenseSet<const Expr *> RangeInits;
  /// The iterator operators of each range-for, and whether the loop is known
  /// to stay in its container.
  llvm::DenseMap<const Expr *, std::pair<const CXXForRangeStmt *, bool>>
      RangeForOps;

  /// -fsafe-c-bounds=proven checks a default expression where it is written
  /// (checkSafeCXXDefaultBounds), so not again at each use.
  bool DefaultsDone = false;

  /// E is a default argument or default member initializer: no test in the
  /// program can come before it, so no access in it is proven.
  void walkDefault(const Expr *E) {
    size_t First = Obls.size();
    walk(E, nullptr);
    for (size_t I = First; I < Obls.size(); ++I)
      Obls[I].Kind = OblKind::CxxDefault;
  }

  void walk(const Stmt *S, const Stmt *Parent) {
    if (!S || !Seen.insert(S).second)
      return;
    if (isa<UnaryExprOrTypeTraitExpr, OffsetOfExpr, BlockExpr>(S))
      return;
    if (CXX && isa<CXXNoexceptExpr, RequiresExpr>(S))
      return;
    if (CXX)
      if (const auto *LE = dyn_cast<LambdaExpr>(S)) {
        // The body is another function, checked (or not) on its own. A
        // capture by reference lets it change the variable at any call.
        for (const LambdaCapture &C : LE->captures())
          if (C.capturesVariable() && C.getCaptureKind() == LCK_ByRef)
            if (const auto *VD = dyn_cast<VarDecl>(C.getCapturedVar()))
              AddressTaken.insert(VD);
        for (const Expr *I : LE->capture_inits())
          walk(I, S);
        return;
      }
    if (CXX)
      if (const auto *RF = dyn_cast<CXXForRangeStmt>(S)) {
        if (const Expr *R = RF->getRangeInit())
          RangeInits.insert(R->IgnoreParens());
        const VarDecl *Begin = RF->getBeginStmt()
                                   ? dyn_cast<VarDecl>(
                                         RF->getBeginStmt()->getSingleDecl())
                                   : nullptr;
        // The loop goes from begin() to end(), and the lifetime analysis
        // refuses a change to the container inside it, so every step is in
        // bounds. At -O2 the loop's own '!= end' also removes the iterator's
        // checks, except a std::vector's: its iterator checks against the
        // capacity, so a check that cannot fail stays (loop over std::span(v),
        // or index, to be rid of it). A container of the program's own is
        // still an obligation: its begin() and end() may not match.
        bool InBounds = RF->getRangeInit() &&
                        stdRecord(RF->getRangeInit()->getType());
        auto OnBegin = [&](const Expr *E) {
          const auto *DRE = dyn_cast<DeclRefExpr>(E->IgnoreParenImpCasts());
          return Begin && DRE && DRE->getDecl() == Begin;
        };
        std::function<void(const Stmt *)> Mark = [&](const Stmt *X) {
          if (!X)
            return;
          if (const auto *OCE = dyn_cast<CXXOperatorCallExpr>(X);
              OCE && OCE->getNumArgs() >= 1 && OnBegin(OCE->getArg(0)))
            RangeForOps[OCE] = {RF, InBounds};
          for (const Stmt *C : X->children())
            Mark(C);
        };
        Mark(RF->getInc());
        if (const VarDecl *LV = RF->getLoopVariable())
          Mark(LV->getInit());
      }
    // A default argument or default member initializer runs here, but is not a
    // child of the expression that uses it.
    if (CXX && !DefaultsDone) {
      if (const auto *DA = dyn_cast<CXXDefaultArgExpr>(S))
        return walkDefault(DA->getExpr());
      if (const auto *DI = dyn_cast<CXXDefaultInitExpr>(S))
        return walkDefault(DI->getExpr());
    }
    if (const auto *GSE = dyn_cast<GenericSelectionExpr>(S)) {
      if (!GSE->isResultDependent())
        walk(GSE->getResultExpr(), S);
      return;
    }
    if (const auto *CE = dyn_cast<ChooseExpr>(S)) {
      walk(CE->getChosenSubExpr(), S);
      return;
    }
    if (const auto *E = dyn_cast<Expr>(S))
      classify(E, Parent);
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(S))
      walk(OVE->getSourceExpr(), S);
    if (const auto *GA = dyn_cast<GCCAsmStmt>(S))
      for (const Expr *O : GA->outputs())
        markAddressTaken(O);
    // A parenthesized operand counts as the operand of what is outside.
    const Stmt *Self = isa<ParenExpr>(S) ? Parent : S;
    for (const Stmt *C : S->children())
      walk(C, Self);
  }

private:
  /// B, a subscript's base, reads a pointer variable (not an array that
  /// decays): what it points to is not the variable's storage.
  static bool pointerVarBase(const Expr *B) {
    while (true) {
      B = B->IgnoreParenImpCasts();
      if (const auto *OVE = dyn_cast<OpaqueValueExpr>(B);
          OVE && OVE->getSourceExpr())
        B = OVE->getSourceExpr();
      else if (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(B))
        B = MSE->getWrappedExpr();
      else
        break;
    }
    const auto *DRE = dyn_cast<DeclRefExpr>(B);
    return DRE && isa<VarDecl>(DRE->getDecl()) &&
           DRE->getType()->isPointerType();
  }
  void markAddressTaken(const Expr *E) {
    while (true) {
      E = E->IgnoreParenImpCasts();
      if (const auto *ME = dyn_cast<MemberExpr>(E); ME && !ME->isArrow())
        E = ME->getBase();
      // '&p[i]' for a pointer p is an address in what p points to, not in p.
      else if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(E);
               ASE && !pointerVarBase(ASE->getBase()))
        E = ASE->getBase();
      else
        break;
    }
    if (const auto *DRE = dyn_cast<DeclRefExpr>(E))
      if (const auto *VD = dyn_cast<VarDecl>(DRE->getDecl()))
        AddressTaken.insert(VD);
  }

  void paramWrite(const Expr *L, bool Address) {
    if (const auto *DRE = dyn_cast<DeclRefExpr>(L->IgnoreParens()))
      if (const auto *P = dyn_cast<ParmVarDecl>(DRE->getDecl()))
        ParamWrites.try_emplace(P, DRE->getExprLoc(), Address);
  }

  /// Safe C++: a use of a local or parameter through which nothing after it
  /// can write the variable other than what the analysis follows (an
  /// assignment, ++, a container's own member, a call it is passed to by
  /// reference). Anything else (a non-const reference or pointer bound to
  /// it, a non-const member of a class, a capture by reference) may change it
  /// at any later point, so the variable is not tracked at all.
  bool cxxUseSafe(const DeclRefExpr *DRE, const VarDecl *VD) const {
    bool Cont = cxxContKind(VD->getType()) != CxxCont::None;
    const Expr *Cur = DRE;
    while (true) {
      if (cxxConstObj(Cur->getType()))
        return true;
      const Stmt *P = PM->getParent(Cur);
      while (isa_and_nonnull<ParenExpr>(P)) {
        Cur = cast<Expr>(P);
        P = PM->getParent(Cur);
      }
      if (!P)
        return true;
      if (Cont && Cur == DRE && RangeInits.count(Cur))
        return true;
      if (const auto *ICE = dyn_cast<ImplicitCastExpr>(P)) {
        if (ICE->getCastKind() == CK_LValueToRValue)
          return true;
        if (ICE->getCastKind() == CK_NoOp ||
            ICE->getCastKind() == CK_DerivedToBase ||
            ICE->getCastKind() == CK_UncheckedDerivedToBase) {
          Cur = ICE;
          continue;
        }
        return false;
      }
      if (const auto *CE = dyn_cast<ExplicitCastExpr>(P))
        return CE->getCastKind() == CK_ToVoid;
      if (const auto *ME = dyn_cast<MemberExpr>(P)) {
        if (ME->isArrow())
          return false;
        if (isa<FieldDecl>(ME->getMemberDecl())) {
          Cur = ME;
          continue;
        }
        const auto *MD = dyn_cast<CXXMethodDecl>(ME->getMemberDecl());
        const auto *Call =
            dyn_cast_or_null<CXXMemberCallExpr>(PM->getParent(ME));
        if (!MD || !Call)
          return false;
        return cxxObjectUseSafe(Cur, DRE, MD, Call, Cont);
      }
      if (const auto *OCE = dyn_cast<CXXOperatorCallExpr>(P)) {
        const auto *MD = dyn_cast_or_null<CXXMethodDecl>(OCE->getDirectCallee());
        if (MD && !MD->isExplicitObjectMemberFunction() &&
            OCE->getNumArgs() >= 1 && OCE->getArg(0) == Cur)
          return cxxObjectUseSafe(Cur, DRE, MD, OCE, Cont);
      }
      if (isa<CallExpr, CXXConstructExpr>(P)) {
        ArrayRef<const Expr *> Args =
            isa<CallExpr>(P)
                ? ArrayRef(cast<CallExpr>(P)->getArgs(),
                           cast<CallExpr>(P)->getNumArgs())
                : ArrayRef(cast<CXXConstructExpr>(P)->getArgs(),
                           cast<CXXConstructExpr>(P)->getNumArgs());
        const auto *It = llvm::find(Args, Cur);
        if (It == Args.end())
          return false;
        if (!cxxWritableRef(cxxParamType(cast<Expr>(P), It - Args.begin())))
          return true;
        if (!Cont || Cur != DRE)
          return false;
        // A view built from a container reads it (std::span takes R&&).
        if (const auto *CE = dyn_cast<CXXConstructExpr>(P)) {
          CxxCont K = cxxContKind(CE->getType());
          return K == CxxCont::Span || K == CxxCont::StringView;
        }
        // Passed by non-const reference: its count dies at the call. The
        // result may hold the reference unless it is a plain value.
        QualType R = cast<CallExpr>(P)->getType();
        return R->isVoidType() || (R->isScalarType() && !R->isPointerType() &&
                                   !R->isMemberPointerType());
      }
      if (const auto *BO = dyn_cast<BinaryOperator>(P))
        return (BO->isAssignmentOp() && BO->getLHS() == Cur) ||
               (BO->getOpcode() == BO_Comma && BO->getLHS() == Cur);
      if (const auto *UO = dyn_cast<UnaryOperator>(P))
        return UO->isIncrementDecrementOp();
      // 'return v;' moves it: nothing in this function runs after.
      if (isa<ReturnStmt>(P))
        return true;
      return false;
    }
  }
  /// Cur, which names DRE's variable, is the object of a call to MD.
  bool cxxObjectUseSafe(const Expr *Cur, const DeclRefExpr *DRE,
                        const CXXMethodDecl *MD, const Expr *Call,
                        bool Cont) const {
    if (MD->isConst() || MD->isStatic())
      return !MD->getParent()->hasMutableFields();
    if (!Cont || Cur != DRE)
      return false;
    // A container's own member: the transfer follows its count. One that
    // returns the container itself ('operator=', '+=') may only be a
    // statement, so the reference is not kept.
    QualType R = MD->getReturnType();
    if ((R->isReferenceType() || R->isPointerType()) &&
        R->getPointeeType()->getAsCXXRecordDecl() == MD->getParent()) {
      const Stmt *P = PM->getParent(Call);
      while (isa_and_nonnull<ExprWithCleanups>(P))
        P = PM->getParent(P);
      return !P || isa<CompoundStmt>(P);
    }
    return true;
  }

  /// A subscript CodeGen checks under Safe C++: a static array named
  /// directly, or main's argv (CGExpr.cpp, EmitArraySubscriptExpr).
  bool cxxCheckedSubscript(const ArraySubscriptExpr *ASE) const {
    const Expr *B = ASE->getBase()->IgnoreParens();
    if (const auto *Decay = dyn_cast<ImplicitCastExpr>(B);
        Decay && Decay->getCastKind() == CK_ArrayToPointerDecay)
      if (const auto *DRE =
              dyn_cast<DeclRefExpr>(Decay->getSubExpr()->IgnoreParens()))
        if (const auto *VD = dyn_cast<VarDecl>(DRE->getDecl());
            VD && VD->getStorageDuration() == SD_Static)
          return true;
    const auto *FD = dyn_cast_or_null<FunctionDecl>(D);
    const auto *DRE = dyn_cast<DeclRefExpr>(B->IgnoreParenImpCasts());
    return FD && FD->isMain() && FD->getNumParams() >= 2 && DRE &&
           DRE->getDecl() == FD->getParamDecl(1);
  }

  void classifyCXX(const Expr *E) {
    if (const auto *DRE = dyn_cast<DeclRefExpr>(E)) {
      if (const auto *VD = dyn_cast<VarDecl>(DRE->getDecl());
          VD && VD->hasLocalStorage() && !cxxUseSafe(DRE, VD))
        AddressTaken.insert(VD);
      return;
    }
    if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(E)) {
      if (cxxCheckedSubscript(ASE))
        Obls.push_back({E, OblKind::CxxIndex});
      return;
    }
    if (const auto *OCE = dyn_cast<CXXOperatorCallExpr>(E)) {
      OverloadedOperatorKind Op = OCE->getOperator();
      if (OCE->getNumArgs() == 0)
        return;
      if (Op == OO_Subscript && OCE->getNumArgs() == 2 &&
          cxxContKind(OCE->getArg(0)->getType()) != CxxCont::None) {
        Obls.push_back({E, OblKind::CxxIndex});
        return;
      }
      if (Op == OO_Subscript &&
          cxxChecksUnknownSize(OCE->getArg(0)->getType())) {
        Obls.push_back({E, OblKind::CxxNoSize});
        return;
      }
      if (llvm::is_contained({OO_Star, OO_Arrow, OO_Subscript, OO_PlusPlus,
                              OO_MinusMinus, OO_Plus, OO_Minus, OO_PlusEqual,
                              OO_MinusEqual},
                             Op) &&
          llvm::any_of(OCE->arguments(),
                       [](const Expr *A) { return cxxIsIter(A->getType()); }) &&
          !RangeForOps.lookup(OCE).second)
        Obls.push_back({E, OblKind::CxxIter});
      return;
    }
    if (const auto *MCE = dyn_cast<CXXMemberCallExpr>(E)) {
      const CXXMethodDecl *MD = MCE->getMethodDecl();
      const Expr *Obj = MCE->getImplicitObjectArgument();
      if (OverloadedOperatorKind Op = cxxNamedOp(MCE); Op != OO_None && Obj) {
        QualType T = Obj->getType();
        if (T->isPointerType())
          T = T->getPointeeType();
        if (Op == OO_Subscript && cxxContKind(T) != CxxCont::None &&
            MCE->getNumArgs() == 1)
          Obls.push_back({E, OblKind::CxxIndex});
        else if (Op == OO_Subscript && cxxChecksUnknownSize(T))
          Obls.push_back({E, OblKind::CxxNoSize});
        else if (cxxIsIter(T) &&
                 llvm::is_contained({OO_Star, OO_Arrow, OO_Subscript,
                                     OO_PlusPlus, OO_MinusMinus, OO_Plus,
                                     OO_Minus, OO_PlusEqual, OO_MinusEqual},
                                    Op))
          Obls.push_back({E, OblKind::CxxIter});
        return;
      }
      if (!MD || !Obj || !MD->getIdentifier())
        return;
      // 'p->front()': the object is what p points to.
      QualType ObjT = Obj->getType();
      if (ObjT->isPointerType())
        ObjT = ObjT->getPointeeType();
      CxxCont K = cxxContKind(ObjT);
      StringRef N = MD->getName();
      if (K == CxxCont::None) {
        if (llvm::is_contained({"front", "back", "top", "pop", "pop_front",
                                "pop_back"},
                               N) &&
            cxxChecksUnknownSize(ObjT))
          Obls.push_back({E, OblKind::CxxNoSize});
        return;
      }
      if (N == "front" || N == "back" ||
          (N == "pop_back" && (K == CxxCont::Vector || K == CxxCont::String)))
        Obls.push_back({E, OblKind::CxxNonEmpty});
      else if ((K == CxxCont::Span &&
                (N == "first" || N == "last" || N == "subspan")) ||
               (K == CxxCont::StringView &&
                (N == "remove_prefix" || N == "remove_suffix")))
        Obls.push_back({E, OblKind::CxxSlice});
    }
  }

  void classify(const Expr *E, const Stmt *Parent) {
    if (CXX)
      return classifyCXX(E);
    if (const auto *UO = dyn_cast<UnaryOperator>(E)) {
      if (UO->getOpcode() == UO_AddrOf) {
        markAddressTaken(UO->getSubExpr());
        paramWrite(UO->getSubExpr(), /*Address=*/true);
      }
      if (UO->isIncrementDecrementOp()) {
        paramWrite(UO->getSubExpr(), /*Address=*/false);
      }
      if (UO->getOpcode() == UO_Deref && isWidePtr(UO->getSubExpr()->getType()))
        Obls.push_back({E, OblKind::Deref});
      if (UO->isIncrementDecrementOp()) {
        QualType T = UO->getSubExpr()->getType();
        if (T->isValueTerminatedType() && UO->isIncrementOp())
          Obls.push_back({E, OblKind::TermStep});
        else if (T->isIndexablePointerType())
          Obls.push_back({E, OblKind::IndexableArith});
      }
      return;
    }
    if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(E)) {
      if (!ASE->getBase()->getType()->isPointerTypeWithBounds())
        return;
      // '&a[i]' reads nothing and is not checked; a row of a 2-D array is.
      if (const auto *P = dyn_cast_or_null<UnaryOperator>(Parent);
          P && P->getOpcode() == UO_AddrOf && !E->getType()->isArrayType()) {
        // ... but an '__indexable' pointer moves only forward.
        if (ASE->getBase()->getType()->isIndexablePointerType())
          Obls.push_back({E, OblKind::IndexableArith});
        return;
      }
      Obls.push_back({E, OblKind::Subscript});
      return;
    }
    if (const auto *ME = dyn_cast<MemberExpr>(E)) {
      if (ME->isArrow() && isWidePtr(ME->getBase()->getType()))
        Obls.push_back({E, OblKind::Member});
      return;
    }
    if (const auto *CE = dyn_cast<CastExpr>(E)) {
      if (CE->getCastKind() != CK_BoundsSafetyPointerCast)
        return;
      QualType Src = CE->getSubExpr()->getType(), Dst = CE->getType();
      if (!Src->isPointerTypeWithBounds())
        return;
      if (Dst->isSinglePointerType() && !Dst->isBoundsAttributedType())
        Obls.push_back({E, OblKind::ToSingle});
      else if (Dst->isIndexablePointerType() &&
               Src->isBidiIndexablePointerType())
        Obls.push_back({E, OblKind::ToIndexable});
      return;
    }
    if (isa<BoundsCheckExpr>(E)) {
      Obls.push_back({E, OblKind::BoundsCheck});
      return;
    }
    if (isa<PredefinedBoundsCheckExpr>(E)) {
      Obls.push_back({E, OblKind::FlexCount});
      return;
    }
    if (isa<TerminatedByFromIndexableExpr>(E)) {
      Obls.push_back({E, OblKind::TermFromIndexable});
      return;
    }
    if (const auto *CE = dyn_cast<CallExpr>(E)) {
      if (isCtypeCall(CE))
        Obls.push_back({E, OblKind::Ctype});
      return;
    }
    if (const auto *BO = dyn_cast<BinaryOperator>(E)) {
      if (BO->isAssignmentOp()) {
        paramWrite(BO->getLHS(), /*Address=*/false);
        const Expr *L = BO->getLHS()->IgnoreParenCasts();
        const Expr *PtrE = nullptr;
        if (const auto *U = dyn_cast<UnaryOperator>(L);
            U && U->getOpcode() == UO_Deref)
          PtrE = U->getSubExpr();
        else if (const auto *A = dyn_cast<ArraySubscriptExpr>(L))
          PtrE = A->getBase();
        if (PtrE && PtrE->getType()->getAs<ValueTerminatedType>() &&
            (BO->getOpcode() == BO_Assign || isa<CompoundAssignOperator>(BO)))
          Obls.push_back({E, OblKind::TermAssign});
      }
      if (BO->getOpcode() == BO_Add || BO->getOpcode() == BO_Sub ||
          BO->getOpcode() == BO_AddAssign || BO->getOpcode() == BO_SubAssign) {
        const Expr *P = BO->getLHS()->getType()->isPointerType() ? BO->getLHS()
                        : BO->getRHS()->getType()->isPointerType()
                            ? BO->getRHS()
                            : nullptr;
        if (P && !BO->getType()->isIntegerType()) {
          if (P->getType()->isValueTerminatedType())
            Obls.push_back({E, OblKind::TermStep});
          else if (P->getType()->isIndexablePointerType())
            Obls.push_back({E, OblKind::IndexableArith});
        }
      }
    }
  }
};

/// Why an obligation was not proven, for the error.
struct Failure {
  bool BoundsKnown = false;
  bool LowerFails = false, UpperFails = false;
  PtrVal P;
  const Expr *Index = nullptr;
  /// The comparison of a _Pre that failed, and its atom.
  unsigned Cmp = 0, Atom = 0;
};

static bool isLibcDecl(const SourceManager &SM, const FunctionDecl *FD);

class Analyzer {
  Sema &S;
  ASTContext &Ctx;
  const Decl *D;
  CFG *G;
  Collector Col;

  struct VarInfo {
    QualType Ty;
    const VarDecl *Root = nullptr;
    bool Path = false;
    /// '*p': an integer read through a local pointer, not a field.
    bool Deref = false;
    /// The field a path ends in.
    const FieldDecl *Field = nullptr;
  };
  std::vector<VarInfo> Vars{VarInfo()};
  llvm::DenseMap<const VarDecl *, VarId> IntVars, GhostOff, GhostCnt;
  llvm::StringMap<VarId> Paths;
  llvm::DenseMap<const Expr *, VarId> Temps;
  llvm::SmallVector<VarId, 8> UsedTemps;
  llvm::DenseMap<const Stmt *, llvm::SmallVector<unsigned, 1>> Triggers;
  llvm::DenseSet<const Expr *> ExactIncs;
  bool Strict = false;
  bool InUnsafeCode = false;
  State *St = nullptr;

  //===--- Safe C++ containers
  //---------------------------------------------===//
  //
  // A container a local or parameter names has a ghost count, its size(). A
  // parameter may be a reference: Safe C++'s exclusivity rules (no mutable
  // globals, no two writable borrows of one object handed to a call) leave
  // only this function able to change it while it runs. The count dies at
  // anything that may change it: a member that is not const and that the
  // API notes do not call 'reads', or the container passed by non-const
  // reference. A container a reference, pointer or lambda can reach is not
  // tracked (Collector::cxxUseSafe).
  //
  // A proof here is only worth what the optimizer makes of it: libc++ keeps
  // its check, and a fact the optimizer cannot see leaves it in. So the
  // model is no stronger than what -O2 was measured to fold
  // (clang/utils/safe-cxx/bounds-proven/measure.sh). A vector's size() is
  // (end - begin) / sizeof(T) and empty() is begin == end, which the
  // optimizer does not relate: a vector gets a second count for what
  // empty() said, which front(), back() and pop_back() need. After
  // push_back, resize or pop_back the optimizer reloads the vector's ends
  // and knows nothing, so the counts die there; only a view's own update
  // (remove_prefix, assigning a span) is followed.
  bool CXX = false;
  llvm::DenseMap<const VarDecl *, VarId> CxxCnt, CxxEmpty;
  /// Element counts are bounded by the address space (at most 2^57 bytes on
  /// any 64-bit target), well inside what facts hold. It lets 'i + 1' be
  /// exact for any i below a size.
  static constexpr int64_t MaxCount = int64_t(1) << 60;

  static bool cxxMember(const CXXMemberCallExpr *MCE, StringRef Name) {
    const CXXMethodDecl *MD = MCE->getMethodDecl();
    const Expr *Obj = MCE->getImplicitObjectArgument();
    return MD && Obj && MD->getIdentifier() && MD->getName() == Name &&
           cxxContKind(Obj->getType()) != CxxCont::None;
  }
  /// The variable whose count E reads, if it is tracked.
  const VarDecl *cxxTracked(const Expr *E) const {
    E = E->IgnoreParens();
    while (const auto *ICE = dyn_cast<ImplicitCastExpr>(E)) {
      if (ICE->getCastKind() != CK_NoOp)
        break;
      E = ICE->getSubExpr()->IgnoreParens();
    }
    const auto *DRE = dyn_cast<DeclRefExpr>(E);
    return cxxTracked(DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr);
  }
  const VarDecl *cxxTracked(const VarDecl *VD) const {
    if (!VD || !VD->hasLocalStorage() || Col.AddressTaken.count(VD) ||
        VD->getType().isVolatileQualified() ||
        VD->getDeclContext() != dyn_cast<DeclContext>(D))
      return nullptr;
    // A local reference names some other object, which may change through
    // its own name.
    if (VD->getType()->isReferenceType() && !isa<ParmVarDecl>(VD))
      return nullptr;
    std::optional<int64_t> Fixed;
    if (cxxContKind(VD->getType(), &Fixed) == CxxCont::None || Fixed)
      return nullptr;
    return VD;
  }
  VarId cxxCntVar(const VarDecl *VD) {
    auto [It, New] = CxxCnt.try_emplace(VD, 0);
    if (New)
      It->second = newVar(Ctx.getSizeType());
    return It->second;
  }
  void cxxCountRange(VarId C) {
    St->addLE(Zero, C, 0);
    St->addLE(C, Zero, MaxCount);
  }
  /// A vector's count as empty() sees it.
  VarId cxxEmptyVar(const VarDecl *VD) {
    auto [It, New] = CxxEmpty.try_emplace(VD, 0);
    if (New)
      It->second = newVar(Ctx.getSizeType());
    return It->second;
  }
  void cxxSetCount(const VarDecl *VD, Term T) {
    VarId C = cxxCntVar(VD);
    assignInt(C, Ctx.getSizeType(), T);
    cxxCountRange(C);
    if (cxxContKind(VD->getType()) == CxxCont::Vector) {
      VarId E = cxxEmptyVar(VD);
      assignInt(E, Ctx.getSizeType(), T.isConst() ? T : Term());
      cxxCountRange(E);
    }
  }
  void cxxEntryRange(const VarDecl *VD) {
    cxxCountRange(cxxCntVar(VD));
    if (cxxContKind(VD->getType()) == CxxCont::Vector)
      cxxCountRange(cxxEmptyVar(VD));
  }
  /// The count of the container Obj as its empty() reads it.
  Term emptyCountOf(const Expr *Obj) {
    if (cxxContKind(Obj->getType()) != CxxCont::Vector)
      return countOf(Obj);
    if (const VarDecl *VD = cxxTracked(Obj))
      return Term::var(cxxEmptyVar(VD));
    return {};
  }

  /// The size of the container E evaluates to, as a term.
  Term countOf(const Expr *E) {
    while (true) {
      E = E->IgnoreParens();
      if (const auto *ICE = dyn_cast<ImplicitCastExpr>(E);
          ICE && (ICE->getCastKind() == CK_NoOp ||
                  ICE->getCastKind() == CK_ConstructorConversion ||
                  ICE->getCastKind() == CK_UserDefinedConversion ||
                  ICE->getCastKind() == CK_LValueToRValue))
        E = ICE->getSubExpr();
      else if (const auto *FCE = dyn_cast<CXXFunctionalCastExpr>(E);
               FCE && (FCE->getCastKind() == CK_NoOp ||
                       FCE->getCastKind() == CK_ConstructorConversion))
        E = FCE->getSubExpr();
      else if (const auto *MTE = dyn_cast<MaterializeTemporaryExpr>(E))
        E = MTE->getSubExpr();
      else if (const auto *BTE = dyn_cast<CXXBindTemporaryExpr>(E))
        E = BTE->getSubExpr();
      else if (const auto *FE = dyn_cast<FullExpr>(E))
        E = FE->getSubExpr();
      else
        break;
    }
    std::optional<int64_t> Fixed;
    CxxCont K = cxxContKind(E->getType(), &Fixed);
    if (K == CxxCont::None)
      return {};
    if (Fixed)
      return Term::cst(*Fixed);
    if (const VarDecl *VD = cxxTracked(E))
      return Term::var(cxxCntVar(VD));
    if (const auto *CE = dyn_cast<CXXConstructExpr>(E)) {
      const CXXConstructorDecl *Ctor = CE->getConstructor();
      unsigned N = 0;
      for (const Expr *A : CE->arguments())
        if (!isa<CXXDefaultArgExpr>(A))
          ++N;
      bool View = K == CxxCont::Span || K == CxxCont::StringView;
      // A copied view is two words; a copied container is a new buffer whose
      // size the optimizer does not carry over.
      if (Ctor->isCopyOrMoveConstructor() && N == 1)
        return View ? countOf(CE->getArg(0)) : Term();
      if (N == 0)
        return Term::cst(0);
      auto Param = [&](unsigned I) {
        return Ctor->getParamDecl(I)->getType().getNonReferenceType();
      };
      if (const auto *IL = dyn_cast<CXXStdInitializerListExpr>(
              CE->getArg(0)->IgnoreImplicit()))
        if (const auto *AT = Ctx.getAsConstantArrayType(
                IL->getSubExpr()->IgnoreImplicit()->getType()))
          return N == 1 && (K == CxxCont::Vector || K == CxxCont::String)
                     ? Term::cst(int64_t(AT->getZExtSize()))
                     : Term();
      // span(ptr, n), string_view(ptr, n). (vector(n) is not followed: the
      // optimizer does not see through the allocation.)
      if (N == 2 && View && Param(0)->isPointerType() &&
          Param(1)->isIntegerType())
        return evalInt(CE->getArg(1));
      // A view of a whole container or array.
      if (N == 1 && View) {
        const Expr *A = CE->getArg(0);
        if (cxxContKind(A->getType()) != CxxCont::None)
          return countOf(A);
        if (K == CxxCont::Span)
          if (const auto *AT = Ctx.getAsConstantArrayType(
                  A->IgnoreParenImpCasts()->getType()))
            return Term::cst(int64_t(AT->getZExtSize()));
      }
      return {};
    }
    if (const auto *MCE = dyn_cast<CXXMemberCallExpr>(E)) {
      const CXXMethodDecl *MD = MCE->getMethodDecl();
      const Expr *Obj = MCE->getImplicitObjectArgument();
      if (!MD || !Obj)
        return {};
      CxxCont OK = cxxContKind(Obj->getType());
      // A string as a string_view.
      if (isa<CXXConversionDecl>(MD) && OK == CxxCont::String)
        return countOf(Obj);
      if (OK != CxxCont::Span || !MD->getIdentifier())
        return {};
      StringRef Name = MD->getName();
      llvm::SmallVector<const Expr *, 2> Args;
      for (const Expr *A : MCE->arguments())
        if (!isa<CXXDefaultArgExpr>(A))
          Args.push_back(A);
      if (Name == "first" || Name == "last")
        return Args.size() == 1 ? evalInt(Args[0]) : Term();
      if (Name == "subspan") {
        if (Args.size() == 2)
          return evalInt(Args[1]);
        if (Args.size() == 1)
          return binop(BO_Sub, countOf(Obj), evalInt(Args[0]),
                       Ctx.getSizeType(), MCE);
      }
    }
    return {};
  }

  /// A call or construction: what it does to the counts.
  void cxxTransfer(const Expr *E) {
    const Expr *Obj = nullptr;
    const CXXMethodDecl *MD = nullptr;
    llvm::SmallVector<const Expr *, 4> Args;
    if (const auto *MCE = dyn_cast<CXXMemberCallExpr>(E)) {
      Obj = MCE->getImplicitObjectArgument();
      MD = MCE->getMethodDecl();
      Args.append(MCE->arg_begin(), MCE->arg_end());
    } else if (const auto *OCE = dyn_cast<CXXOperatorCallExpr>(E);
               OCE && OCE->getNumArgs() >= 1 &&
               isa_and_nonnull<CXXMethodDecl>(OCE->getDirectCallee()) &&
               !cast<CXXMethodDecl>(OCE->getDirectCallee())
                    ->isExplicitObjectMemberFunction()) {
      Obj = OCE->getArg(0);
      MD = cast<CXXMethodDecl>(OCE->getDirectCallee());
      Args.append(OCE->arg_begin() + 1, OCE->arg_end());
    }
    const VarDecl *Self = Obj && MD ? cxxTracked(Obj) : nullptr;
    // What the call sets the count to, computed before anything dies.
    std::optional<Term> New;
    if (Self) {
      VarId C = cxxCntVar(Self);
      StringRef N = MD->getIdentifier() ? MD->getName() : StringRef();
      CxxCont K = cxxContKind(Self->getType());
      bool View = K == CxxCont::Span || K == CxxCont::StringView;
      if (cxxReads(MD))
        Self = nullptr; // the size stays
      else if (K == CxxCont::StringView &&
               (N == "remove_prefix" || N == "remove_suffix") &&
               Args.size() == 1)
        New = binop(BO_Sub, Term::var(C), evalInt(Args[0]),
                    Ctx.getSizeType(), E);
      else if (View && MD->getOverloadedOperator() == OO_Equal &&
               Args.size() == 1)
        New = countOf(Args[0]);
      else
        New = Term();
    }
    // A tracked container bound to a non-const reference parameter may come
    // back any size (a view built from it only reads it).
    llvm::SmallVector<const VarDecl *, 2> Dead;
    CxxCont Built = isa<CXXConstructExpr>(E) ? cxxContKind(E->getType())
                                              : CxxCont::None;
    if (Built != CxxCont::Span && Built != CxxCont::StringView) {
      ArrayRef<const Expr *> All =
          isa<CallExpr>(E) ? ArrayRef(cast<CallExpr>(E)->getArgs(),
                                      cast<CallExpr>(E)->getNumArgs())
          : isa<CXXConstructExpr>(E)
              ? ArrayRef(cast<CXXConstructExpr>(E)->getArgs(),
                         cast<CXXConstructExpr>(E)->getNumArgs())
              : ArrayRef<const Expr *>();
      for (unsigned I = 0; I < All.size(); ++I) {
        if (All[I] == Obj)
          continue;
        if (const VarDecl *VD = cxxTracked(All[I]);
            VD && cxxWritableRef(cxxParamType(E, I)))
          Dead.push_back(VD);
      }
    }
    for (const VarDecl *VD : Dead)
      cxxSetCount(VD, Term());
    if (Self)
      cxxSetCount(Self, New ? *New : Term());
  }

  /// Per obligation: visited in the final pass, and proven at every visit.
  llvm::DenseMap<const Expr *, bool> Verdict;
  llvm::DenseMap<const Expr *, Failure> Failures;
  llvm::DenseMap<const FunctionDecl *, CCond> FnCache;
  /// A call's result and its arguments' values, for its library facts.
  llvm::DenseMap<const CallExpr *, VarId> CallResults;
  llvm::DenseMap<std::pair<const CallExpr *, unsigned>, VarId> CallArgs;

  /// Only the calls that must prove a _Pre: the function's own bounds are
  /// checked at run time.
  bool PreOnly = false;

public:
  Analyzer(Sema &S, const Decl *D, CFG *G)
      : S(S), Ctx(S.getASTContext()), D(D), G(G) {}

  void run(bool OnlyPre);
  void runDefault(const Expr *E) {
    CXX = Col.CXX = true;
    ParentMap PM(const_cast<Expr *>(E));
    Col.D = D;
    Col.PM = &PM;
    Col.walkDefault(E);
    record();
  }

private:
  //===--- Variables
  //-------------------------------------------------------===//

  VarId newVar(QualType Ty, const VarDecl *Root = nullptr, bool Path = false) {
    Vars.push_back({Ty, Root, Path});
    return Vars.size() - 1;
  }

  bool isLocal(const VarDecl *VD) const {
    return VD && VD->hasLocalStorage() &&
           !VD->getType().isVolatileQualified() && !VD->hasAttr<BlocksAttr>() &&
           !Col.AddressTaken.count(VD) &&
           VD->getDeclContext() == dyn_cast<DeclContext>(D);
  }
  std::optional<VarId> intVar(const VarDecl *VD) {
    if (!isLocal(VD) || !VD->getType()->isIntegralOrEnumerationType() ||
        VD->getType()->isAtomicType())
      return std::nullopt;
    auto [It, New] = IntVars.try_emplace(VD, 0);
    if (New)
      It->second = newVar(VD->getType(), VD);
    return It->second;
  }
  bool isPtrVar(const VarDecl *VD) const {
    // An __indexable pointer is a bidi one whose lower bound is itself: the
    // same ghosts describe it.
    return isLocal(VD) && (VD->getType()->isBidiIndexablePointerType() ||
                           VD->getType()->isIndexablePointerType());
  }
  VarId ghost(llvm::DenseMap<const VarDecl *, VarId> &M, const VarDecl *VD) {
    auto [It, New] = M.try_emplace(VD, 0);
    if (New)
      It->second = newVar(Ctx.getPointerDiffType(), VD);
    return It->second;
  }
  VarId tempFor(const Expr *E, QualType Ty) {
    auto [It, New] = Temps.try_emplace(E, 0);
    if (New)
      It->second = newVar(Ty);
    St->kill(It->second);
    UsedTemps.push_back(It->second);
    return It->second;
  }
  void dropTemps() {
    for (VarId T : UsedTemps)
      St->kill(T);
    UsedTemps.clear();
  }

  //===--- Derived variables
  //-----------------------------------------------===//
  //
  // A derived variable stands for X + CY * Y (CY is 1 or -1) of the current
  // values of two others, as mathematical integers. It lets the difference
  // constraints hold a relation among three values: 'n <= cap - len' is
  // 'n - D <= 0' with D = cap - len, and 'len + n <= cap' is found again by
  // putting D back. State::kill and State::shift carry every change of X or
  // Y to D, so its facts stay true.

  struct DerivedInfo {
    VarId X, Y;
    int64_t CY;
  };
  llvm::DenseMap<VarId, DerivedInfo> DerivedOf;
  std::map<std::tuple<VarId, VarId, int64_t>, VarId> DerivedVars;
  State::DepMap Deps;
  /// Variables assignments use to hold the value stored while the target
  /// (and so whatever reads it) is killed.
  VarId Scratch[2] = {Zero, Zero};

  VarId derived(VarId X, VarId Y, int64_t CY) {
    if (CY > 0 && Y < X)
      std::swap(X, Y);
    auto [It, New] = DerivedVars.try_emplace({X, Y, CY}, Zero);
    if (New) {
      It->second = newVar(QualType());
      DerivedOf[It->second] = {X, Y, CY};
      Deps[X].push_back({It->second, 1});
      Deps[Y].push_back({It->second, CY});
    }
    return It->second;
  }
  bool dependsOn(VarId V, VarId X) const {
    if (V == X)
      return true;
    auto It = DerivedOf.find(V);
    return It != DerivedOf.end() &&
           (dependsOn(It->second.X, X) || dependsOn(It->second.Y, X));
  }
  /// A + B, through a derived variable when both are variables of one scale.
  Term add(Term A, Term B) {
    Term T = addTerms(A, B);
    if (T.Known || !A.Known || !B.Known || A.V == Zero || B.V == Zero ||
        A.S != B.S || A.V == B.V)
      return T;
    int64_t C;
    if (addOv(A.C, B.C, C))
      return {};
    return {true, derived(A.V, B.V, 1), A.S, C};
  }
  /// A - B, likewise.
  Term sub(Term A, Term B) {
    if (!A.Known || !B.Known)
      return {};
    if (B.isConst())
      return addTerms(A, Term::cst(-B.C));
    int64_t C;
    if (addOv(A.C, -B.C, C))
      return {};
    if (A.V == B.V && A.S == B.S)
      return Term::cst(C);
    if (A.V == Zero || A.S != B.S)
      return {};
    return {true, derived(A.V, B.V, -1), A.S, C};
  }

  /// A linear form sum(c * v) + C over variables.
  struct Lin {
    llvm::SmallVector<std::pair<VarId, int64_t>, 4> T;
    int64_t C = 0;
    int64_t coef(VarId V) const {
      for (auto [X, K] : T)
        if (X == V)
          return K;
      return 0;
    }
  };
  bool linVar(Lin &L, VarId V, int64_t K, bool Expand, unsigned Depth = 0) {
    if (Expand && Depth < 4)
      if (auto It = DerivedOf.find(V); It != DerivedOf.end()) {
        int64_t KY;
        return linVar(L, It->second.X, K, Expand, Depth + 1) &&
               !mulOv(K, It->second.CY, KY) &&
               linVar(L, It->second.Y, KY, Expand, Depth + 1);
      }
    for (unsigned I = 0; I < L.T.size(); ++I)
      if (L.T[I].first == V) {
        if (addOv(L.T[I].second, K, L.T[I].second))
          return false;
        if (L.T[I].second == 0)
          L.T.erase(L.T.begin() + I);
        return true;
      }
    L.T.push_back({V, K});
    return true;
  }
  /// L += K * T.
  bool linAdd(Lin &L, Term T, int64_t K, bool Expand) {
    int64_t C, S;
    if (!T.Known || mulOv(T.C, K, C) || addOv(L.C, C, L.C))
      return false;
    if (T.V == Zero)
      return true;
    return !mulOv(T.S, K, S) && linVar(L, T.V, S, Expand);
  }
  /// The largest value of K * V, from its constant bounds.
  std::optional<int64_t> maxOf(VarId V, int64_t K) {
    auto B = K > 0 ? St->ub(V) : St->lb(V);
    int64_t R;
    if (!B || mulOv(*B, K, R))
      return std::nullopt;
    return R;
  }
  /// L <= 0 from facts on single variables and pairs: each term is bounded
  /// by a constant bound of its variable, or paired with a term of opposite
  /// sign through a difference fact 'x - y <= d'.
  bool provePairs(const Lin &L, unsigned Subst = 0) {
    if (L.T.empty())
      return L.C <= 0;
    if (L.T.size() > 5)
      return false;
    // A term bounded by a derived variable not in L ('w <= len - at'): the
    // bound, expanded, in its place. Bounding a positive term from above (a
    // negative one from below) keeps L an upper bound.
    if (Subst < 2)
      for (auto [Var, Coef] : L.T) {
        VarId V = Var;
        int64_t KV = Coef;
        auto Try = [&](VarId W, int64_t C) {
          if (W == Zero || !DerivedOf.count(W) || L.coef(W) || dependsOn(W, V))
            return false;
          Lin R = L;
          int64_t KC;
          if (mulOv(C, KV > 0 ? KV : -KV, KC) || addOv(R.C, KC, R.C) ||
              !linVar(R, V, -KV, false) || !linVar(R, W, KV, true))
            return false;
          return provePairs(R, Subst + 1);
        };
        if (KV > 0 ? St->D.anyFrom(V, Try) : St->D.anyTo(V, Try))
          return true;
      }
    auto [X, A] = L.T[0];
    Lin R = L;
    R.T.erase(R.T.begin());
    if (auto M = maxOf(X, A); M && !addOv(R.C, *M, R.C) && provePairs(R, Subst))
      return true;
    for (unsigned J = 1; J < L.T.size(); ++J) {
      auto [Y, B] = L.T[J];
      if ((A > 0) == (B > 0))
        continue;
      int64_t K = std::min(A > 0 ? A : -A, B > 0 ? B : -B), KD;
      auto D = A > 0 ? St->get(X, Y) : St->get(Y, X);
      if (!D || mulOv(*D, K, KD))
        continue;
      Lin P = L;
      if (addOv(P.C, KD, P.C) || !linVar(P, X, A > 0 ? -K : K, false) ||
          !linVar(P, Y, B > 0 ? -K : K, false))
        continue;
      if (provePairs(P, Subst))
        return true;
    }
    return false;
  }
  /// L <= 0 follows from the facts.
  bool proveLin(const Lin &L, unsigned Depth = 0) {
    if (L.T.empty())
      return L.C <= 0;
    if (L.T.size() == 2) {
      auto [X, A] = L.T[0];
      auto [Y, B] = L.T[1];
      // k * (x - y) + C <= 0.
      if (A == -B) {
        if (A < 0)
          std::swap(X, Y);
        int64_t K = A < 0 ? -A : A, R;
        if (auto D = St->get(X, Y);
            D && !mulOv(*D, K, R) && !addOv(R, L.C, R) && R <= 0)
          return true;
      }
      // k * D + C <= 0, D a derived variable for these two.
      for (auto [Dv, KX] : Deps.lookup(L.T[0].first)) {
        const DerivedInfo &I = DerivedOf.find(Dv)->second;
        VarId Other = I.X == L.T[0].first ? I.Y : I.X;
        if (Other != L.T[1].first || I.X == I.Y)
          continue;
        int64_t KD = L.coef(I.X), KY;
        if (mulOv(KD, I.CY, KY) || KY != L.coef(I.Y))
          continue;
        if (auto M = maxOf(Dv, KD); M && !addOv(*M, L.C, KY) && KY <= 0)
          return true;
      }
    }
    if (provePairs(L))
      return true;
    if (Depth > 1)
      return false;
    // A variable equal to a derived one ('w == len - old'): its sum instead.
    // Only at the top: each step looks at every fact on the variable.
    for (auto [Var, Coef] : Depth == 0 ? L.T : decltype(L.T)()) {
      VarId V = Var;
      int64_t KV = Coef;
      if (St->D.anyFrom(V, [&](VarId W, int64_t C) {
            if (C != 0 || !DerivedOf.count(W) || St->get(W, V) != 0 ||
                dependsOn(W, V))
              return false;
            Lin R = L;
            return linVar(R, V, -KV, false) && linVar(R, W, KV, true) &&
                   proveLin(R, Depth + 1);
          }))
        return true;
    }
    // Put a derived variable back for two of the terms.
    if (L.T.size() < 3)
      return false;
    for (auto [V, KV] : L.T)
      for (auto [Dv, KDv] : Deps.lookup(V)) {
        const DerivedInfo &I = DerivedOf.find(Dv)->second;
        int64_t KX = L.coef(I.X), KY;
        if (!KX || I.X == I.Y || mulOv(KX, I.CY, KY) || KY != L.coef(I.Y))
          continue;
        Lin R = L;
        if (linVar(R, I.X, -KX, false) && linVar(R, I.Y, -KY, false) &&
            linVar(R, Dv, KX, false) && proveLin(R, Depth + 1))
          return true;
      }
    return false;
  }
  /// Records L <= 0, when it holds at most two variables.
  void assertLin(const Lin &L) {
    if (L.T.empty()) {
      if (L.C > 0)
        St->Live = false;
      return;
    }
    if (L.T.size() == 1) {
      auto [V, K] = L.T[0];
      if (K > 0)
        St->addLE(V, Zero, floorDiv(-L.C, K));
      else
        St->addLE(Zero, V, floorDiv(-L.C, -K));
      return;
    }
    if (L.T.size() != 2)
      return;
    auto [X, A] = L.T[0];
    auto [Y, B] = L.T[1];
    if (A == -B) {
      if (A < 0)
        std::swap(X, Y), A = -A;
      St->addLE(X, Y, floorDiv(-L.C, A));
      return;
    }
    if (A == B) {
      // k * (x + y) + C <= 0.
      Lin R;
      R.C = L.C;
      R.T.push_back({derived(X, Y, 1), A});
      return assertLin(R);
    }
    // Two scales, a * x + b * y + C <= 0: each variable's bound from the
    // other's, and, with opposite signs, x - y bounded through one of them
    // (a * x - m * y <= -C with a < m gives a * (x - y) <= (m - a) * y - C).
    for (int Side = 0; Side < 2; ++Side) {
      auto [V, K] = L.T[Side];
      auto [W, KW] = L.T[1 - Side];
      auto M = maxOf(W, -KW);
      // K * V <= -C - KW * W <= -C + max(-KW * W).
      int64_t R;
      if (M && !addOv(-L.C, *M, R)) {
        if (K > 0)
          St->addLE(V, Zero, floorDiv(R, K));
        else
          St->addLE(Zero, V, floorDiv(R, -K));
      }
    }
    if ((A > 0) == (B > 0))
      return;
    if (A < 0)
      std::swap(X, Y), std::swap(A, B);
    int64_t Mg = -B, Lo = std::min(A, Mg), R;
    // Lo * (x - y) <= -C - (A - Lo) * x + (Mg - Lo) * y.
    std::optional<int64_t> Rest =
        A > Mg ? maxOf(X, -(A - Lo)) : maxOf(Y, Mg - Lo);
    if (Rest && !addOv(-L.C, *Rest, R))
      St->addLE(X, Y, floorDiv(R, Lo));
  }
  /// The value T, held in Scratch: what an assignment stores, kept while its
  /// target (and every derived variable that reads it) is killed.
  Term snapshot(Term T, unsigned I) {
    if (!T.Known || T.V == Zero)
      return T;
    if (Scratch[I] == Zero)
      Scratch[I] = newVar(QualType());
    St->kill(Scratch[I]);
    assertLE(Term::var(Scratch[I]), T, 0);
    assertLE(T, Term::var(Scratch[I]), 0);
    return Term::var(Scratch[I]);
  }
  void dropSnapshots() {
    for (VarId V : Scratch)
      if (V != Zero)
        St->kill(V);
  }

  //===--- Library facts
  //----------------------------------------------------===//

  /// What Safe C knows of a C library function's result (libraryPost),
  /// believed only from the library's own headers.
  const CCond &libPost(const FunctionDecl *FD) {
    FD = FD->getCanonicalDecl();
    auto It = FnCache.find(FD);
    if (It != FnCache.end())
      return It->second;
    CCond C;
    if (isLibcDecl(Ctx.getSourceManager(), FD->getFirstDecl()))
      libraryPost(Ctx, FD, C);
    return FnCache[FD] = std::move(C);
  }

  using LeafFn = llvm::function_ref<Term(const CLeaf &)>;
  /// Records what an atom says, given its leaves' values.
  void assumeAtom(const CAtom &A, LeafFn F) {
    Term X = A.X.K == CLeaf::None ? Term::cst(0) : F(A.X);
    Term Y = A.Y.K == CLeaf::None ? Term::cst(0) : F(A.Y);
    if (!X.Known || !Y.Known)
      return;
    if (!A.NE)
      return assertLE(X, Y, A.C);
    // X - Y != C, recorded only against a constant.
    if (Y.isConst())
      assumeNE(X, addTerms(Y, Term::cst(A.C)));
    else if (X.isConst())
      assumeNE(Y, addTerms(X, Term::cst(-A.C)));
  }
  void assumeCond(const CCond &C, LeafFn F) {
    for (const CCmp &Cmp : C)
      for (const CAtom &A : Cmp.Atoms)
        assumeAtom(A, F);
  }

  /// An argument's value when the callee starts. The facts here are those
  /// after every argument was evaluated, and C does not say in which order,
  /// so an argument that another could have changed has no known value.
  Term argTerm(const CallExpr *CE, unsigned I) {
    if (I >= CE->getNumArgs())
      return {};
    const Expr *Arg = CE->getArg(I);
    Expr::EvalResult R;
    if (Arg->EvaluateAsInt(R, Ctx))
      return evalInt(Arg);
    const Expr *Bare = peel(Arg);
    const auto *UO = dyn_cast<UnaryOperator>(Bare);
    bool Inc = UO && UO->isIncrementDecrementOp();
    if (Inc)
      Bare = peel(UO->getSubExpr());
    const auto *DRE = dyn_cast<DeclRefExpr>(Bare);
    const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
    // A call cannot change a local whose address was never taken.
    bool Local =
        VD && VD->hasLocalStorage() && !Col.AddressTaken.count(VD);
    if (Inc ? !Local : writes(Arg, /*Calls=*/true))
      return {};
    for (const Expr *Other : CE->arguments())
      if (Other != Arg && writes(Other, /*Calls=*/!Local))
        return {};
    return evalInt(Arg);
  }
  /// E without the nodes bounds safety wraps an argument in.
  static const Expr *peel(const Expr *E) {
    while (true) {
      E = E->IgnoreParenImpCasts();
      if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E);
          OVE && OVE->getSourceExpr())
        E = OVE->getSourceExpr();
      else if (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(E))
        E = MSE->getWrappedExpr();
      else if (const auto *BCE = dyn_cast<BoundsCheckExpr>(E))
        E = BCE->getGuardedExpr();
      else
        return E;
    }
  }
  /// The local variable that L, a field or element of it, is part of.
  static const VarDecl *partOf(const Expr *L) {
    while (true) {
      L = L->IgnoreParens();
      if (const auto *ME = dyn_cast<MemberExpr>(L); ME && !ME->isArrow())
        L = ME->getBase();
      else if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(L)) {
        const auto *CE = dyn_cast<ImplicitCastExpr>(ASE->getBase()->IgnoreParens());
        if (!CE || CE->getCastKind() != CK_ArrayToPointerDecay)
          return nullptr;
        L = CE->getSubExpr();
      } else {
        const auto *DRE = dyn_cast<DeclRefExpr>(L);
        const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
        return VD && VD->hasLocalStorage() ? VD : nullptr;
      }
    }
  }

  /// What evaluating an expression reads and writes, by variable and field.
  struct Effects {
    llvm::SmallPtrSet<const Decl *, 8> Reads, Writes; // variables and fields
    bool ReadsMemory = false;  // through a pointer, or a global
    bool WritesMemory = false; // through a pointer, or by a call
    bool writes() const { return WritesMemory || !Writes.empty(); }
  };
  void effectsOfWrite(const Expr *L, Effects &Out) {
    L = L->IgnoreParens();
    if (const VarDecl *VD = partOf(L); VD && isLocal(VD))
      Out.Writes.insert(VD);
    else if (const auto *ME = dyn_cast<MemberExpr>(L);
             ME && isa<FieldDecl>(ME->getMemberDecl()) &&
             !cast<FieldDecl>(ME->getMemberDecl())->getParent()->isUnion() &&
             L->getType()->isScalarType())
      Out.Writes.insert(ME->getMemberDecl()->getCanonicalDecl());
    else
      Out.WritesMemory = true;
  }
  void effects(const Stmt *E, Effects &Out) {
    if (!E || isa<UnaryExprOrTypeTraitExpr, OffsetOfExpr>(E))
      return;
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E))
      return SharedCalls && SharedCalls->count(OVE)
                 ? void()
                 : effects(OVE->getSourceExpr(), Out);
    // An array's address is not a read of it. For an array field of fixed
    // size reached through a pointer ('s->buf'), it reads the pointer only:
    // neither the address nor the size depends on what the struct holds.
    if (const auto *CE = dyn_cast<ImplicitCastExpr>(E);
        CE && CE->getCastKind() == CK_ArrayToPointerDecay) {
      const Expr *A = CE->getSubExpr()->IgnoreParens();
      if (isa<DeclRefExpr>(A))
        return;
      if (const auto *ME = dyn_cast<MemberExpr>(A);
          ME && ME->isArrow() && isa<FieldDecl>(ME->getMemberDecl()) &&
          Ctx.getAsConstantArrayType(ME->getType()))
        return effects(ME->getBase(), Out);
    }
    // A pointer is read with its count.
    auto Counts = [&](QualType T) {
      if (const auto *BT = T->getAs<BoundsAttributedType>())
        for (const TypeCoupledDeclRefInfo &I : BT->dependent_decls())
          Out.Reads.insert(I.getDecl()->getCanonicalDecl());
    };
    if (const auto *DRE = dyn_cast<DeclRefExpr>(E)) {
      if (const auto *VD = dyn_cast<VarDecl>(DRE->getDecl())) {
        Out.Reads.insert(VD->getCanonicalDecl());
        Counts(VD->getType());
        if (!isLocal(VD))
          Out.ReadsMemory = true;
      }
      return;
    }
    if (const auto *ME = dyn_cast<MemberExpr>(E)) {
      const VarDecl *Whole = partOf(ME);
      if (Whole && isLocal(Whole))
        Out.Reads.insert(Whole);
      if (isa<FieldDecl>(ME->getMemberDecl()) && !(Whole && isLocal(Whole))) {
        Out.Reads.insert(ME->getMemberDecl()->getCanonicalDecl());
        Out.ReadsMemory = true;
      }
      Counts(ME->getMemberDecl()->getType());
    } else if (const auto *UO = dyn_cast<UnaryOperator>(E)) {
      if (UO->isIncrementDecrementOp())
        effectsOfWrite(UO->getSubExpr(), Out);
      if (UO->getOpcode() == UO_Deref)
        Out.ReadsMemory = true;
    } else if (const auto *BO = dyn_cast<BinaryOperator>(E)) {
      if (BO->isAssignmentOp())
        effectsOfWrite(BO->getLHS(), Out);
    } else if (isa<ArraySubscriptExpr>(E)) {
      if (const VarDecl *Whole = partOf(cast<Expr>(E)); !Whole || !isLocal(Whole))
        Out.ReadsMemory = true;
    } else if (const auto *CE = dyn_cast<CallExpr>(E)) {
      const FunctionDecl *FD = CE->getDirectCallee();
      Out.ReadsMemory = true;
      if (!FD || (libcWrites(FD) != LibcWrites::Nothing &&
                  !FD->hasAttr<ConstAttr>() && !FD->hasAttr<PureAttr>() &&
                  !(FD->getBuiltinID() &&
                    (Ctx.BuiltinInfo.isConst(FD->getBuiltinID()) ||
                     Ctx.BuiltinInfo.isPure(FD->getBuiltinID())))))
        Out.WritesMemory = true;
    } else if (isa<AtomicExpr, StmtExpr>(E)) {
      Out.ReadsMemory = Out.WritesMemory = true;
    }
    for (const Stmt *C : E->children())
      effects(C, Out);
  }
  /// Evaluating X may change what evaluating Y reads.
  static bool disturbs(const Effects &X, const Effects &Y) {
    return (X.WritesMemory && Y.ReadsMemory) ||
           llvm::any_of(X.Writes, [&](const Decl *D) {
             return Y.Reads.count(D) || (Y.ReadsMemory && isa<FieldDecl>(D) &&
                                         Y.Reads.empty());
           });
  }
  /// The call results in E that were computed once and saved: opaque values
  /// whose source is a call.
  static void savedCalls(const Stmt *E,
                         llvm::SmallPtrSetImpl<const OpaqueValueExpr *> &Out) {
    if (!E)
      return;
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E)) {
      if (isa<CallExpr>(OVE->getSourceExpr()->IgnoreParens()))
        Out.insert(OVE);
      return savedCalls(OVE->getSourceExpr(), Out);
    }
    for (const Stmt *C : E->children())
      savedCalls(C, Out);
  }
  /// Set while Y's effects are collected: the saved call results X holds too.
  const llvm::SmallPtrSetImpl<const OpaqueValueExpr *> *SharedCalls = nullptr;
  bool disturbs(const Expr *X, const Expr *Y) {
    Effects EX, EY;
    effects(X, EX);
    if (!EX.writes())
      return false;
    // A call result that both operands hold is one call, made once: its
    // value is the result, which nothing later changes, so the call does not
    // disturb itself ('use(get(p, n), n)' checks get's result against its
    // own bounds). Whatever else Y reads is still compared with all X writes,
    // that call included.
    llvm::SmallPtrSet<const OpaqueValueExpr *, 4> Shared;
    savedCalls(X, Shared);
    llvm::SaveAndRestore<decltype(SharedCalls)> Skip(SharedCalls, &Shared);
    effects(Y, EY);
    return disturbs(EX, EY);
  }
  /// Somewhere in E one operand changes what another reads. Facts are those
  /// after E, so the other's value is not what they say:
  /// 's->i + (s->i = 0, 0)'.
  bool unordered(const Stmt *E) {
    if (!E || isa<UnaryExprOrTypeTraitExpr, OffsetOfExpr>(E))
      return false;
    if (auto It = Unordered.find(E); It != Unordered.end())
      return It->second;
    bool R = false;
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E))
      R = unordered(OVE->getSourceExpr());
    for (const Stmt *C : E->children())
      R = R || unordered(C);
    llvm::SmallVector<const Expr *, 4> Ops;
    if (const auto *BO = dyn_cast<BinaryOperator>(E);
        BO && !BO->isLogicalOp() && !BO->isAssignmentOp() &&
        BO->getOpcode() != BO_Comma)
      Ops = {BO->getLHS(), BO->getRHS()};
    else if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(E))
      Ops = {ASE->getBase(), ASE->getIdx()};
    else if (const auto *CE = dyn_cast<CallExpr>(E); CE && !CXX)
      Ops.append(CE->arg_begin(), CE->arg_end());
    for (unsigned I = 0; !R && I < Ops.size(); ++I)
      for (unsigned J = 0; !R && J < Ops.size(); ++J)
        R = I != J && disturbs(Ops[I], Ops[J]);
    return Unordered[E] = R;
  }
  llvm::DenseMap<const Stmt *, bool> Unordered;

  /// E assigns to something itself, or (Calls) calls a function that may.
  static bool writes(const Stmt *E, bool Calls) {
    if (!E)
      return false;
    if (isa<StmtExpr>(E) || (Calls && isa<CallExpr, AtomicExpr>(E)))
      return true;
    if (const auto *BO = dyn_cast<BinaryOperator>(E);
        BO && BO->isAssignmentOp())
      return true;
    if (const auto *UO = dyn_cast<UnaryOperator>(E);
        UO && UO->isIncrementDecrementOp())
      return true;
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E);
        OVE && writes(OVE->getSourceExpr(), Calls))
      return true;
    return llvm::any_of(E->children(),
                        [&](const Stmt *C) { return writes(C, Calls); });
  }
  bool provePre(const CallExpr *CE, Failure &F) {
    CCond C = preOf(Ctx, CE->getDirectCallee());
    auto Val = [&](const CLeaf &L) {
      return L.K == CLeaf::None ? Term::cst(0) : argTerm(CE, L.Idx);
    };
    for (unsigned I = 0; I < C.size(); ++I)
      for (unsigned J = 0; J < C[I].Atoms.size(); ++J) {
        const CAtom &A = C[I].Atoms[J];
        Term X = Val(A.X), Y = Val(A.Y);
        bool Ok = X.Known && Y.Known &&
                  (A.NE ? proveLE(X, Y, A.C - 1) || proveLE(Y, X, -A.C - 1)
                        : proveLE(X, Y, A.C));
        if (!Ok) {
          F.Cmp = I;
          F.Atom = J;
          return false;
        }
      }
    return true;
  }

  static std::string fieldKey(const FieldDecl *FD) {
    return "." + llvm::utohexstr(uintptr_t(FD));
  }
  VarId pathVar(const std::string &K, QualType Ty, const VarDecl *Root,
                const FieldDecl *FD) {
    auto [It, New] = Paths.try_emplace(K, 0);
    if (New) {
      It->second = newVar(Ty, Root, /*Path=*/true);
      Vars[It->second].Field = FD;
    }
    addRange(It->second, Ty);
    return It->second;
  }
  //===--- What calls write
  //------------------------------------------------===//

  /// Locals that only ever hold null or what an allocator returned: memory
  /// no other object overlaps (see freshTarget).
  llvm::DenseSet<const VarDecl *> FreshVars;

  /// c ? a : b of integer or pointer type: variables each arm's block sets
  /// to that arm's value (a pointer's offset and size), so at the join they
  /// keep what holds of both ('n = x < y ? x : y' is at most x and at most
  /// y; 'c ? "true" : "false"' holds at least 5 bytes).
  struct CondVar {
    VarId V, Cnt = 0;
  };
  llvm::DenseMap<const Expr *, const ConditionalOperator *> ArmOf;
  llvm::DenseMap<const ConditionalOperator *, CondVar> CondVars;
  void findArms(const Stmt *S) {
    if (!S)
      return;
    if (const auto *CO = dyn_cast<ConditionalOperator>(S)) {
      QualType Ty = CO->getType();
      if (Ty->isIntegralOrEnumerationType())
        CondVars[CO] = {newVar(Ty)};
      else if (Ty->isPointerType())
        CondVars[CO] = {newVar(Ctx.getPointerDiffType()),
                        newVar(Ctx.getSizeType())};
      if (CondVars.count(CO))
        for (const Expr *A : {CO->getTrueExpr(), CO->getFalseExpr()})
          ArmOf[A] = CO;
    }
    for (const Stmt *C : S->children())
      findArms(C);
  }
  void forgetCond(const ConditionalOperator *CO, const CondVar &C) {
    if (C.Cnt) {
      St->kill(C.V);
      St->kill(C.Cnt);
      addRange(C.Cnt, Ctx.getSizeType());
      return;
    }
    St->kill(C.V);
    addRange(C.V, CO->getType());
  }
  /// After the CFG element E: when it is an arm, the ?: takes its value (an
  /// arm with side effects is read before them, so it gives nothing).
  void armDone(const Stmt *E) {
    auto It = ArmOf.find(dyn_cast<Expr>(E));
    if (It == ArmOf.end())
      return;
    const ConditionalOperator *CO = It->second;
    const CondVar &C = CondVars.find(CO)->second;
    const Expr *A = cast<Expr>(E);
    if (A->HasSideEffects(Ctx))
      return forgetCond(CO, C);
    if (C.Cnt) {
      PtrVal P = evalPtr(A);
      if (!P.Known || P.Null || !P.Off.Known || !P.Cnt.Known)
        return forgetCond(CO, C);
      assignInt(C.V, Ctx.getPointerDiffType(), P.Off);
      assignInt(C.Cnt, Ctx.getSizeType(), P.Cnt);
      return;
    }
    Term T = evalInt(A);
    if (!T.Known || !fits(T, CO->getType()))
      return forgetCond(CO, C);
    assignInt(C.V, CO->getType(), T);
  }

  /// A call to a C library allocator that hands out new memory: alloc_size,
  /// and no pointer argument (realloc's result may be its argument's memory).
  bool isFreshAlloc(const Expr *E) const {
    while (true) {
      E = E->IgnoreParens();
      if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E))
        E = OVE->getSourceExpr();
      else if (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(E))
        E = MSE->getWrappedExpr();
      else if (const auto *PPE = dyn_cast<BoundsSafetyPointerPromotionExpr>(E))
        E = PPE->getPointer();
      else if (const auto *CE = dyn_cast<CastExpr>(E);
               CE && (CE->getCastKind() == CK_NoOp ||
                      CE->getCastKind() == CK_BitCast ||
                      CE->getCastKind() == CK_BoundsSafetyPointerCast))
        E = CE->getSubExpr();
      else
        break;
    }
    const auto *CE = dyn_cast<CallExpr>(E);
    const FunctionDecl *FD = CE ? CE->getDirectCallee() : nullptr;
    if (!FD || !FD->hasAttr<AllocSizeAttr>() ||
        !isLibcDecl(Ctx.getSourceManager(), FD))
      return false;
    return llvm::none_of(FD->parameters(), [](const ParmVarDecl *P) {
      return P->getType()->isPointerType();
    });
  }
  /// Every value a local pointer is given (initializer or '=') is null or a
  /// fresh allocation; any other write ('+=', '++', '= q') rules it out.
  void findFreshVars(const Stmt *Body) {
    llvm::DenseSet<const VarDecl *> Cand, Not;
    auto Give = [&](const VarDecl *VD, const Expr *V) {
      if (!VD || !VD->getType()->isPointerType())
        return;
      if (V && (isFreshAlloc(V) ||
                V->isNullPointerConstant(Ctx, Expr::NPC_ValueDependentIsNull)))
        Cand.insert(VD);
      else
        Not.insert(VD);
    };
    std::function<void(const Stmt *)> Walk = [&](const Stmt *S) {
      if (!S)
        return;
      if (const auto *DS = dyn_cast<DeclStmt>(S))
        for (const Decl *Dc : DS->decls())
          if (const auto *VD = dyn_cast<VarDecl>(Dc); VD && isLocal(VD))
            Give(VD, VD->getInit());
      if (const auto *BO = dyn_cast<BinaryOperator>(S);
          BO && BO->isAssignmentOp())
        if (const VarDecl *VD = localDecl(BO->getLHS()))
          Give(VD, BO->getOpcode() == BO_Assign ? BO->getRHS() : nullptr);
      if (const auto *UO = dyn_cast<UnaryOperator>(S);
          UO && UO->isIncrementDecrementOp())
        if (const VarDecl *VD = localDecl(UO->getSubExpr()))
          Not.insert(VD);
      for (const Stmt *C : S->children())
        Walk(C);
    };
    Walk(Body);
    for (const VarDecl *VD : Cand)
      if (!Not.count(VD) && isLocal(VD))
        FreshVars.insert(VD);
  }
  /// The fresh local whose memory the lvalue (or pointer) E is in, if any:
  /// 'b[i]', '*b', 'b->f', 'b + n' for b in FreshVars. A pointer stepped
  /// out of b's object is caught by that access's own bounds check.
  /// The pointer as written under the implicit conversions and bounds
  /// wrappers -fbounds-safety adds for a call argument: its pointee is the
  /// type of the memory the callee writes ('char', not the parameter's
  /// 'void').
  static const Expr *asWritten(const Expr *E) {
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
  const VarDecl *freshTarget(const Expr *E) const {
    while (true) {
      E = E->IgnoreParenCasts();
      if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(E))
        E = ASE->getBase();
      else if (const auto *UO = dyn_cast<UnaryOperator>(E);
               UO && UO->getOpcode() == UO_Deref)
        E = UO->getSubExpr();
      else if (const auto *ME = dyn_cast<MemberExpr>(E))
        E = ME->getBase();
      else if (const auto *BO = dyn_cast<BinaryOperator>(E);
               BO && (BO->getOpcode() == BO_Add || BO->getOpcode() == BO_Sub) &&
               BO->getType()->isPointerType())
        E = BO->getLHS()->getType()->isPointerType() ? BO->getLHS()
                                                     : BO->getRHS();
      else if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E))
        E = OVE->getSourceExpr();
      else
        break;
    }
    const auto *DRE = dyn_cast<DeclRefExpr>(E);
    const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
    return VD && FreshVars.count(VD) && VD->getType()->isPointerType()
               ? VD
               : nullptr;
  }

  enum class LibcWrites { Unknown, Nothing, Args };
  /// What a C library function writes besides errno and its own state.
  /// Nothing: it reads or allocates or frees (free ends the object's life,
  /// so nothing reads it after). Args: only what its pointer arguments
  /// point to. Each calls no code of the program's (not stdio: funopen
  /// streams call the program back), on glibc, musl, picolibc and Apple's
  /// libc.
  LibcWrites libcWrites(const FunctionDecl *FD) const {
    if (!FD || !FD->getIdentifier() || !FD->isExternC() ||
        !isLibcDecl(Ctx.getSourceManager(), FD))
      return LibcWrites::Unknown;
    StringRef N = FD->getName();
    if (llvm::is_contained({"strlen",
                            "strnlen",
                            "strcmp",
                            "strncmp",
                            "memcmp",
                            "memchr",
                            "strchr",
                            "strrchr",
                            "strstr",
                            "malloc",
                            "calloc",
                            "aligned_alloc",
                            "free",
                            "abs",
                            "labs",
                            "llabs",
                            "fopen",
                            "rename",
                            "remove",
                            "isalnum",
                            "isalpha",
                            "isblank",
                            "iscntrl",
                            "isdigit",
                            "isgraph",
                            "islower",
                            "isprint",
                            "ispunct",
                            "isspace",
                            "isupper",
                            "isxdigit",
                            "tolower",
                            "toupper",
                            "__error",
                            "__errno_location"},
                           N))
      return LibcWrites::Nothing;
    if (llvm::is_contained(
            {"fwrite", "fread", "fclose", "fflush", "fputs", "fputc", "putc"},
            N))
      return LibcWrites::Args;
    if (llvm::is_contained({"memcpy", "memmove", "memset", "snprintf", "strtol",
                            "strtoul", "strtoll", "strtoull", "strtod",
                            "strtof", "strtold"},
                           N))
      return LibcWrites::Args;
    return LibcWrites::Unknown;
  }
  /// What a call writes, for the facts on paths. Every call may write errno
  /// or a C library buffer a local pointer points into, so '*p' paths die.
  void callEffect(const CallExpr *CE) {
    const FunctionDecl *FD = CE->getDirectCallee();
    if (FD && FD->getBuiltinID() == Builtin::BI__builtin_safec_take &&
        CE->getNumArgs() == 1)
      return takeEffect(CE->getArg(0));
    LibcWrites W = libcWrites(FD);
    // A local struct whose address is never taken is out of every callee's
    // reach.
    if (W == LibcWrites::Unknown || InUnsafeCode)
      return killPaths([&](const VarInfo &I) {
        return InUnsafeCode || !I.Root || I.Root->getType()->isPointerType() ||
               I.Deref;
      });
    killPaths([](const VarInfo &I) { return I.Deref; });
    if (W == LibcWrites::Nothing)
      return;
    for (const Expr *Arg : CE->arguments()) {
      const Expr *A = asWritten(Arg);
      QualType T = A->getType();
      QualType Pointee = T->isPointerType() ? T->getPointeeType()
                         : T->isArrayType()
                             ? QualType(T->getPointeeOrArrayElementType(), 0)
                             : QualType();
      if (Pointee.isNull() || Pointee.isConstQualified())
        continue;
      killStore(Pointee, freshTarget(A));
    }
  }
  /// _Take(lv): lv becomes null (a pointer store, which writes no integer)
  /// and the count it is __counted_by becomes 0. The count is killed, which
  /// is weaker than setting it to 0 but enough.
  void takeEffect(const Expr *LV) {
    LV = LV->IgnoreParens();
    if (const VarDecl *VD = localDecl(LV)) {
      killRooted(VD);
      if (isPtrVar(VD))
        assignPtr(VD, PtrVal());
    } else {
      killStore(LV->getType(), freshTarget(LV));
    }
    const auto *CAT = LV->getType()->getAs<CountAttributedType>();
    if (!CAT)
      return;
    const auto *ME = dyn_cast<MemberExpr>(LV);
    const VarDecl *Root = nullptr;
    std::optional<std::string> Key = ME ? pathKey(ME, Root) : std::nullopt;
    for (const TypeCoupledDeclRefInfo &I : CAT->dependent_decls()) {
      const auto *FD = dyn_cast<FieldDecl>(I.getDecl());
      if (const auto *VD = dyn_cast<VarDecl>(I.getDecl())) {
        if (auto X = intVar(VD)) {
          St->kill(*X);
          addRange(*X, VD->getType());
        }
        continue;
      }
      if (!FD || !Key) {
        killStore(I.getDecl()->getType());
        continue;
      }
      const auto *Self = cast<FieldDecl>(ME->getMemberDecl());
      std::string CK =
          Key->substr(0, Key->size() - fieldKey(Self).size()) + fieldKey(FD);
      if (auto It = Paths.find(CK); It != Paths.end())
        St->kill(It->second);
    }
  }

  /// A C library call's facts, after it: about its result, and the values its
  /// arguments had (the call may change what an argument expression reads).
  void transferCall(const CallExpr *CE) {
    const FunctionDecl *FD = CE->getDirectCallee();
    const CCond *C = FD ? &libPost(FD) : nullptr;
    if (!C || C->empty())
      return callEffect(CE);
    llvm::SmallDenseMap<unsigned, VarId, 4> Snap;
    for (const CCmp &Cmp : *C)
      for (const CAtom &A : Cmp.Atoms)
        for (const CLeaf *L : {&A.X, &A.Y}) {
          if (L->K != CLeaf::Param || L->Idx >= CE->getNumArgs() ||
              Snap.count(L->Idx))
            continue;
          const Expr *Arg = CE->getArg(L->Idx);
          auto [It, New] = CallArgs.try_emplace({CE, L->Idx}, 0);
          if (New)
            It->second = newVar(Arg->getType());
          VarId V = It->second;
          St->kill(V);
          Term T = evalInt(Arg);
          if (T.Known && (T.S == 1 || T.V == Zero))
            assertEq(V, T);
          addRange(V, Arg->getType());
          Snap[L->Idx] = V;
        }
    callEffect(CE);
    auto [It, New] = CallResults.try_emplace(CE, 0);
    if (New)
      It->second = newVar(CE->getType());
    VarId R = It->second;
    St->kill(R);
    addRange(R, CE->getType());
    assumeCond(*C, [&](const CLeaf &L) -> Term {
      if (L.K == CLeaf::Result)
        return Term::var(R);
      if (L.K == CLeaf::Param)
        if (auto It = Snap.find(L.Idx); It != Snap.end())
          return Term::var(It->second);
      return {};
    });
  }

  //===--- Integer types
  //---------------------------------------------------===//

  /// The range of T, each end absent when it is beyond what facts hold.
  std::pair<std::optional<int64_t>, std::optional<int64_t>>
  typeRange(QualType T) const {
    T = T.getCanonicalType();
    if (const auto *ET = T->getAs<EnumType>())
      T = ET->getDecl()->getIntegerType();
    if (T.isNull() || !T->isIntegerType())
      return {std::nullopt, std::nullopt};
    if (T->isBooleanType())
      return {0, 1};
    unsigned W = Ctx.getIntWidth(T);
    bool Signed = T->isSignedIntegerType();
    auto Clip = [](llvm::APInt V, bool Sgn) -> std::optional<int64_t> {
      if (Sgn ? V.getSignificantBits() > 62 : V.getActiveBits() > 61)
        return std::nullopt;
      return Sgn ? V.getSExtValue() : int64_t(V.getZExtValue());
    };
    if (Signed)
      return {Clip(llvm::APInt::getSignedMinValue(W), true),
              Clip(llvm::APInt::getSignedMaxValue(W), true)};
    return {0, Clip(llvm::APInt::getMaxValue(W), false)};
  }
  /// The largest value of T, saturated: types of more than 62 bits all read
  /// as "large".
  int64_t typeMax(QualType T) const {
    auto [Lo, Hi] = typeRange(T);
    return Hi ? *Hi : Big + 1;
  }
  void addRange(VarId V, QualType T) {
    auto [Lo, Hi] = typeRange(T);
    if (Lo)
      St->addLE(Zero, V, -*Lo);
    if (Hi)
      St->addLE(V, Zero, *Hi);
  }
  void addRangeTerm(Term TT, QualType Ty) {
    auto [Lo, Hi] = typeRange(Ty);
    if (Lo)
      assertLE(Term::cst(*Lo), TT, 0);
    if (Hi)
      assertLE(TT, Term::cst(*Hi), 0);
  }
  Term rangeTemp(const Expr *Key, QualType T) {
    VarId V = tempFor(Key, T);
    addRange(V, T);
    return Term::var(V);
  }

  /// T provably survives a store into FD, which keeps only its width's bits.
  bool fitsBitField(Term T, const FieldDecl *FD) {
    if (!FD->isBitField())
      return true;
    unsigned W = FD->getBitWidthValue();
    if (W == 0 || W > 62 || !T.Known)
      return false;
    const bool Signed = FD->getType()->isSignedIntegerOrEnumerationType();
    const int64_t Hi = (int64_t(1) << (Signed ? W - 1 : W)) - 1;
    return proveLE(Term::cst(Signed ? -Hi - 1 : 0), T, 0) &&
           proveLE(T, Term::cst(Hi), 0);
  }
  /// T provably lies within Ty's range.
  bool fits(Term T, QualType Ty) {
    if (!T.Known)
      return false;
    auto [Lo, Hi] = typeRange(Ty);
    if (!Lo && !Ty->isSignedIntegerOrEnumerationType())
      Lo = 0;
    if (Lo && !proveLE(Term::cst(*Lo), T, 0))
      return false;
    if (Hi && proveLE(T, Term::cst(*Hi), 0))
      return true;
    // At most another variable whose type is no wider, through a sum or
    // difference of the two ('n - i == 2' puts 'i + 1' below n).
    if (Hi)
      return T.V != Zero &&
             llvm::any_of(Deps.lookup(T.V), [&](const auto &Dep) {
               const DerivedInfo &I = DerivedOf.find(Dep.first)->second;
               return llvm::any_of(std::array{I.X, I.Y}, [&](VarId Y) {
                 return Y != T.V && Y != Zero && !Vars[Y].Ty.isNull() &&
                        maxFits(Vars[Y].Ty, Ty) && proveLE(T, Term::var(Y), 0);
               });
             });
    // A type too wide for facts: T fits if it is at most a variable whose own
    // type is no wider.
    // A scaled value fits if its bounds, scaled, stay within what facts hold
    // (2^61, well inside a 64-bit type); a bound alone says nothing of
    // 1000 * x for x below 2^60.
    if (T.V == Zero)
      return true;
    if (T.S != 1) {
      auto U = St->ub(T.V), L = St->lb(T.V);
      int64_t M;
      return U && !mulOv(*U, T.S, M) && !addOv(M, T.C, M) &&
             (!Ty->isSignedIntegerOrEnumerationType() ||
              (L && !mulOv(*L, T.S, M) && !addOv(M, T.C, M)));
    }
    // A signed type's own minimum is too wide for facts too: only a value
    // that is not below its variable, or that has a lower bound, is above it.
    // (The variable's type may be wider than Ty, as a '__int128' is than a
    // 'long': then being no lower than the variable says nothing.)
    if (Ty->isSignedIntegerOrEnumerationType() && !St->lb(T.V) &&
        (T.C < 0 || Vars[T.V].Ty.isNull() || !minFits(Vars[T.V].Ty, Ty)))
      return false;
    if (T.C <= 0 && !Vars[T.V].Ty.isNull() && maxFits(Vars[T.V].Ty, Ty))
      return true;
    if (St->ub(T.V))
      return true;
    llvm::SmallVector<VarId, 16> Above;
    if (St->D.anyFrom(T.V, [&](VarId Y, int64_t C) {
      if (Y == Zero)
        return false;
      int64_t R;
      if (!Vars[Y].Ty.isNull() && maxFits(Vars[Y].Ty, Ty)) {
        if (!addOv(C, T.C, R) && R <= 0)
          return true;
        if (Above.size() < 16)
          Above.push_back(Y);
      }
      // At most a bounded variable plus a constant: within what facts hold,
      // far inside the type (as for a bounded T.V above).
      int64_t M;
      if (!addOv(C, T.C, R))
        if (auto U = St->ub(Y); U && !addOv(*U, R, M))
          return true;
      return false;
    }))
      return true;
    // 'off + 4' after 'n - off >= 8': at most n, through the difference.
    return llvm::any_of(
        Above, [&](VarId Y) { return proveLE(T, Term::var(Y), 0); });
  }
  /// Every value of From is at least the least value of the signed type To.
  bool minFits(QualType From, QualType To) {
    if (!From->isIntegralOrEnumerationType())
      return false;
    return !From->isSignedIntegerOrEnumerationType() ||
           Ctx.getIntWidth(From) <= Ctx.getIntWidth(To);
  }
  /// To holds From's largest value. (size_t's does not fit ptrdiff_t, though
  /// the two are equally wide.)
  bool maxFits(QualType From, QualType To) const {
    if (!From->isIntegralOrEnumerationType() || From->isBooleanType())
      return false;
    unsigned WF = Ctx.getIntWidth(From), WT = Ctx.getIntWidth(To);
    return !From->isSignedIntegerOrEnumerationType() &&
                   To->isSignedIntegerOrEnumerationType()
               ? WF < WT
               : WF <= WT;
  }
  /// Converting T, a value of type From, to To keeps it: To holds all of
  /// From, or From is signed and T is not negative.
  bool preserves(Term T, QualType From, QualType To) {
    if (From->isBooleanType() || To->isBooleanType())
      return false;
    unsigned WF = Ctx.getIntWidth(From), WT = Ctx.getIntWidth(To);
    bool SF = From->isSignedIntegerOrEnumerationType(),
         ST = To->isSignedIntegerOrEnumerationType();
    if (SF == ST)
      return WT >= WF;
    if (!SF)
      return WT > WF;
    return WT >= WF && proveLE(Term::cst(0), T, 0);
  }
  /// x + y, which a term cannot hold: a temp t with t - x in y's bounds and
  /// t - y in x's, when the sum cannot wrap.
  /// L + R <= v for some variable v whose type is unsigned and no wider than
  /// Ty: then the sum does not wrap in Ty ('old - n + w' where w == len - old
  /// is at most len). The candidates are the sum's variables, what a fact
  /// bounds them by, and the parts of derived ones.
  bool sumBelowVar(Term L, Term R, QualType Ty) {
    Lin F;
    if (!linAdd(F, L, 1, true) || !linAdd(F, R, 1, true))
      return false;
    llvm::SmallVector<VarId, 16> Cand;
    auto Push = [&](VarId V) {
      if (V == Zero || Cand.size() >= 16 || llvm::is_contained(Cand, V))
        return;
      Cand.push_back(V);
      if (auto It = DerivedOf.find(V); It != DerivedOf.end()) {
        Cand.size() < 16 && !llvm::is_contained(Cand, It->second.X)
            ? Cand.push_back(It->second.X)
            : void();
        Cand.size() < 16 && !llvm::is_contained(Cand, It->second.Y)
            ? Cand.push_back(It->second.Y)
            : void();
      }
    };
    for (auto [V, K] : F.T)
      if (K > 0) {
        Push(V);
        St->D.anyFrom(V, [&](VarId W, int64_t) {
          Push(W);
          return false;
        });
      }
    for (VarId V : Cand) {
      QualType VT = Vars[V].Ty;
      if (VT.isNull() || !VT->isIntegralOrEnumerationType() ||
          VT->isSignedIntegerOrEnumerationType() || VT->isBooleanType() ||
          Ctx.getIntWidth(VT) > Ctx.getIntWidth(Ty))
        continue;
      Lin G = F;
      if (linVar(G, V, -1, false) && proveLin(G))
        return true;
    }
    return false;
  }
  Term sumTemp(Term L, Term R, QualType Ty, const Expr *Key) {
    auto Lo = [&](Term X) -> std::optional<int64_t> {
      auto B = St->lb(X.V);
      int64_t V;
      return B && !addOv(*B, X.C, V) ? std::optional(V) : std::nullopt;
    };
    auto Hi = [&](Term X) -> std::optional<int64_t> {
      auto B = St->ub(X.V);
      int64_t V;
      return B && !addOv(*B, X.C, V) ? std::optional(V) : std::nullopt;
    };
    auto LL = Lo(L), LH = Hi(L), RL = Lo(R), RH = Hi(R);
    auto [TLo, THi] = typeRange(Ty);
    if (!TLo && !Ty->isSignedIntegerOrEnumerationType())
      TLo = 0;
    int64_t Sum;
    // A type too wide for facts holds every sum of two tracked values.
    bool HiOk = LH && RH && !addOv(*LH, *RH, Sum) && Sum <= typeMax(Ty);
    bool LoOk =
        LL && RL && !addOv(*LL, *RL, Sum) && Sum >= (TLo ? *TLo : -Big - 1);
    // Both operands are values of the unsigned type, so not negative.
    if (!Ty->isSignedIntegerOrEnumerationType())
      LoOk = true;
    if (!HiOk && LoOk && !Ty->isSignedIntegerOrEnumerationType())
      HiOk = sumBelowVar(L, R, Ty);
    if (!HiOk || !LoOk)
      return rangeTemp(Key, Ty);
    Term TT = add(L, R);
    if (!TT.Known)
      TT = Term::var(tempFor(Key, Ty));
    addRangeTerm(TT, Ty);
    for (auto [X, Y, YL, YH] :
         {std::tuple(L, R, RL, RH), std::tuple(R, L, LL, LH)}) {
      if (YL)
        assertLE(addTerms(X, Term::cst(*YL)), TT, 0);
      if (YH)
        assertLE(TT, addTerms(X, Term::cst(*YH)), 0);
    }
    return TT;
  }
  /// x - y (or c - y), which a term cannot hold: a temp t with t - x in
  /// -y's bounds (t itself, for a constant), when the difference cannot wrap.
  Term diffTemp(Term L, Term R, QualType Ty, const Expr *Key) {
    auto Bound = [&](Term X, bool Upper) -> std::optional<int64_t> {
      if (X.V == Zero)
        return X.C;
      auto B = Upper ? St->ub(X.V) : St->lb(X.V);
      int64_t V;
      return B && !addOv(*B, X.C, V) ? std::optional(V) : std::nullopt;
    };
    auto LL = Bound(L, false), LH = Bound(L, true), RL = Bound(R, false),
         RH = Bound(R, true);
    auto [TLo, THi] = typeRange(Ty);
    if (!TLo && !Ty->isSignedIntegerOrEnumerationType())
      TLo = 0;
    int64_t D;
    // An unsigned difference of two values of its type is at most the
    // first: it only has to be at least 0, which 'y <= x' says too.
    bool HiOk = (!LH || !RL || addOv(*LH, -*RL, D) || D > typeMax(Ty))
                    ? (!Ty->isSignedIntegerOrEnumerationType() ||
                       (THi && proveLE(L, R, *THi)))
                    : true;
    bool LoOk =
        (!LL || !RH || addOv(*LL, -*RH, D) || D < (TLo ? *TLo : -Big - 1))
            ? TLo && proveLE(R, L, -*TLo)
            : true;
    if (!HiOk || !LoOk)
      return rangeTemp(Key, Ty);
    Term TT = sub(L, R);
    if (!TT.Known || TT.V == Zero)
      TT = Term::var(tempFor(Key, Ty));
    addRangeTerm(TT, Ty);
    if (RH)
      assertLE(addTerms(L, Term::cst(-*RH)), TT, 0);
    if (RL)
      assertLE(TT, addTerms(L, Term::cst(-*RL)), 0);
    return TT;
  }
  Term checked(Term T, QualType Ty, const Expr *Key) {
    if (T.Known && fits(T, Ty))
      return T;
    return rangeTemp(Key, Ty);
  }

  //===--- Facts
  //-----------------------------------------------------------===//

  /// Records A <= B + K.
  void assertLE(Term A, Term B, int64_t K) {
    if (!A.Known || !B.Known || !St->Live)
      return;
    int64_t R;
    if (addOv(B.C, K, R) || addOv(R, -A.C, R))
      return;
    // A.S*x <= B.S*y + R
    if (A.V == Zero && B.V == Zero) {
      if (R < 0)
        St->Live = false;
      return;
    }
    if (B.V == Zero) {
      St->addLE(A.V, Zero, floorDiv(R, A.S));
      return;
    }
    if (A.V == Zero) {
      // B.S*y >= -R
      St->addLE(Zero, B.V, floorDiv(R, B.S));
      return;
    }
    if (A.S == B.S && A.V != B.V) {
      St->addLE(A.V, B.V, floorDiv(R, A.S));
      return;
    }
    Lin L;
    if (linAdd(L, A, 1, false) && linAdd(L, B, -1, false) &&
        !addOv(L.C, -K, L.C))
      assertLin(L);
  }
  /// A <= B + K follows from the facts.
  bool proveLE(Term A, Term B, int64_t K) {
    if (!A.Known || !B.Known)
      return false;
    if (!St->Live)
      return true;
    int64_t R;
    if (addOv(B.C, K, R) || addOv(R, -A.C, R))
      return false;
    if (A.V == Zero && B.V == Zero)
      return R >= 0;
    if (A.V != Zero && B.V != Zero && A.S == B.S)
      if (auto C = St->get(A.V, B.V); C && *C <= floorDiv(R, A.S))
        return true;
    // Through constant bounds: max(A.S*x) <= min(B.S*y) + R.
    int64_t MaxA = 0, MinB = 0, T;
    std::optional<int64_t> U = A.V == Zero ? 0 : St->ub(A.V),
                           L = B.V == Zero ? 0 : St->lb(B.V);
    if (U && L && !mulOv(*U, A.V == Zero ? 1 : A.S, MaxA) &&
        !mulOv(*L, B.V == Zero ? 1 : B.S, MinB) && !addOv(MinB, R, T) &&
        MaxA <= T)
      return true;
    // A - B - K <= 0 as a linear form: as written (a derived variable read
    // whole), then with derived variables expanded, so that one for another
    // pair of the terms can be put back.
    for (bool Expand : {false, true}) {
      Lin F;
      if (linAdd(F, A, 1, Expand) && linAdd(F, B, -1, Expand) &&
          !addOv(F.C, -K, F.C) && proveLin(F))
        return true;
    }
    return false;
  }
  void assertEq(VarId X, Term T) {
    assertLE(Term::var(X), T, 0);
    assertLE(T, Term::var(X), 0);
  }

  //===--- Integer expressions
  //---------------------------------------------===//

  std::optional<int64_t> constant(const Expr *E) {
    if (E->isValueDependent() || E->HasSideEffects(Ctx))
      return std::nullopt;
    Expr::EvalResult R;
    if (!E->EvaluateAsInt(R, Ctx))
      return std::nullopt;
    llvm::APSInt V = R.Val.getInt();
    if (V.isSigned() ? V.getSignificantBits() > 62 : V.getActiveBits() > 61)
      return std::nullopt;
    return V.getExtValue();
  }
  static bool isLeaf(const Expr *E) {
    return isa<IntegerLiteral, CharacterLiteral, UnaryExprOrTypeTraitExpr,
               ConstantExpr>(E) ||
           (isa<DeclRefExpr>(E) &&
            isa<EnumConstantDecl>(cast<DeclRefExpr>(E)->getDecl()));
  }

  /// A path of '.' fields from a local, or one '->' from a local pointer and
  /// then '.' fields: memory only stores of a compatible type can change.
  std::optional<std::string> pathKey(const Expr *L, const VarDecl *&Root) {
    std::string Key;
    L = L->IgnoreParens();
    while (const auto *ME = dyn_cast<MemberExpr>(L)) {
      const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
      if (!FD || FD->getParent()->isUnion() ||
          FD->getType().isVolatileQualified() || FD->getType()->isAtomicType())
        return std::nullopt;
      Key = "." + llvm::utohexstr(uintptr_t(FD)) + Key;
      if (ME->isArrow()) {
        const Expr *B = ME->getBase()->IgnoreParenImpCasts();
        if (const auto *OVE = dyn_cast<OpaqueValueExpr>(B))
          B = OVE->getSourceExpr()->IgnoreParenImpCasts();
        const auto *DRE = dyn_cast<DeclRefExpr>(B);
        const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
        if (!isLocal(VD))
          return std::nullopt;
        Root = VD;
        return llvm::utohexstr(uintptr_t(VD)) + "->" + Key;
      }
      L = ME->getBase()->IgnoreParens();
      // A struct value read through a counted field is bound once as an
      // opaque value: the path still starts at the same local.
      if (const auto *OVE = dyn_cast<OpaqueValueExpr>(L))
        L = OVE->getSourceExpr()->IgnoreParens();
    }
    if (Key.empty())
      return std::nullopt;
    const auto *DRE = dyn_cast<DeclRefExpr>(L);
    const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
    if (!isLocal(VD))
      return std::nullopt;
    Root = VD;
    return llvm::utohexstr(uintptr_t(VD)) + Key;
  }

  /// The current value of an integer lvalue.
  Term evalLValue(const Expr *L) {
    L = L->IgnoreParens();
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(L))
      return evalLValue(OVE->getSourceExpr());
    if (const auto *DRE = dyn_cast<DeclRefExpr>(L)) {
      if (const auto *VD = dyn_cast<VarDecl>(DRE->getDecl()))
        if (auto V = intVar(VD)) {
          addRange(*V, VD->getType());
          return Term::var(*V);
        }
    } else if (isa<MemberExpr>(L) &&
               L->getType()->isIntegralOrEnumerationType()) {
      const VarDecl *Root = nullptr;
      if (auto K = pathKey(L, Root)) {
        const auto *FD =
            dyn_cast<FieldDecl>(cast<MemberExpr>(L)->getMemberDecl());
        return Term::var(pathVar(*K, L->getType(), Root, FD));
      }
    } else if (const auto *UO = dyn_cast<UnaryOperator>(L);
               UO && UO->getOpcode() == UO_Deref &&
               L->getType()->isIntegralOrEnumerationType() &&
               !L->getType().isVolatileQualified() &&
               !L->getType()->isAtomicType()) {
      // '*p' for a local pointer p: a path, killed by every store and call
      // that could write it (Deref) and by any write to p.
      const Expr *B = UO->getSubExpr()->IgnoreParenImpCasts();
      if (const auto *OVE = dyn_cast<OpaqueValueExpr>(B))
        B = OVE->getSourceExpr()->IgnoreParenImpCasts();
      const auto *DRE = dyn_cast<DeclRefExpr>(B);
      const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
      if (isLocal(VD) && VD->getType()->isPointerType()) {
        VarId V = pathVar("*" + llvm::utohexstr(uintptr_t(VD)), L->getType(),
                          VD, nullptr);
        Vars[V].Deref = true;
        return Term::var(V);
      }
    }
    return rangeTemp(L, L->getType());
  }

  Term evalInt(const Expr *E) {
    E = E->IgnoreParens();
    QualType Ty = E->getType();
    if (unordered(E))
      return rangeTemp(E, Ty);
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E)) {
      // An opaque value is the program's own expression, evaluated (and
      // checked for overflow) like any other.
      llvm::SaveAndRestore<bool> NotStrict(Strict, false);
      return evalInt(OVE->getSourceExpr());
    }
    if (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(E))
      return evalInt(MSE->getWrappedExpr());
    if (const auto *AE = dyn_cast<AssumptionExpr>(E))
      return evalInt(AE->getWrappedExpr());
    if (const auto *CO = dyn_cast<ConditionalOperator>(E))
      if (auto It = CondVars.find(CO); It != CondVars.end() && !It->second.Cnt)
        return Term::var(It->second.V);
    if (const auto *FE = dyn_cast<FullExpr>(E); FE && !isa<ConstantExpr>(E))
      return evalInt(FE->getSubExpr());
    // A call with a bounds-annotated argument is wrapped in its argument
    // check; the value is the call's, which may carry a library fact.
    if (const auto *BCE = dyn_cast<BoundsCheckExpr>(E);
        BCE && isa<CallExpr>(BCE->getGuardedExpr()->IgnoreParens()))
      return evalInt(BCE->getGuardedExpr());
    if (!Ty->isIntegralOrEnumerationType())
      return {};
    if (!Strict || isLeaf(E))
      if (auto C = constant(E))
        return Term::cst(*C);
    if (const auto *CE = dyn_cast<CastExpr>(E)) {
      switch (CE->getCastKind()) {
      case CK_LValueToRValue:
        return evalLValue(CE->getSubExpr());
      case CK_IntegralCast:
      case CK_NoOp:
        if (CE->getSubExpr()->getType()->isIntegralOrEnumerationType()) {
          Term T = evalInt(CE->getSubExpr());
          if (T.Known &&
              (fits(T, Ty) || preserves(T, CE->getSubExpr()->getType(), Ty)))
            return T;
        }
        return rangeTemp(E, Ty);
      default:
        return rangeTemp(E, Ty);
      }
    }
    if (isa<DeclRefExpr, MemberExpr>(E) && E->isGLValue())
      return evalLValue(E);
    if (const auto *UO = dyn_cast<UnaryOperator>(E)) {
      switch (UO->getOpcode()) {
      case UO_Plus:
        return evalInt(UO->getSubExpr());
      case UO_Minus: {
        Term T = negConst(evalInt(UO->getSubExpr()));
        return T.Known ? checked(T, Ty, E) : rangeTemp(E, Ty);
      }
      case UO_PreInc:
      case UO_PreDec:
        return evalLValue(UO->getSubExpr());
      case UO_PostInc:
      case UO_PostDec:
        if (ExactIncs.count(UO))
          return addTerms(evalLValue(UO->getSubExpr()),
                          Term::cst(UO->isIncrementOp() ? -1 : 1));
        return rangeTemp(E, Ty);
      default:
        return rangeTemp(E, Ty);
      }
    }
    if (const auto *BO = dyn_cast<BinaryOperator>(E)) {
      switch (BO->getOpcode()) {
      case BO_Comma:
        return evalInt(BO->getRHS());
      case BO_Assign:
        if (const auto *DRE =
                dyn_cast<DeclRefExpr>(BO->getLHS()->IgnoreParens()))
          if (const auto *VD = dyn_cast<VarDecl>(DRE->getDecl());
              VD && intVar(VD))
            return evalLValue(DRE);
        return rangeTemp(E, Ty);
      case BO_Sub:
        if (BO->getLHS()->getType()->isPointerType() &&
            BO->getRHS()->getType()->isPointerType())
          return ptrDiff(BO);
        [[fallthrough]];
      default:
        // The assignment was applied when the walk reached it, so its value
        // is what the left side holds now.
        if (BO->isCompoundAssignmentOp())
          return evalLValue(BO->getLHS());
        return binop(BO->getOpcode(), evalInt(BO->getLHS()),
                     evalInt(BO->getRHS()), Ty, E);
      }
    }
    // strlen of a local string: the length its to-indexable bounds have.
    if (const auto *CE = dyn_cast<CallExpr>(E)) {
      const FunctionDecl *FD = CE->getDirectCallee();
      if (FD && FD->getIdentifier() && FD->getName() == "strlen" &&
          CE->getNumArgs() == 1 && libcWrites(FD) == LibcWrites::Nothing)
        if (auto L = strLenOf(CE->getArg(0)))
          return Term::var(*L);
    }
    // A container's size.
    if (const auto *MCE = dyn_cast<CXXMemberCallExpr>(E);
        CXX && MCE && (cxxMember(MCE, "size") || cxxMember(MCE, "length")))
      if (Term N = countOf(MCE->getImplicitObjectArgument()); N.Known)
        return N;
    // A call whose library fact the call's transfer recorded.
    if (const auto *CE = dyn_cast<CallExpr>(E))
      if (auto It = CallResults.find(CE); It != CallResults.end()) {
        addRange(It->second, Ty);
        return Term::var(It->second);
      }
    return rangeTemp(E, Ty);
  }

  Term binop(BinaryOperatorKind Op, Term L, Term R, QualType Ty,
             const Expr *Key) {
    switch (Op) {
    case BO_Add:
    case BO_AddAssign: {
      Term T = addTerms(L, R);
      if (!T.Known && L.Known && R.Known && L.S == 1 && R.S == 1 &&
          L.V != Zero && R.V != Zero)
        return sumTemp(L, R, Ty, Key);
      return checked(T, Ty, Key);
    }
    case BO_Sub:
    case BO_SubAssign: {
      Term T;
      if (R.isConst())
        T = addTerms(L, Term::cst(-R.C));
      else if (L.Known && R.Known && L.V == R.V && L.S == R.S)
        T = Term::cst(L.C - R.C);
      else if (L.Known && R.Known && R.S == 1 && R.V != Zero &&
               (L.V == Zero || L.S == 1))
        return diffTemp(L, R, Ty, Key);
      return checked(T, Ty, Key);
    }
    case BO_Mul:
    case BO_MulAssign:
      if (L.isConst())
        std::swap(L, R);
      if (R.isConst() && R.C == 0)
        return Term::cst(0);
      return checked(R.isConst() ? scaleTerm(L, R.C) : Term(), Ty, Key);
    case BO_Rem:
    case BO_RemAssign: {
      // 0 <= x % y < y when x >= 0 and y > 0; -y < x % y < y when only y > 0.
      VarId T = tempFor(Key, Ty);
      addRange(T, Ty);
      if (proveLE(Term::cst(1), R, 0)) {
        assertLE(Term::var(T), R, -1);
        if (proveLE(Term::cst(0), L, 0)) {
          assertLE(Term::cst(0), Term::var(T), 0);
          assertLE(Term::var(T), L, 0);
        }
      }
      return Term::var(T);
    }
    case BO_And:
    case BO_AndAssign: {
      // x & m is in [0, m] when m >= 0, and at most x when x >= 0 too.
      VarId T = tempFor(Key, Ty);
      addRange(T, Ty);
      for (Term M : {L, R})
        if (proveLE(Term::cst(0), M, 0)) {
          assertLE(Term::cst(0), Term::var(T), 0);
          assertLE(Term::var(T), M, 0);
        }
      return Term::var(T);
    }
    case BO_Div:
    case BO_DivAssign:
    case BO_Shr:
    case BO_ShrAssign: {
      // x / c and x >> c are in [0, x] for x >= 0 and c > 0 (c >= 0 for >>).
      VarId T = tempFor(Key, Ty);
      addRange(T, Ty);
      bool Div = Op == BO_Div || Op == BO_DivAssign;
      if (proveLE(Term::cst(0), L, 0) &&
          proveLE(Term::cst(Div ? 1 : 0), R, 0)) {
        assertLE(Term::cst(0), Term::var(T), 0);
        assertLE(Term::var(T), L, 0);
        if (Div && R.isConst() && L.Known && L.V != Zero)
          if (auto U = St->ub(L.V)) {
            int64_t M;
            if (!mulOv(*U, L.S, M) && !addOv(M, L.C, M))
              assertLE(Term::var(T), Term::cst(floorDiv(M, R.C)), 0);
          }
      }
      return Term::var(T);
    }
    case BO_LT:
    case BO_GT:
    case BO_LE:
    case BO_GE:
    case BO_EQ:
    case BO_NE:
    case BO_LAnd:
    case BO_LOr: {
      VarId T = tempFor(Key, Ty);
      St->addLE(Zero, T, 0);
      St->addLE(T, Zero, 1);
      return Term::var(T);
    }
    default:
      return rangeTemp(Key, Ty);
    }
  }

  //===--- Pointers
  //--------------------------------------------------------===//

  int64_t sizeOf(QualType T) const {
    if (T.isNull() || T->isIncompleteType() || T->isFunctionType() ||
        T->isSizelessType() || T->isVoidType() || !T->isConstantSizeType())
      return 0;
    return Ctx.getTypeSizeInChars(T).getQuantity();
  }
  int64_t pointeeSize(QualType PtrTy) const {
    const auto *PT = PtrTy->getAs<PointerType>();
    return PT ? sizeOf(PT->getPointeeType()) : 0;
  }

  std::string text(const Expr *E) const {
    const SourceManager &SM = Ctx.getSourceManager();
    // A count field named by an attribute is an implicit member access with
    // no location of its own: spell it from its base.
    if (const auto *ME = dyn_cast<MemberExpr>(E->IgnoreParenImpCasts());
        ME && ME->getMemberLoc().isInvalid())
      return text(ME->getBase()) + (ME->isArrow() ? "->" : ".") +
             ME->getMemberDecl()->getNameAsString();
    SourceRange R = E->getSourceRange();
    if (R.isValid() && !R.getBegin().isMacroID() && !R.getEnd().isMacroID()) {
      StringRef T = Lexer::getSourceText(CharSourceRange::getTokenRange(R), SM,
                                         S.getLangOpts());
      if (!T.empty() && T.size() < 60)
        return T.str();
    }
    std::string Out;
    llvm::raw_string_ostream OS(Out);
    E->printPretty(OS, nullptr, Ctx.getPrintingPolicy());
    return Out;
  }

  PtrVal arrayVal(const Expr *A) {
    PtrVal P;
    if (const auto *DRE = dyn_cast<DeclRefExpr>(A))
      if (const auto *VD = dyn_cast<VarDecl>(DRE->getDecl()))
        if (const auto *VAT = dyn_cast<VariableArrayType>(VD->getType())) {
          auto It = GhostCnt.find(VD);
          int64_t Es = sizeOf(VAT->getElementType());
          if (It == GhostCnt.end() || !Es)
            return P;
          P.Known = true;
          P.Off = Term::cst(0);
          P.Cnt = Term{true, It->second, Es, 0};
          P.CountText = text(VAT->getSizeExpr());
          P.CountElem = Es;
          return P;
        }
    const ConstantArrayType *CAT = Ctx.getAsConstantArrayType(A->getType());
    if (!CAT)
      return P;
    int64_t Es = sizeOf(CAT->getElementType());
    uint64_t N = CAT->getZExtSize();
    if (!Es || N > uint64_t(Big) / uint64_t(Es))
      return P;
    P.Known = true;
    P.Off = Term::cst(0);
    P.Cnt = Term::cst(int64_t(N) * Es);
    P.CountText = std::to_string(N);
    P.CountElem = Es;
    return P;
  }

  PtrVal addrOf(const Expr *L) {
    L = L->IgnoreParens();
    PtrVal P;
    if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(L)) {
      if (!ASE->getBase()->getType()->isPointerTypeWithBounds())
        return P;
      P = evalPtr(ASE->getBase());
      P.Off =
          add(P.Off, scaleTerm(evalInt(ASE->getIdx()), sizeOf(ASE->getType())));
      P.Known = P.Known && P.Off.Known;
      return P;
    }
    if (const auto *UO = dyn_cast<UnaryOperator>(L);
        UO && UO->getOpcode() == UO_Deref) {
      if (isWidePtr(UO->getSubExpr()->getType()))
        return evalPtr(UO->getSubExpr());
      return P;
    }
    // A variable, field or compound literal: its own extent, the narrowest
    // bounds the address can have.
    if (isa<DeclRefExpr, MemberExpr, CompoundLiteralExpr>(L)) {
      if (const auto *DRE = dyn_cast<DeclRefExpr>(L);
          DRE && !isa<VarDecl>(DRE->getDecl()))
        return P;
      if (int64_t Sz = sizeOf(L->getType())) {
        P.Known = true;
        P.Off = Term::cst(0);
        P.Cnt = Term::cst(Sz);
        P.CountText = "1";
        P.CountElem = Sz;
      }
    }
    return P;
  }

  /// A __single pointer made wide: one element, the bounds CodeGen gives it
  /// and what a __single pointer (or null) points to. Through casts between
  /// __single pointers, the smallest element any of them names.
  PtrVal singleVal(const Expr *E) {
    PtrVal P;
    int64_t Sz = 0;
    while (true) {
      QualType T = E->getType();
      if (!T->isSinglePointerType() || T->isBoundsAttributedType())
        return P;
      int64_t S1 = pointeeSize(T);
      if (!S1)
        return P;
      Sz = Sz ? std::min(Sz, S1) : S1;
      const auto *CE = dyn_cast<CastExpr>(E->IgnoreParens());
      if (!CE ||
          (CE->getCastKind() != CK_BitCast && CE->getCastKind() != CK_NoOp &&
           CE->getCastKind() != CK_BoundsSafetyPointerCast))
        break;
      E = CE->getSubExpr();
    }
    P.Known = true;
    P.Off = Term::cst(0);
    P.Cnt = Term::cst(Sz);
    P.CountText = "1";
    P.CountElem = Sz;
    return P;
  }

  PtrVal readPtrVar(const VarDecl *VD) {
    PtrVal P;
    auto It = St->Unit.find(VD);
    if (It == St->Unit.end())
      return P;
    int64_t U = It->second;
    auto Read = [&](VarId G) {
      auto Lo = St->lb(G), Hi = St->ub(G);
      int64_t C;
      if (Lo && Hi && *Lo == *Hi && !mulOv(*Lo, U, C))
        return Term::cst(C);
      return Term{true, G, U, 0};
    };
    P.Known = true;
    P.Off = Read(ghost(GhostOff, VD));
    P.Cnt = Read(ghost(GhostCnt, VD));
    P.CountElem = U;
    // Two reads of the variable in one state have the same lower bound.
    P.Root = VD;
    return P;
  }

  /// The value an expression reads, through parentheses, no-op casts and
  /// opaque values.
  static const Expr *valueOf(const Expr *E) {
    while (true) {
      E = E->IgnoreParens();
      if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E))
        E = OVE->getSourceExpr();
      else if (const auto *CE = dyn_cast<CastExpr>(E);
               CE && (CE->getCastKind() == CK_NoOp ||
                      CE->getCastKind() == CK_BitCast ||
                      CE->getCastKind() == CK_LValueToRValue ||
                      CE->getCastKind() == CK_BoundsSafetyPointerCast))
        E = CE->getSubExpr();
      else
        return E;
    }
  }
  /// A and B read the same value: one opaque value (evaluated once), or the
  /// same variable within one expression.
  bool sameValue(const Expr *A, const Expr *B) const {
    auto Outer = [](const Expr *E) {
      while (true) {
        E = E->IgnoreParens();
        const auto *CE = dyn_cast<CastExpr>(E);
        if (!CE ||
            (CE->getCastKind() != CK_NoOp && CE->getCastKind() != CK_BitCast &&
             CE->getCastKind() != CK_BoundsSafetyPointerCast))
          return E;
        E = CE->getSubExpr();
      }
    };
    const Expr *OA = Outer(A), *OB = Outer(B);
    if (OA == OB && isa<OpaqueValueExpr>(OA))
      return true;
    A = valueOf(A);
    B = valueOf(B);
    const auto *DA = dyn_cast<DeclRefExpr>(A), *DB = dyn_cast<DeclRefExpr>(B);
    return DA && DB && DA->getDecl() == DB->getDecl() &&
           isa<VarDecl>(DA->getDecl());
  }
  /// Where pointer A points, in bytes from where pointer B points: 0 for the
  /// same value, a field's offset for '&B->field' or B->array decayed.
  std::optional<int64_t> relPos(const Expr *A, const Expr *B) {
    if (sameValue(A, B))
      return 0;
    A = A->IgnoreParens();
    while (const auto *CE = dyn_cast<CastExpr>(A)) {
      if (CE->getCastKind() == CK_ArrayToPointerDecay)
        break;
      if (CE->getCastKind() != CK_NoOp && CE->getCastKind() != CK_BitCast &&
          CE->getCastKind() != CK_BoundsSafetyPointerCast)
        return std::nullopt;
      A = CE->getSubExpr()->IgnoreParens();
    }
    const Expr *L = nullptr;
    if (const auto *CE = dyn_cast<CastExpr>(A);
        CE && CE->getCastKind() == CK_ArrayToPointerDecay)
      L = CE->getSubExpr();
    else if (const auto *UO = dyn_cast<UnaryOperator>(A);
             UO && UO->getOpcode() == UO_AddrOf)
      L = UO->getSubExpr();
    const auto *ME = L ? dyn_cast<MemberExpr>(L->IgnoreParens()) : nullptr;
    if (!ME || !ME->isArrow() || !sameValue(ME->getBase(), B))
      return std::nullopt;
    const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
    if (!FD || FD->isBitField())
      return std::nullopt;
    return int64_t(Ctx.getFieldOffset(FD) / Ctx.getCharWidth());
  }

  /// The size of what a C library allocator with alloc_size(n, m) returned
  /// (calloc), when its bounds say 'n * m': the product as a number. Such a
  /// function returns null when the product does not fit (C says so of
  /// calloc), so a pointer that is not null has the whole product; the
  /// product computed in size_t could wrap and prove nothing.
  Term allocProduct(const Expr *Ptr, const Expr *CountE) {
    const auto *CE = dyn_cast<CallExpr>(valueOf(Ptr));
    const FunctionDecl *FD = CE ? CE->getDirectCallee() : nullptr;
    const auto *AS = FD ? FD->getAttr<AllocSizeAttr>() : nullptr;
    if (!AS || !AS->getNumElemsParam().isValid() ||
        !isLibcDecl(Ctx.getSourceManager(), FD))
      return {};
    CountE = CountE->IgnoreParenImpCasts();
    if (const auto *AE = dyn_cast<AssumptionExpr>(CountE))
      CountE = AE->getWrappedExpr();
    const auto *M = dyn_cast<BinaryOperator>(valueOf(CountE));
    if (!M || M->getOpcode() != BO_Mul)
      return {};
    const Expr *A = CE->getArg(AS->getElemSizeParam().getASTIndex());
    const Expr *B = CE->getArg(AS->getNumElemsParam().getASTIndex());
    if (!((sameValue(M->getLHS(), A) && sameValue(M->getRHS(), B)) ||
          (sameValue(M->getLHS(), B) && sameValue(M->getRHS(), A))))
      return {};
    Term TA = evalInt(A), TB = evalInt(B);
    if (TA.isConst())
      std::swap(TA, TB);
    if (!TB.isConst() || TB.C < 0)
      return {};
    return TB.C == 0 ? Term::cst(0) : scaleTerm(TA, TB.C);
  }

  /// E reads a parameter or field declared to hold a pointer that is not null.
  bool neverNull(const Expr *E) const {
    E = peel(E);
    const ValueDecl *VD = nullptr;
    if (const auto *DRE = dyn_cast<DeclRefExpr>(E))
      VD = dyn_cast<ParmVarDecl>(DRE->getDecl());
    else if (const auto *ME = dyn_cast<MemberExpr>(E))
      VD = dyn_cast<FieldDecl>(ME->getMemberDecl());
    if (!VD)
      return false;
    const auto *CAT = VD->getType()->getAs<CountAttributedType>();
    if (CAT && CAT->isOrNull())
      return false;
    auto N = VD->getType()->getNullability();
    return !N || *N == NullabilityKind::NonNull;
  }
  static bool readsSignedBitField(const Stmt *E) {
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E))
      return readsSignedBitField(OVE->getSourceExpr());
    if (const auto *ME = dyn_cast<MemberExpr>(E))
      if (const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
          FD && FD->isBitField() &&
          FD->getType()->isSignedIntegerOrEnumerationType())
        return true;
    return llvm::any_of(E->children(), [](const Stmt *C) {
      return C && readsSignedBitField(C);
    });
  }
  PtrVal promotion(const BoundsSafetyPointerPromotionExpr *PPE) {
    PtrVal P;
    const Expr *Ptr = PPE->getPointer();
    const Expr *Upper = PPE->getUpperBound();
    if (!Upper)
      return P;
    Upper = Upper->IgnoreParenImpCasts();
    // The upper bound of another pointer B, which this one points into: a
    // flexible array member, whose struct's bounds end where its count does.
    if (const auto *GB = dyn_cast<GetBoundExpr>(Upper)) {
      if (GB->getBoundKind() != GetBoundExpr::BK_Upper)
        return P;
      const Expr *B = GB->getSubExpr();
      const Expr *BPtr = B;
      if (const auto *BP =
              dyn_cast<BoundsSafetyPointerPromotionExpr>(B->IgnoreParens()))
        BPtr = BP->getPointer();
      PtrVal Q = evalPtr(B);
      auto R = relPos(Ptr, BPtr);
      if (!Q.Known || !R || !Q.Off.isConst())
        return P;
      P.Known = true;
      P.Off = Term::cst(0);
      P.Cnt = addTerms(Q.Cnt, Term::cst(-Q.Off.C - *R));
      P.Known = P.Cnt.Known;
      if (Q.CountOff == *R) {
        P.CountText = Q.CountText;
        P.CountElem = Q.CountElem;
      }
      return P;
    }
    const auto *BO = dyn_cast<BinaryOperator>(Upper);
    if (!BO || BO->getOpcode() != BO_Add ||
        !BO->getLHS()->getType()->isPointerType())
      return P;
    int64_t Es = pointeeSize(BO->getLHS()->getType());
    auto R = relPos(BO->getLHS(), Ptr);
    if (!Es || !R)
      return P;
    Term N = allocProduct(Ptr, BO->getRHS());
    if (!N.Known)
      N = evalInt(BO->getRHS());
    if (!N.Known)
      return P;
    // A count is never negative: every assignment and call that sets one
    // checks it, unless the pointer is null.
    // (The check is of the value stored, which a signed bit-field may turn
    // into a negative one.)
    if (neverNull(Ptr) && !readsSignedBitField(BO->getRHS()))
      assertLE(Term::cst(0), N, 0);
    P.Off = Term::cst(0);
    P.Cnt = addTerms(scaleTerm(N, Es), Term::cst(*R));
    P.Known = P.Cnt.Known;
    const Expr *CountE = BO->getRHS()->IgnoreParenImpCasts();
    if (const auto *AE = dyn_cast<AssumptionExpr>(CountE))
      CountE = AE->getWrappedExpr()->IgnoreParenImpCasts();
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(CountE))
      CountE = OVE->getSourceExpr()->IgnoreParenImpCasts();
    P.CountText = text(CountE);
    P.CountElem = Es;
    P.CountOff = *R;
    return P;
  }

  PtrVal evalPtr(const Expr *E) {
    E = E->IgnoreParens();
    PtrVal P;
    if (unordered(E))
      return P;
    if (const auto *CO = dyn_cast<ConditionalOperator>(E))
      if (auto It = CondVars.find(CO); It != CondVars.end() && It->second.Cnt) {
        P.Known = true;
        P.Off = Term::var(It->second.V);
        P.Cnt = Term::var(It->second.Cnt);
        P.CountElem = 1;
        P.Root = CO;
        return P;
      }
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E)) {
      P = evalPtr(OVE->getSourceExpr());
      P.Root = OVE;
      return P;
    }
    if (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(E))
      return evalPtr(MSE->getWrappedExpr());
    if (const auto *FE = dyn_cast<FullExpr>(E))
      return evalPtr(FE->getSubExpr());
    // The array up to its terminator: from here, some length of at least 0
    // (strlen's, for a local string).
    if (const auto *TIE = dyn_cast<TerminatedByToIndexableExpr>(E)) {
      std::optional<VarId> SL;
      if (!TIE->includesTerminator())
        SL = strLenOf(TIE->getPointer());
      VarId L = SL ? *SL : tempFor(E, Ctx.getSizeType());
      if (!SL) {
        St->kill(L);
        addRange(L, Ctx.getSizeType());
      }
      P.Known = true;
      P.Off = Term::cst(0);
      P.Cnt = Term::var(L);
      P.CountElem = pointeeSize(E->getType());
      return P;
    }
    if (const auto *PPE = dyn_cast<BoundsSafetyPointerPromotionExpr>(E))
      return promotion(PPE);
    if (const auto *CE = dyn_cast<CastExpr>(E)) {
      switch (CE->getCastKind()) {
      case CK_ArrayToPointerDecay:
        return arrayVal(CE->getSubExpr()->IgnoreParens());
      case CK_NullToPointer:
        P.Null = true;
        return P;
      case CK_LValueToRValue:
        if (const auto *DRE =
                dyn_cast<DeclRefExpr>(CE->getSubExpr()->IgnoreParens()))
          if (const auto *VD = dyn_cast<VarDecl>(DRE->getDecl());
              VD && isPtrVar(VD))
            return readPtrVar(VD);
        return P;
      case CK_BitCast:
      case CK_NoOp:
      case CK_BoundsSafetyPointerCast:
        if (isWidePtr(CE->getSubExpr()->getType()) ||
            isa<BoundsSafetyPointerPromotionExpr>(
                CE->getSubExpr()->IgnoreParens()))
          return evalPtr(CE->getSubExpr());
        if (CE->getCastKind() == CK_BoundsSafetyPointerCast)
          return singleVal(CE->getSubExpr());
        return P;
      default:
        return P;
      }
    }
    if (const auto *UO = dyn_cast<UnaryOperator>(E)) {
      if (UO->getOpcode() == UO_AddrOf)
        return addrOf(UO->getSubExpr());
      if (UO->getOpcode() == UO_PreInc || UO->getOpcode() == UO_PreDec)
        if (const auto *DRE =
                dyn_cast<DeclRefExpr>(UO->getSubExpr()->IgnoreParens()))
          if (const auto *VD = dyn_cast<VarDecl>(DRE->getDecl());
              VD && isPtrVar(VD))
            return readPtrVar(VD);
      return P;
    }
    if (const auto *BO = dyn_cast<BinaryOperator>(E)) {
      if (BO->getOpcode() == BO_Comma)
        return evalPtr(BO->getRHS());
      if (BO->getOpcode() == BO_Assign) {
        if (const auto *DRE =
                dyn_cast<DeclRefExpr>(BO->getLHS()->IgnoreParens()))
          if (const auto *VD = dyn_cast<VarDecl>(DRE->getDecl());
              VD && isPtrVar(VD))
            return readPtrVar(VD);
        return P;
      }
      if (BO->getOpcode() == BO_Add || BO->getOpcode() == BO_Sub) {
        bool LPtr = BO->getLHS()->getType()->isPointerType();
        const Expr *PtrE = LPtr ? BO->getLHS() : BO->getRHS();
        const Expr *IntE = LPtr ? BO->getRHS() : BO->getLHS();
        P = evalPtr(PtrE);
        P.Root = nullptr;
        Term I = scaleTerm(evalInt(IntE), pointeeSize(PtrE->getType()));
        P.Off = BO->getOpcode() == BO_Sub ? sub(P.Off, I) : add(P.Off, I);
        P.Known = P.Known && P.Off.Known;
        return P;
      }
    }
    return P;
  }

  /// One end of a pointer comparison in a bounds check: a position in bytes
  /// from the lower bound of the value Root.
  Term position(const Expr *E, const void *&Root) {
    while (true) {
      E = E->IgnoreParens();
      const auto *CE = dyn_cast<CastExpr>(E);
      if (!CE ||
          (CE->getCastKind() != CK_BoundsSafetyPointerCast &&
           CE->getCastKind() != CK_BitCast && CE->getCastKind() != CK_NoOp))
        break;
      E = CE->getSubExpr();
    }
    if (const auto *GB = dyn_cast<GetBoundExpr>(E)) {
      PtrVal P = evalPtr(GB->getSubExpr());
      Root = P.Root;
      if (!P.Known)
        return {};
      return GB->getBoundKind() == GetBoundExpr::BK_Upper ? P.Cnt
                                                          : Term::cst(0);
    }
    PtrVal P = evalPtr(E);
    Root = P.Root;
    return P.Known ? P.Off : Term();
  }

  Term ptrDiff(const BinaryOperator *BO) {
    const void *RA = nullptr, *RB = nullptr;
    Term A = position(BO->getLHS(), RA), B = position(BO->getRHS(), RB);
    int64_t Es = pointeeSize(BO->getLHS()->getType());
    if (!RA || RA != RB || !Es || !A.Known || !B.Known)
      return rangeTemp(BO, BO->getType());
    Term Diff = sub(A, B);
    // A constant difference has no scale to divide.
    if (!Diff.Known || (Diff.V != Zero && Diff.S % Es) || Diff.C % Es)
      return rangeTemp(BO, BO->getType());
    Diff.S = Diff.V == Zero ? 1 : Diff.S / Es;
    Diff.C /= Es;
    return Diff;
  }

  //===--- Conditions
  //------------------------------------------------------===//

  /// Records what E being Truth says.
  void assume(const Expr *E, bool Truth) {
    E = E->IgnoreParens();
    if (const auto *CE = dyn_cast<ImplicitCastExpr>(E);
        CE &&
        (CE->getCastKind() == CK_IntegralToBoolean ||
         CE->getCastKind() == CK_IntegralCast || CE->getCastKind() == CK_NoOp))
      if (CE->getSubExpr()->getType()->isIntegralOrEnumerationType() &&
          (CE->getCastKind() == CK_IntegralToBoolean ||
           CE->getType()->isBooleanType() ||
           Ctx.getIntWidth(CE->getType()) >=
               Ctx.getIntWidth(CE->getSubExpr()->getType())))
        return assume(CE->getSubExpr(), Truth);
    if (const auto *UO = dyn_cast<UnaryOperator>(E);
        UO && UO->getOpcode() == UO_LNot)
      return assume(UO->getSubExpr(), !Truth);
    // __builtin_expect returns its first argument; assert() on Darwin wraps
    // its condition in it, so without this an assert teaches nothing.
    if (const auto *CE = dyn_cast<CallExpr>(E)) {
      unsigned ID = CE->getBuiltinCallee();
      if ((ID == Builtin::BI__builtin_expect ||
           ID == Builtin::BI__builtin_expect_with_probability) &&
          CE->getNumArgs() >= 1)
        return assume(CE->getArg(0), Truth);
    }
    if (const auto *MCE = dyn_cast<CXXMemberCallExpr>(E);
        CXX && MCE && cxxMember(MCE, "empty")) {
      Term N = emptyCountOf(MCE->getImplicitObjectArgument());
      return Truth ? assertLE(N, Term::cst(0), 0)
                   : assertLE(Term::cst(1), N, 0);
    }
    if (const auto *BO = dyn_cast<BinaryOperator>(E)) {
      BinaryOperatorKind Op = BO->getOpcode();
      if (Op == BO_LAnd || Op == BO_LOr) {
        if ((Op == BO_LAnd) == Truth) {
          // ('p->i > 0 && (p->i = -5, 1)': the left side was true before.)
          if (!disturbs(BO->getRHS(), BO->getLHS()))
            assume(BO->getLHS(), Truth);
          assume(BO->getRHS(), Truth);
        }
        return;
      }
      if (Op == BO_Comma)
        return assume(BO->getRHS(), Truth);
      if (BO->isComparisonOp()) {
        if (!BO->getLHS()->getType()->isIntegralOrEnumerationType() ||
            !BO->getRHS()->getType()->isIntegralOrEnumerationType() ||
            unordered(BO))
          return;
        Term L = evalInt(BO->getLHS()), R = evalInt(BO->getRHS());
        if (!Truth)
          Op = BinaryOperator::negateComparisonOp(Op);
        for (auto [H, Other] :
             {std::pair(BO->getLHS(), R), {BO->getRHS(), L}}) {
          if (const VarDecl *VD = headOf(H);
              VD && Other.isConst() &&
              ((Op == BO_NE && Other.C == 0) || (Op == BO_EQ && Other.C != 0)))
            St->setNonTerm(VD);
          if (Op == BO_EQ && Other.isConst() && Other.C == 0)
            zeroElement(H);
        }
        switch (Op) {
        case BO_LT:
          return assertLE(L, R, -1);
        case BO_LE:
          return assertLE(L, R, 0);
        case BO_GT:
          return assertLE(R, L, -1);
        case BO_GE:
          return assertLE(R, L, 0);
        case BO_EQ:
          assertLE(L, R, 0);
          return assertLE(R, L, 0);
        case BO_NE:
          return assumeNE(L, R);
        default:
          return;
        }
      }
    }
    if (!E->getType()->isIntegralOrEnumerationType())
      return;
    if (const VarDecl *VD = headOf(E); VD && Truth)
      St->setNonTerm(VD);
    Term T = evalInt(E);
    if (Truth)
      assumeNE(T, Term::cst(0));
    else {
      assertLE(T, Term::cst(0), 0);
      assertLE(Term::cst(0), T, 0);
    }
  }
  /// p++, p += 1 or p + 1 where p's current element is not the terminator.
  bool proveTermStep(const Expr *E) {
    const Expr *P = nullptr, *K = nullptr;
    if (const auto *UO = dyn_cast<UnaryOperator>(E)) {
      if (UO->getOpcode() != UO_PostInc && UO->getOpcode() != UO_PreInc)
        return false;
      P = UO->getSubExpr();
    } else if (const auto *BO = dyn_cast<BinaryOperator>(E)) {
      if (BO->getOpcode() != BO_Add && BO->getOpcode() != BO_AddAssign)
        return false;
      bool LP = BO->getLHS()->getType()->isPointerType();
      P = LP ? BO->getLHS() : BO->getRHS();
      K = LP ? BO->getRHS() : BO->getLHS();
    }
    if (!P || (K && constant(K) != std::optional<int64_t>(1)))
      return false;
    P = P->IgnoreParenImpCasts();
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(P))
      P = OVE->getSourceExpr()->IgnoreParenImpCasts();
    const auto *DRE = dyn_cast<DeclRefExpr>(P);
    const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
    return VD && St->nonTerm(VD);
  }
  /// The local E names, through '.' fields and subscripts of arrays (not
  /// pointers): the object a store to E writes into.
  static const VarDecl *localRoot(const Expr *E) {
    while (true) {
      E = E->IgnoreParens();
      if (const auto *ME = dyn_cast<MemberExpr>(E)) {
        const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
        if (ME->isArrow() || !FD || FD->getParent()->isUnion())
          return nullptr;
        E = ME->getBase();
      } else if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(E)) {
        const Expr *B = ASE->getBase()->IgnoreParenImpCasts();
        if (!B->getType()->isArrayType())
          return nullptr;
        E = B;
      } else {
        const auto *DRE = dyn_cast<DeclRefExpr>(E);
        return DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
      }
    }
  }
  /// Locals with an array in them that becomes a pointer other than to be
  /// subscripted: memory a pointer may point into.
  llvm::DenseSet<const VarDecl *> ArrayEscaped;
  void findEscapes(const Stmt *S, const Stmt *Parent) {
    if (!S)
      return;
    if (const auto *CE = dyn_cast<ImplicitCastExpr>(S);
        CE && CE->getCastKind() == CK_ArrayToPointerDecay) {
      const auto *ASE = dyn_cast_or_null<ArraySubscriptExpr>(Parent);
      if (!ASE || ASE->getBase()->IgnoreParens() != CE)
        if (const VarDecl *VD = localRoot(CE->getSubExpr()))
          ArrayEscaped.insert(VD);
    }
    const Stmt *Self = isa<ParenExpr>(S) ? Parent : S;
    // An opaque value's source is not among its children.
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(S))
      findEscapes(OVE->getSourceExpr(), Parent);
    for (const Stmt *C : S->children())
      findEscapes(C, Self);
  }
  /// E, a byte p[i] of a local's pointer field, is 0 and i is within p's
  /// bounds: p holds a terminator (TermPaths).
  void zeroElement(const Expr *E) {
    E = E->IgnoreParens();
    while (const auto *CE = dyn_cast<ImplicitCastExpr>(E)) {
      if (CE->getCastKind() != CK_LValueToRValue &&
          (CE->getCastKind() != CK_IntegralCast ||
           Ctx.getIntWidth(CE->getType()) <
               Ctx.getIntWidth(CE->getSubExpr()->getType())))
        return;
      E = CE->getSubExpr()->IgnoreParens();
    }
    const auto *ASE = dyn_cast<ArraySubscriptExpr>(E);
    if (!ASE || Ctx.getTypeSize(ASE->getType()) != Ctx.getCharWidth())
      return;
    const Expr *Base = ASE->getBase()->IgnoreParenImpCasts();
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(Base))
      Base = OVE->getSourceExpr()->IgnoreParenImpCasts();
    const auto *ME = dyn_cast<MemberExpr>(Base);
    const VarDecl *Root = nullptr;
    std::optional<std::string> Key = ME ? pathKey(ME, Root) : std::nullopt;
    if (!Key || ME->isArrow() || !Root)
      return;
    PtrVal P = evalPtr(ASE->getBase());
    Term I = evalInt(ASE->getIdx());
    if (!P.Known || !I.Known)
      return;
    Term At = addTerms(P.Off, I);
    if (!At.Known || !proveLE(Term::cst(0), At, 0) || !proveLE(At, P.Cnt, -1))
      return;
    if (!llvm::is_contained(St->TermPaths, std::pair(*Key, Root)))
      St->TermPaths.push_back({*Key, Root});
    llvm::sort(St->TermPaths);
  }
  /// The local null-terminated pointer p when E reads its current element
  /// ('*p' or 'p[0]', converted only to a type that keeps every value).
  const VarDecl *headOf(const Expr *E) {
    E = E->IgnoreParens();
    while (const auto *CE = dyn_cast<ImplicitCastExpr>(E)) {
      if (CE->getCastKind() != CK_LValueToRValue &&
          (CE->getCastKind() != CK_IntegralCast ||
           Ctx.getIntWidth(CE->getType()) <
               Ctx.getIntWidth(CE->getSubExpr()->getType())))
        return nullptr;
      E = CE->getSubExpr()->IgnoreParens();
    }
    const Expr *Base = nullptr;
    if (const auto *UO = dyn_cast<UnaryOperator>(E);
        UO && UO->getOpcode() == UO_Deref)
      Base = UO->getSubExpr();
    else if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(E))
      if (auto C = constant(ASE->getIdx()); C && *C == 0)
        Base = ASE->getBase();
    if (!Base)
      return nullptr;
    Base = Base->IgnoreParenImpCasts();
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(Base))
      Base = OVE->getSourceExpr()->IgnoreParenImpCasts();
    const auto *DRE = dyn_cast<DeclRefExpr>(Base);
    const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
    if (!isLocal(VD))
      return nullptr;
    const auto *VTT = VD->getType()->getAs<ValueTerminatedType>();
    return VTT && VTT->getTerminatorValue(Ctx).isZero() ? VD : nullptr;
  }
  /// strlen(p) for a local null-terminated pointer p, while neither p nor
  /// any memory changes: the same calls and stores that end NonTerm end it.
  llvm::DenseMap<const VarDecl *, VarId> StrLen;
  std::optional<VarId> strLenOf(const Expr *P) {
    P = asWritten(P);
    const auto *DRE = dyn_cast<DeclRefExpr>(P);
    const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
    if (!isLocal(VD))
      return std::nullopt;
    const auto *VTT = VD->getType()->getAs<ValueTerminatedType>();
    if (!VTT || !VTT->getTerminatorValue(Ctx).isZero() ||
        pointeeSize(VD->getType()) != 1)
      return std::nullopt;
    auto [It, New] = StrLen.try_emplace(VD, 0);
    if (New) {
      It->second = newVar(Ctx.getSizeType());
      addRange(It->second, Ctx.getSizeType());
    }
    return It->second;
  }
  void dropString(const VarDecl *VD) {
    St->dropNonTerm(VD);
    llvm::erase_if(St->TermPaths,
                   [&](const auto &P) { return P.second == VD; });
    if (auto It = StrLen.find(VD); It != StrLen.end()) {
      St->kill(It->second);
      addRange(It->second, Ctx.getSizeType());
    }
    if (auto It = ArrTerm.find(VD); It != ArrTerm.end())
      St->kill(It->second);
  }
  void dropStrings() {
    St->NonTerm.clear();
    St->TermPaths.clear();
    for (auto &[VD, V] : StrLen) {
      St->kill(V);
      addRange(V, Ctx.getSizeType());
    }
    for (auto &[VD, V] : ArrTerm)
      St->kill(V);
  }
  /// A local char array snprintf wrote: it holds a terminator while this
  /// variable, snprintf's result, is at least 0 (C11 7.21.6.5: with a
  /// nonzero size, a null character ends what it writes; a negative result
  /// is an error, after which nothing is promised).
  llvm::DenseMap<const VarDecl *, VarId> ArrTerm;
  /// The local array E is, decayed.
  const VarDecl *arrayOf(const Expr *E) const {
    E = asWritten(E);
    if (const auto *CE = dyn_cast<CastExpr>(E);
        CE && CE->getCastKind() == CK_ArrayToPointerDecay)
      E = CE->getSubExpr()->IgnoreParens();
    const auto *DRE = dyn_cast<DeclRefExpr>(E);
    const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
    return VD && isLocal(VD) && Ctx.getAsConstantArrayType(VD->getType())
               ? VD
               : nullptr;
  }
  void snprintfAfter(const Stmt *S) {
    const auto *CE = dyn_cast<CallExpr>(S);
    const FunctionDecl *FD = CE ? CE->getDirectCallee() : nullptr;
    if (!FD || !FD->getIdentifier() || FD->getName() != "snprintf" ||
        CE->getNumArgs() < 3 || libcWrites(FD) != LibcWrites::Args ||
        !CE->getType()->isSpecificBuiltinType(BuiltinType::Int))
      return;
    const VarDecl *VD = arrayOf(CE->getArg(0));
    auto N = constant(CE->getArg(1));
    if (!VD || !N || *N < 1 ||
        *N > Ctx.getTypeSizeInChars(VD->getType()).getQuantity() ||
        Ctx.getTypeSize(Ctx.getAsArrayType(VD->getType())->getElementType()) !=
            Ctx.getCharWidth())
      return;
    auto [It, New] = CallResults.try_emplace(CE, 0);
    if (New)
      It->second = newVar(CE->getType());
    St->kill(It->second);
    addRange(It->second, CE->getType());
    auto [GIt, GNew] = ArrTerm.try_emplace(VD, 0);
    if (GNew)
      GIt->second = newVar(CE->getType());
    VarId G = GIt->second;
    St->kill(G);
    assertEq(G, Term::var(It->second));
  }
  /// After the CFG element E: a write to a local pointer forgets its
  /// element; a store anywhere else, or a call that may write, may write the
  /// element itself. Stores to scalar locals (and '.' fields of them) whose
  /// address is never taken cannot: a string never lies in their bytes.
  void nonTermAfter(const Stmt *S) {
    if (St->NonTerm.empty() && StrLen.empty() && ArrTerm.empty() &&
        St->TermPaths.empty())
      return;
    if (const auto *DS = dyn_cast<DeclStmt>(S)) {
      for (const Decl *Dc : DS->decls())
        if (const auto *VD = dyn_cast<VarDecl>(Dc))
          dropString(VD);
      return;
    }
    const Expr *LHS = nullptr;
    if (const auto *BO = dyn_cast<BinaryOperator>(S);
        BO && BO->isAssignmentOp())
      LHS = BO->getLHS();
    else if (const auto *UO = dyn_cast<UnaryOperator>(S);
             UO && UO->isIncrementDecrementOp())
      LHS = UO->getSubExpr();
    if (LHS) {
      const VarDecl *VD = localRoot(LHS);
      if (VD && isLocal(VD) && !ArrayEscaped.count(VD)) {
        dropString(VD);
        return;
      }
      dropStrings();
      return;
    }
    // A call (each is a CFG element of its own), unless the C library
    // function writes nothing. One that writes only through its arguments
    // leaves the local arrays no argument may point into: a pointer to a
    // type holding pointers (a FILE) never points into an array of bytes,
    // as Safe C refuses that cast.
    if (isa<GCCAsmStmt, MSAsmStmt>(S))
      return dropStrings();
    const auto *CE = dyn_cast<CallExpr>(S);
    if (!CE)
      return;
    const FunctionDecl *FD = CE->getDirectCallee();
    LibcWrites W = FD && FD->getBuiltinID() != Builtin::BI__builtin_safec_take
                       ? libcWrites(FD)
                       : LibcWrites::Unknown;
    if (W == LibcWrites::Nothing)
      return;
    bool Arrays = W == LibcWrites::Unknown;
    for (const Expr *Arg : CE->arguments()) {
      QualType T = asWritten(Arg)->getType();
      if (!T->isPointerType() && !T->isArrayType())
        continue;
      QualType Pointee = T->isPointerType()
                             ? T->getPointeeType()
                             : QualType(T->getPointeeOrArrayElementType(), 0);
      if (!Pointee.isConstQualified() && !holdsPointer(Pointee))
        Arrays = true;
    }
    llvm::DenseMap<const VarDecl *, VarId> Keep;
    if (!Arrays)
      std::swap(Keep, ArrTerm);
    dropStrings();
    if (!Arrays)
      std::swap(Keep, ArrTerm);
  }
  /// T is a complete struct with a pointer in it (directly or in a member).
  bool holdsPointer(QualType T) const {
    T = T.getCanonicalType();
    if (const auto *AT = Ctx.getAsArrayType(T))
      return holdsPointer(AT->getElementType());
    const RecordDecl *RD = T->getAsRecordDecl();
    RD = RD ? RD->getDefinition() : nullptr;
    return RD && !RD->isUnion() &&
           llvm::any_of(RD->fields(), [&](const FieldDecl *F) {
             return F->getType()->isPointerType() || holdsPointer(F->getType());
           });
  }
  void assumeNE(Term L, Term R) {
    if (!L.Known || !R.Known)
      return;
    // x + a != y + b where x - y <= b - a is known: x - y <= b - a - 1.
    if (L.V != Zero && R.V != Zero && L.S == 1 && R.S == 1 && L.V != R.V) {
      int64_t K;
      if (addOv(R.C, -L.C, K))
        return;
      if (auto C = St->get(L.V, R.V); C && *C == K)
        St->addLE(L.V, R.V, K - 1);
      if (auto C = St->get(R.V, L.V); C && *C == -K)
        St->addLE(R.V, L.V, -K - 1);
      return;
    }
    if (L.isConst())
      std::swap(L, R);
    if (!R.isConst() || L.V == Zero || L.S != 1)
      return;
    if (auto Lo = St->lb(L.V); Lo && *Lo + L.C == R.C)
      assertLE(R, L, -1);
    if (auto Hi = St->ub(L.V); Hi && *Hi + L.C == R.C)
      assertLE(L, R, -1);
  }

  /// The bounds check E (a BoundsCheckExpr condition) holds.
  bool proveCond(const Expr *E) {
    E = E->IgnoreParens();
    if (const auto *CE = dyn_cast<ImplicitCastExpr>(E);
        CE && (CE->getCastKind() == CK_IntegralToBoolean ||
               CE->getCastKind() == CK_IntegralCast))
      return proveCond(CE->getSubExpr());
    if (const auto *BO = dyn_cast<BinaryOperator>(E)) {
      if (BO->getOpcode() == BO_LAnd)
        return proveCond(BO->getLHS()) && proveCond(BO->getRHS());
      if (BO->getOpcode() == BO_LOr)
        return proveCond(BO->getLHS()) || proveCond(BO->getRHS());
      if (!BO->isRelationalOp() && BO->getOpcode() != BO_EQ)
        return false;
      Term L, R;
      if (BO->getLHS()->getType()->isPointerType()) {
        const void *RL = nullptr, *RR = nullptr;
        L = position(BO->getLHS(), RL);
        R = position(BO->getRHS(), RR);
        if (!RL || RL != RR)
          return false;
      } else {
        L = evalInt(BO->getLHS());
        R = evalInt(BO->getRHS());
      }
      switch (BO->getOpcode()) {
      case BO_LT:
        return proveLE(L, R, -1);
      case BO_LE:
        return proveLE(L, R, 0);
      case BO_GT:
        return proveLE(R, L, -1);
      case BO_GE:
        return proveLE(R, L, 0);
      case BO_EQ:
        return proveLE(L, R, 0) && proveLE(R, L, 0);
      default:
        return false;
      }
    }
    if (auto C = constant(E))
      return *C != 0;
    return false;
  }

  //===--- Transfer
  //--------------------------------------------------------===//

  void killPaths(llvm::function_ref<bool(const VarInfo &)> Pred) {
    for (auto &[K, V] : Paths)
      if (Pred(Vars[V]))
        killVar(V);
  }
  /// Kills X. A derived variable that reads X dies with it; when another
  /// variable E holds X's value ('at = t->len' before 't->len = need'), the
  /// same sum over E takes its facts first.
  void killVar(VarId X) {
    auto It = Deps.find(X);
    if (It != Deps.end() && St->Live) {
      VarId E = Zero;
      St->D.anyFrom(X, [&](VarId Y, int64_t C) {
        if (C != 0 || Y == Zero || St->get(Y, X) != 0 || dependsOn(Y, X))
          return false;
        E = Y;
        return true;
      });
      if (E != Zero) {
        auto Ds = It->second;
        for (auto [Dv, C] : Ds) {
          DerivedInfo I = DerivedOf.find(Dv)->second;
          if (I.X == I.Y)
            continue;
          VarId D2 = I.X == X ? derived(E, I.Y, I.CY) : derived(I.X, E, I.CY);
          assertLE(Term::var(D2), Term::var(Dv), 0);
          assertLE(Term::var(Dv), Term::var(D2), 0);
        }
      }
    }
    St->kill(X);
  }
  void killRooted(const VarDecl *VD) {
    killPaths([&](const VarInfo &I) { return I.Root == VD; });
  }
  /// The sizes of the scalars a store of T writes, or false if it may write
  /// any byte (a char, or something the prover does not look into). A
  /// pointer writes no integer: Safe C never lets a pointer-typed lvalue
  /// name an integer's bytes (no cast between pointers to them, no union
  /// holding a pointer), so a pointer store leaves every integer path alone.
  /// Any other store may write part of an integer of any size: a pointer to
  /// a narrower integer can be cast from a wider one's address ('(int
  /// *)&v->len'), so callers kill every size once one scalar is written.
  bool storeSizes(QualType T, llvm::SmallSet<uint64_t, 4> &Out) const {
    T = T.getCanonicalType();
    if (T->isPointerType() || T->isBlockPointerType() || T->isNullPtrType())
      return true;
    if (const auto *AT = Ctx.getAsArrayType(T))
      return storeSizes(AT->getElementType(), Out);
    if (const auto *RD = T->getAsRecordDecl()) {
      RD = RD->getDefinition();
      if (!RD)
        return false;
      for (const FieldDecl *F : RD->fields())
        if (!storeSizes(F->getType(), Out))
          return false;
      return true;
    }
    if (!T->isScalarType() || T->isIncompleteType() ||
        Ctx.getTypeSize(T) == Ctx.getCharWidth())
      return false;
    Out.insert(Ctx.getTypeSize(T));
    return true;
  }
  /// The path is in an object no fresh allocation (Fresh) can be: a local
  /// struct, or the object a parameter pointed to on entry.
  bool outsideFresh(const VarInfo &I) const {
    const VarDecl *R = I.Root;
    if (!R)
      return false;
    if (!R->getType()->isPointerType())
      return true;
    const auto *P = dyn_cast<ParmVarDecl>(R);
    return P && !Col.ParamWrites.count(P);
  }
  /// A store of type T through memory, into what the fresh local Fresh
  /// points to when that is known.
  void killStore(QualType T, const VarDecl *Fresh = nullptr) {
    llvm::SmallSet<uint64_t, 4> Sizes;
    bool Some = !InUnsafeCode && storeSizes(T, Sizes);
    killPaths([&](const VarInfo &I) {
      if (InUnsafeCode)
        return true;
      // A field of a local struct whose address is never taken (isLocal):
      // no pointer reaches its bytes.
      if (!I.Deref && I.Root && !I.Root->getType()->isPointerType())
        return false;
      if (Fresh && outsideFresh(I))
        return false;
      return !Some || I.Deref || !Sizes.empty();
    });
  }

  /// A store to the field path Key: the other paths it may alias lose their
  /// facts; the path itself gets the value stored, when that is known and
  /// does not read another path (which the store may have changed).
  void storePath(const std::string &Key, const VarDecl *Root,
                 const FieldDecl *FD, QualType Ty, Term T) {
    VarId P = pathVar(Key, Ty, Root, FD);
    // Another field of the same object is other bytes (a path never goes
    // through a union), so a store here leaves it alone.
    auto Other = [&](const VarInfo &I) {
      if (&I == &Vars[P])
        return false;
      if (InUnsafeCode)
        return true;
      if (I.Root == Root && !I.Deref)
        return false;
      return true;
    };
    llvm::SmallSet<uint64_t, 4> Sizes;
    const VarDecl *Fresh = FreshVars.count(Root) ? Root : nullptr;
    if (T.Known && T.V == P && T.S == 1 && !InUnsafeCode &&
        storeSizes(Ty, Sizes)) {
      // p->f += c: only this path keeps its facts, shifted.
      killPaths([&](const VarInfo &I) {
        return Other(I) && !(Fresh && outsideFresh(I)) &&
               (I.Deref || !Sizes.empty());
      });
      St->shift(P, T.C);
      return;
    }
    // The value stored was read before the store: held aside, it may read
    // the paths the store kills.
    T = snapshot(T, 0);
    {
      llvm::SmallSet<uint64_t, 4> Sz;
      bool Some = !InUnsafeCode && storeSizes(Ty, Sz);
      killPaths([&](const VarInfo &I) {
        return Other(I) && !(Fresh && !InUnsafeCode && outsideFresh(I)) &&
               (!Some || I.Deref || !Sz.empty());
      });
    }
    killVar(P);
    assertEq(P, T);
    addRange(P, Ty);
    dropSnapshots();
  }
  std::optional<std::string> intPath(const Expr *L, const VarDecl *&Root) {
    L = L->IgnoreParens();
    if (!isa<MemberExpr>(L) || !L->getType()->isIntegralOrEnumerationType())
      return std::nullopt;
    return pathKey(L, Root);
  }

  void assignInt(VarId X, QualType Ty, Term T) {
    if (T.Known && T.V == X && T.S == 1) {
      St->shift(X, T.C);
      return;
    }
    if (T.Known && dependsOn(T.V, X))
      T = snapshot(T, 0);
    killVar(X);
    assertEq(X, T);
    addRange(X, Ty);
    dropSnapshots();
  }

  void assignPtr(const VarDecl *VD, PtrVal P) {
    VarId GO = ghost(GhostOff, VD), GC = ghost(GhostCnt, VD);
    auto Old = St->Unit.find(VD);
    // p = p + k: shift the offset, keep the count.
    if (P.Known && Old != St->Unit.end() && P.Off.V == GO &&
        P.Off.S == Old->second && P.Off.C % Old->second == 0 && P.Cnt.V == GC &&
        P.Cnt.S == Old->second && P.Cnt.C == 0) {
      St->shift(GO, P.Off.C / Old->second);
      return;
    }
    int64_t U = 0;
    for (int64_t Cand : {pointeeSize(VD->getType()), int64_t(1)}) {
      if (Cand <= 0 || !P.Known || P.Null)
        continue;
      auto Ok = [&](Term T) {
        return T.C % Cand == 0 && (T.V == Zero || T.S == Cand);
      };
      if (Ok(P.Off) && Ok(P.Cnt)) {
        U = Cand;
        break;
      }
    }
    auto Div = [&](Term T) {
      return T.V == Zero ? Term::cst(T.C / U) : Term::var(T.V, T.C / U);
    };
    // The new offset and count may read the old ones ('p = p + n'): hold
    // them aside while the ghosts are killed.
    Term Off, Cnt;
    if (U) {
      Off = Div(P.Off);
      Cnt = Div(P.Cnt);
      unsigned I = 0;
      for (Term *T : {&Off, &Cnt})
        if (dependsOn(T->V, GO) || dependsOn(T->V, GC))
          *T = snapshot(*T, I++);
    }
    St->kill(GO);
    St->kill(GC);
    St->Unit.erase(VD);
    if (U) {
      assertEq(GO, Off);
      assertEq(GC, Cnt);
      St->Unit[VD] = U;
    }
    dropSnapshots();
  }

  const VarDecl *localDecl(const Expr *L) {
    const auto *DRE = dyn_cast<DeclRefExpr>(L->IgnoreParens());
    return DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
  }

  void transfer(const Stmt *St0) {
    const auto *E = dyn_cast<Expr>(St0);
    if (const auto *DS = dyn_cast<DeclStmt>(St0)) {
      for (const Decl *Dc : DS->decls()) {
        const auto *VD = dyn_cast<VarDecl>(Dc);
        if (!VD)
          continue;
        killRooted(VD);
        if (!isLocal(VD) && VD->getInit())
          killStore(VD->getType());
        if (CXX && cxxTracked(VD)) {
          cxxSetCount(VD, VD->getInit() ? countOf(VD->getInit()) : Term());
          continue;
        }
        // A VLA written in the declaration (not through a typedef, whose size
        // was taken earlier) holds the size it has now, at least 1 (Safe C
        // traps a size below 1).
        if (const auto *VAT = dyn_cast<VariableArrayType>(VD->getType())) {
          VarId G = ghost(GhostCnt, VD);
          St->kill(G);
          Term N = evalInt(VAT->getSizeExpr());
          if (N.Known && (N.S == 1 || N.V == Zero))
            assertEq(G, N);
          St->addLE(Zero, G, -1);
          continue;
        }
        if (auto X = intVar(VD))
          assignInt(*X, VD->getType(),
                    VD->getInit() ? evalInt(VD->getInit()) : Term());
        else if (isPtrVar(VD))
          assignPtr(VD, VD->getInit() ? evalPtr(VD->getInit()) : PtrVal());
      }
      return;
    }
    if (isa<GCCAsmStmt, MSAsmStmt>(St0))
      return killPaths([](const VarInfo &) { return true; });
    if (!E)
      return;
    if (CXX && isa<CallExpr, CXXConstructExpr>(E))
      cxxTransfer(E);
    if (const auto *CE = dyn_cast<CallExpr>(E))
      return transferCall(CE);
    if (const auto *BO = dyn_cast<BinaryOperator>(E);
        BO && BO->isAssignmentOp()) {
      const Expr *LHS = BO->getLHS()->IgnoreParens();
      const VarDecl *VD = localDecl(LHS);
      if (VD)
        killRooted(VD);
      if (auto X = VD ? intVar(VD) : std::nullopt) {
        Term T;
        if (BO->getOpcode() == BO_Assign)
          T = evalInt(BO->getRHS());
        else {
          const auto *CAO = cast<CompoundAssignOperator>(BO);
          Term L = Term::var(*X);
          // (No type: the right side had an error, already reported.)
          if (CAO->getComputationLHSType().isNull())
            ;
          else if (Ctx.hasSameUnqualifiedType(CAO->getComputationLHSType(),
                                         VD->getType()) ||
              fits(L, CAO->getComputationLHSType()))
            T = binop(BO->getOpcode(), L, evalInt(BO->getRHS()),
                      CAO->getComputationResultType(), BO);
          if (T.Known && !fits(T, VD->getType()))
            T = Term();
        }
        assignInt(*X, VD->getType(), T);
        return;
      }
      if (VD && isPtrVar(VD)) {
        PtrVal P;
        if (BO->getOpcode() == BO_Assign)
          P = evalPtr(BO->getRHS());
        else if (BO->getOpcode() == BO_AddAssign ||
                 BO->getOpcode() == BO_SubAssign) {
          P = readPtrVar(VD);
          Term I = scaleTerm(evalInt(BO->getRHS()), pointeeSize(VD->getType()));
          P.Off =
              BO->getOpcode() == BO_SubAssign ? sub(P.Off, I) : add(P.Off, I);
          P.Known = P.Known && P.Off.Known;
        }
        assignPtr(VD, P);
        return;
      }
      const VarDecl *Root = nullptr;
      if (auto Key = !VD ? intPath(LHS, Root) : std::nullopt) {
        QualType FT = LHS->getType();
        const auto *FD =
            cast<FieldDecl>(cast<MemberExpr>(LHS)->getMemberDecl());
        Term Old = Term::var(pathVar(*Key, FT, Root, FD)), T;
        if (BO->getOpcode() == BO_Assign) {
          T = evalInt(BO->getRHS());
        } else {
          const auto *CAO = cast<CompoundAssignOperator>(BO);
          if (CAO->getComputationLHSType().isNull())
            ;
          else if (Ctx.hasSameUnqualifiedType(CAO->getComputationLHSType(), FT) ||
              fits(Old, CAO->getComputationLHSType()))
            T = binop(BO->getOpcode(), Old, evalInt(BO->getRHS()),
                      CAO->getComputationResultType(), BO);
          if (T.Known && !fits(T, FT))
            T = Term();
        }
        if (!fitsBitField(T, FD))
          T = Term();
        return storePath(*Key, Root, FD, FT, T);
      }
      // 's.t = x' writes every field of s.t.
      if (const VarDecl *Whole = VD ? nullptr : partOf(LHS))
        killRooted(Whole);
      // A variable whose address is taken (or a global) is memory a
      // pointer may read ('*p' paths).
      if (!VD || !isLocal(VD))
        killStore(LHS->getType(), freshTarget(LHS));
      return;
    }
    if (const auto *UO = dyn_cast<UnaryOperator>(E);
        UO && UO->isIncrementDecrementOp()) {
      const Expr *Sub = UO->getSubExpr()->IgnoreParens();
      const VarDecl *VD = localDecl(Sub);
      int64_t K = UO->isIncrementOp() ? 1 : -1;
      if (auto X = VD ? intVar(VD) : std::nullopt) {
        Term New = addTerms(Term::var(*X), Term::cst(K));
        if (fits(New, VD->getType())) {
          St->shift(*X, K);
          if (UO->isPostfix())
            ExactIncs.insert(UO);
        } else {
          St->kill(*X);
          addRange(*X, VD->getType());
        }
        return;
      }
      if (VD && isPtrVar(VD)) {
        PtrVal P = readPtrVar(VD);
        P.Off = addTerms(P.Off, Term::cst(K * pointeeSize(VD->getType())));
        P.Known = P.Known && P.Off.Known && pointeeSize(VD->getType());
        killRooted(VD); // '*p' and 'p->i' are now the next element's
        assignPtr(VD, P);
        return;
      }
      const VarDecl *Root = nullptr;
      if (auto Key = !VD ? intPath(Sub, Root) : std::nullopt) {
        QualType FT = Sub->getType();
        const auto *FD =
            cast<FieldDecl>(cast<MemberExpr>(Sub)->getMemberDecl());
        Term New =
            addTerms(Term::var(pathVar(*Key, FT, Root, FD)), Term::cst(K));
        bool Exact = fits(New, FT) && fitsBitField(New, FD);
        if (Exact && UO->isPostfix())
          ExactIncs.insert(UO);
        return storePath(*Key, Root, FD, FT, Exact ? New : Term());
      }
      if (VD)
        killRooted(VD);
      if (!VD || !isLocal(VD))
        killStore(Sub->getType(), freshTarget(Sub));
    }
  }

  void edge(const CFGBlock *B, unsigned SuccIdx, const CFGBlock *Succ) {
    const Stmt *T = B->getTerminatorStmt();
    if (const auto *SS = dyn_cast_or_null<SwitchStmt>(T)) {
      const auto *CS = dyn_cast_or_null<CaseStmt>(Succ->getLabel());
      if (!CS || CS->getRHS() || !SS->getCond())
        return;
      // (With no case that matches, an inner switch goes on to what follows
      // it, which may be a case of an outer one.)
      const SwitchCase *Own = SS->getSwitchCaseList();
      while (Own && Own != CS)
        Own = Own->getNextSwitchCase();
      if (!Own)
        return;
      auto K = constant(CS->getLHS());
      if (!K)
        return;
      Term X = evalInt(SS->getCond());
      assertLE(X, Term::cst(*K), 0);
      assertLE(Term::cst(*K), X, 0);
      return;
    }
    if (B->succ_size() != 2)
      return;
    const Stmt *Cond = B->getTerminatorCondition(/*StripParens=*/false);
    const auto *CE = dyn_cast_or_null<Expr>(Cond);
    if (!CE)
      return;
    assume(CE, SuccIdx == 0);
    // The CFG gives `a || b` (and &&) its own block for b, whose terminator
    // is the if or loop, so its condition reads as the whole `a || b`. That
    // block is reached only when a did not decide, so its branch is b's
    // value: assuming b too lets `*p == '\r' || *p == '\n'` teach on both
    // paths what each side teaches.
    if (isa_and_nonnull<BinaryOperator>(T))
      return;
    while (const auto *BO = dyn_cast<BinaryOperator>(CE->IgnoreParens())) {
      if (!BO->isLogicalOp())
        break;
      CE = BO->getRHS();
      assume(CE, SuccIdx == 0);
    }
  }

  //===--- Obligations
  //-----------------------------------------------------===//

  /// [Off + A, Off + A + Size) lies in [0, Cnt).
  bool inBounds(const PtrVal &P, Term A, int64_t Size, Failure &F) {
    F.P = P;
    F.BoundsKnown = P.Known && !P.Null;
    if (!F.BoundsKnown)
      return false;
    Term Pos = add(P.Off, A);
    F.LowerFails = !proveLE(Term::cst(0), Pos, 0);
    F.UpperFails = !proveLE(Pos, P.Cnt, -Size);
    return !F.LowerFails && !F.UpperFails;
  }

  /// The bound a checked C++ subscript is compared with: the container's
  /// size, a static array's length, or main's argc.
  Term cxxBound(const Expr *E) {
    if (const Expr *Obj = cxxSubscriptObj(E))
      return countOf(Obj);
    const Expr *B = cast<ArraySubscriptExpr>(E)->getBase()->IgnoreParens();
    if (const auto *Decay = dyn_cast<ImplicitCastExpr>(B);
        Decay && Decay->getCastKind() == CK_ArrayToPointerDecay)
      if (const auto *AT =
              Ctx.getAsConstantArrayType(Decay->getSubExpr()->getType()))
        return Term::cst(int64_t(AT->getZExtSize()));
    if (const auto *FD = dyn_cast<FunctionDecl>(D);
        FD && FD->isMain() && FD->getNumParams() >= 2)
      if (auto X = intVar(FD->getParamDecl(0)))
        return Term::var(*X);
    return {};
  }
  static const Expr *cxxIndexOf(const Expr *E) {
    if (const auto *OCE = dyn_cast<CXXOperatorCallExpr>(E))
      return OCE->getArg(1);
    if (const auto *MCE = dyn_cast<CXXMemberCallExpr>(E))
      return MCE->getArg(0);
    return cast<ArraySubscriptExpr>(E)->getIdx();
  }
  /// The non-default arguments of a member call, or its template's constant
  /// arguments ('first<4>()').
  llvm::SmallVector<Term, 2> cxxArgs(const CXXMemberCallExpr *MCE) {
    llvm::SmallVector<Term, 2> R;
    for (const Expr *A : MCE->arguments())
      if (!isa<CXXDefaultArgExpr>(A))
        R.push_back(evalInt(A));
    if (R.empty())
      if (const TemplateArgumentList *TA =
              MCE->getMethodDecl()->getTemplateSpecializationArgs())
        for (const TemplateArgument &A : TA->asArray()) {
          if (A.getKind() == TemplateArgument::Integral &&
              A.getAsIntegral().isMaxValue())
            break; // dynamic_extent: the count is what is left
          if (A.getKind() != TemplateArgument::Integral ||
              A.getAsIntegral().getActiveBits() > 61)
            return {};
          R.push_back(Term::cst(int64_t(A.getAsIntegral().getZExtValue())));
        }
    // subspan<O>() leaves its count at dynamic_extent: no second check.
    return R;
  }

  bool proveCXX(const Obligation &O, Failure &F) {
    const Expr *E = O.E;
    switch (O.Kind) {
    case OblKind::CxxIndex: {
      Term N = cxxBound(E);
      const Expr *Idx = cxxIndexOf(E);
      Term I = evalInt(Idx);
      F.Index = Idx;
      F.BoundsKnown = N.Known;
      // The check compares the index as the parameter's type takes it (a
      // negative int is a huge size_t); the error says to check for < 0 too.
      const Expr *Src = Idx->IgnoreParenImpCasts();
      F.LowerFails = !proveLE(Term::cst(0), I, 0) ||
                     (Src->getType()->isSignedIntegerOrEnumerationType() &&
                      !proveLE(Term::cst(0), evalInt(Src), 0));
      F.UpperFails = !proveLE(I, N, -1);
      return !F.LowerFails && !F.UpperFails;
    }
    case OblKind::CxxNonEmpty: {
      Term N = emptyCountOf(
          cast<CXXMemberCallExpr>(E)->getImplicitObjectArgument());
      F.BoundsKnown = N.Known;
      return proveLE(Term::cst(1), N, 0);
    }
    case OblKind::CxxSlice: {
      const auto *MCE = cast<CXXMemberCallExpr>(E);
      Term N = countOf(MCE->getImplicitObjectArgument());
      F.BoundsKnown = N.Known;
      llvm::SmallVector<Term, 2> A = cxxArgs(MCE);
      if (A.empty() || !proveLE(A[0], N, 0))
        return false;
      if (A.size() < 2)
        return true;
      return proveLE(A[1], diffTerm(N, A[0], MCE), 0);
    }
    case OblKind::CxxIter:
    case OblKind::CxxNoSize:
    case OblKind::CxxDefault:
      return false;
    default:
      return false;
    }
  }
  /// N - X, for a proven X <= N.
  Term diffTerm(Term N, Term X, const Expr *Key) {
    return binop(BO_Sub, N, X, Ctx.getSizeType(), Key);
  }

  llvm::DenseSet<const CXXForRangeStmt *> ReportedLoops;
  void reportCXX(const Obligation &O, const Failure &F) {
    const Expr *E = O.E;
    SourceLocation Loc = E->getExprLoc();
    auto Size = [&](const Expr *Obj) {
      return text(Obj->IgnoreImpCasts()) + ".size()";
    };
    auto Unknown = [&](const Expr *Obj) {
      S.SafeCDiag(Loc, "cxx-bounds-unknown")
          << text(E) << text(Obj->IgnoreImpCasts());
      S.SafeCDiag(Loc, "cxx-bounds-note-unknown");
    };
    switch (O.Kind) {
    case OblKind::CxxIndex: {
      const Expr *Obj = cxxSubscriptObj(E);
      if (Obj && !F.BoundsKnown)
        return Unknown(Obj);
      std::string I = text(cxxIndexOf(E)->IgnoreImpCasts());
      std::string N;
      if (Obj)
        N = Size(Obj);
      else if (Term B = cxxBound(E); B.isConst())
        N = std::to_string(B.C);
      else
        N = "argc";
      std::string Cond = (F.LowerFails ? "0 <= " + I + " && " : "") + I +
                         " < " + N;
      std::string Check = "if (" +
                          (F.LowerFails ? I + " < 0 || " : std::string()) +
                          I + " >= " + N + ") return ...;";
      // 'v[v.size() - k]': the subtraction wraps on a short container.
      if (StringRef(I).starts_with(N + " - ")) {
        std::string K = I.substr(N.size() + 3);
        Cond = N + " >= " + K;
        Check = "if (" + N + " < " + K + ") return ...;";
      }
      S.SafeCDiag(Loc, "cxx-bounds-index") << Cond << text(E);
      S.SafeCDiag(Loc, "cxx-bounds-note-check") << Check;
      return;
    }
    case OblKind::CxxNonEmpty: {
      const Expr *Obj =
          cast<CXXMemberCallExpr>(E)->getImplicitObjectArgument();
      if (!F.BoundsKnown)
        return Unknown(Obj);
      std::string V = text(Obj->IgnoreImpCasts());
      S.SafeCDiag(Loc, "cxx-bounds-index") << "!" + V + ".empty()" << text(E);
      S.SafeCDiag(Loc, "cxx-bounds-note-check")
          << "if (" + V + ".empty()) return ...;";
      return;
    }
    case OblKind::CxxSlice: {
      const auto *MCE = cast<CXXMemberCallExpr>(E);
      const Expr *Obj = MCE->getImplicitObjectArgument();
      if (!F.BoundsKnown)
        return Unknown(Obj);
      std::string N = Size(Obj);
      llvm::SmallVector<std::string, 2> A;
      for (const Expr *X : MCE->arguments())
        if (!isa<CXXDefaultArgExpr>(X))
          A.push_back(text(X->IgnoreImpCasts()));
      std::string Cond, Check;
      if (A.size() == 2) {
        Cond = A[0] + " <= " + N + " && " + A[1] + " <= " + N + " - " + A[0];
        Check = "if (" + A[0] + " > " + N + " || " + A[1] + " > " + N + " - " +
                A[0] + ") return ...;";
      } else if (A.size() == 1) {
        Cond = A[0] + " <= " + N;
        Check = "if (" + A[0] + " > " + N + ") return ...;";
      } else {
        Cond = "the template arguments fit " + N;
        Check = "static_assert or an 'if' on " + N;
      }
      S.SafeCDiag(Loc, "cxx-bounds-index") << Cond << text(E);
      S.SafeCDiag(Loc, "cxx-bounds-note-check") << Check;
      return;
    }
    case OblKind::CxxNoSize: {
      const auto *OCE = dyn_cast<CXXOperatorCallExpr>(E);
      const Expr *Obj = OCE ? OCE->getArg(0)
                            : cast<CXXMemberCallExpr>(E)
                                  ->getImplicitObjectArgument();
      QualType T = Obj->getType();
      if (T->isPointerType())
        T = T->getPointeeType();
      S.SafeCDiag(Loc, "cxx-bounds-no-size") << text(E)
                                             << stdRecord(T)->getName();
      return;
    }
    case OblKind::CxxDefault:
      S.SafeCDiag(Loc, "cxx-bounds-default") << text(E);
      return;
    case OblKind::CxxIter:
      if (auto It = Col.RangeForOps.find(E); It != Col.RangeForOps.end()) {
        const CXXForRangeStmt *RF = It->second.first;
        if (!ReportedLoops.insert(RF).second)
          return;
        const Expr *R = RF->getRangeInit();
        S.SafeCDiag(R->getExprLoc(), "cxx-bounds-range-for") << text(R);
        S.SafeCDiag(R->getExprLoc(), "cxx-bounds-note-iter");
        return;
      }
      S.SafeCDiag(Loc, "cxx-bounds-iter") << text(E);
      S.SafeCDiag(Loc, "cxx-bounds-note-iter");
      return;
    default:
      return;
    }
  }

  bool prove(const Obligation &O, Failure &F) {
    const Expr *E = O.E;
    if (O.Kind != OblKind::Pre && unordered(E))
      return false; // (_Pre asks each argument: argTerm)
    switch (O.Kind) {
    case OblKind::Subscript: {
      const auto *ASE = cast<ArraySubscriptExpr>(E);
      int64_t Es = sizeOf(ASE->getType());
      F.Index = ASE->getIdx();
      if (!Es)
        return false;
      Term I = scaleTerm(evalInt(ASE->getIdx()), Es);
      PtrVal P = evalPtr(ASE->getBase());
      if (!I.Known) {
        F.P = P;
        F.BoundsKnown = P.Known;
        F.LowerFails = F.UpperFails = true;
        return false;
      }
      return inBounds(P, I, Es, F);
    }
    case OblKind::Deref:
    case OblKind::Member:
    case OblKind::ToSingle: {
      const Expr *Ptr =
          O.Kind == OblKind::Deref    ? cast<UnaryOperator>(E)->getSubExpr()
          : O.Kind == OblKind::Member ? cast<MemberExpr>(E)->getBase()
                                      : cast<CastExpr>(E)->getSubExpr();
      PtrVal P = evalPtr(Ptr);
      if (O.Kind == OblKind::ToSingle && P.Null)
        return true;
      int64_t Sz = pointeeSize(Ptr->getType());
      return inBounds(P, Term::cst(0), Sz ? Sz : 1, F);
    }
    case OblKind::ToIndexable: {
      // (Past the end a huge offset wraps to before the start.)
      PtrVal P = evalPtr(cast<CastExpr>(E)->getSubExpr());
      return P.Null || (P.Known && proveLE(Term::cst(0), P.Off, 0) &&
                        proveLE(P.Off, P.Cnt, 0));
    }
    case OblKind::IndexableArith: {
      if (const auto *UO = dyn_cast<UnaryOperator>(E))
        return UO->isIncrementOp();
      const Expr *PtrE, *IntE;
      bool Sub = false;
      if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(E)) { // '&q[i]'
        PtrE = ASE->getBase();
        IntE = ASE->getIdx();
      } else {
        const auto *BO = cast<BinaryOperator>(E);
        const bool Left = BO->getLHS()->getType()->isPointerType();
        PtrE = Left ? BO->getLHS() : BO->getRHS();
        IntE = Left ? BO->getRHS() : BO->getLHS();
        Sub = BO->getOpcode() == BO_Sub || BO->getOpcode() == BO_SubAssign;
      }
      Term I = evalInt(IntE);
      if (I.isConst() && I.C == 0)
        return true;
      if (Sub || !I.Known || !proveLE(Term::cst(0), I, 0))
        return false;
      // At most one past the end: a huge offset wraps to before the start.
      // (The step of 'q += i' is taken when its value is checked.)
      PtrVal P = evalPtr(PtrE);
      Term Off = scaleTerm(I, pointeeSize(PtrE->getType()));
      if (!isa<CompoundAssignOperator>(E))
        Off = add(P.Off, Off);
      else
        Off = P.Off;
      return P.Known && Off.Known && proveLE(Off, P.Cnt, 0);
    }
    case OblKind::BoundsCheck: {
      llvm::SaveAndRestore<bool> InCheck(Strict, true);
      return proveCond(cast<BoundsCheckExpr>(E)->getCond());
    }
    case OblKind::Ctype: {
      Term T = evalInt(cast<CallExpr>(E)->getArg(0));
      return proveLE(Term::cst(-1), T, 0) && proveLE(T, Term::cst(255), 0);
    }
    case OblKind::TermFromIndexable:
      return literalHoldsTerminator(cast<TerminatedByFromIndexableExpr>(E));
    case OblKind::Pre:
      return provePre(cast<CallExpr>(E), F);
    case OblKind::TermStep:
      return proveTermStep(E);
    case OblKind::CxxIndex:
    case OblKind::CxxNonEmpty:
    case OblKind::CxxSlice:
    case OblKind::CxxIter:
    case OblKind::CxxNoSize:
    case OblKind::CxxDefault:
      return proveCXX(O, F);
    case OblKind::FlexCount:
    case OblKind::TermAssign:
      return false;
    }
    return false;
  }

  /// A string literal, from its start, holds its terminator: its last element
  /// is 0 and nothing can write it. Covers a literal passed where the header
  /// asks for a terminated string (printf's format on glibc and musl).
  bool literalHoldsTerminator(const TerminatedByFromIndexableExpr *E) {
    if (E->getPointerToTerminator())
      return false;
    const auto *VTT = E->getType()->getAs<ValueTerminatedType>();
    if (!VTT || VTT->getTerminatorValue(Ctx) != 0)
      return false;
    const Expr *P = E->getPointer();
    while (true) {
      P = P->IgnoreParens();
      if (const auto *OVE = dyn_cast<OpaqueValueExpr>(P))
        P = OVE->getSourceExpr();
      else if (const auto *PPE = dyn_cast<BoundsSafetyPointerPromotionExpr>(P))
        P = PPE->getPointer();
      else if (const auto *CE = dyn_cast<CastExpr>(P);
               CE && (CE->getCastKind() == CK_NoOp ||
                      CE->getCastKind() == CK_BoundsSafetyPointerCast ||
                      CE->getCastKind() == CK_ArrayToPointerDecay))
        P = CE->getSubExpr();
      else
        break;
    }
    if (const auto *ME = dyn_cast<MemberExpr>(P->IgnoreParenImpCasts())) {
      const VarDecl *Root = nullptr;
      if (auto Key = pathKey(ME, Root);
          Key && !ME->isArrow() && ME->getType()->isPointerType() &&
          Ctx.getTypeSize(E->getType()->getPointeeType()) ==
              Ctx.getCharWidth() &&
          Ctx.getTypeSize(ME->getType()->getPointeeType()) ==
              Ctx.getCharWidth())
        return llvm::is_contained(St->TermPaths, std::pair(*Key, Root));
    }
    if (const VarDecl *VD = arrayOf(P))
      if (auto It = ArrTerm.find(VD); It != ArrTerm.end())
        return Ctx.getTypeSize(E->getType()->getPointeeType()) ==
                   Ctx.getCharWidth() &&
               proveLE(Term::cst(0), Term::var(It->second), 0);
    const auto *SL = dyn_cast<StringLiteral>(P);
    return SL && Ctx.hasSameUnqualifiedType(
                     SL->getType()->getAsArrayTypeUnsafe()->getElementType(),
                     E->getType()->getPointeeType());
  }

  void checkAt(const Stmt *Elt) {
    auto It = Triggers.find(Elt);
    if (It == Triggers.end())
      return;
    for (unsigned Idx : It->second) {
      const Obligation &O = Col.Obls[Idx];
      bool Proven = true;
      Failure F;
      if (St->Live) {
        State Saved = *St;
        size_t NTemps = UsedTemps.size();
        Proven = prove(O, F);
        *St = std::move(Saved);
        UsedTemps.resize(NTemps);
      }
      auto [VIt, New] = Verdict.try_emplace(O.E, Proven);
      if (!New)
        VIt->second = VIt->second && Proven;
      if (!Proven && !Failures.count(O.E))
        Failures[O.E] = F;
    }
  }

  void runBlock(const CFGBlock *B, bool Check) {
    ExactIncs.clear();
    for (const CFGElement &El : *B) {
      auto CS = El.getAs<CFGStmt>();
      if (!CS)
        continue;
      const Stmt *Elt = CS->getStmt();
      InUnsafeCode = S.isInSafeCUnsafeRegion(Elt->getBeginLoc());
      if (Check)
        checkAt(Elt);
      if (St->Live) {
        transfer(Elt);
        armDone(Elt);
        nonTermAfter(Elt);
        snprintfAfter(Elt);
      }
      dropTemps();
    }
    // The block that branches on a ?: condition forgets the last value: an
    // arm that is not a CFG element of its own leaves it unknown.
    if (const auto *CO =
            dyn_cast_or_null<ConditionalOperator>(B->getTerminatorStmt()))
      if (auto It = CondVars.find(CO); It != CondVars.end() && St->Live)
        forgetCond(CO, It->second);
  }

  void entryFacts() {
    for (const ParmVarDecl *P : getParams())
      if (auto X = intVar(P))
        addRange(*X, P->getType());
    // Every call checks that a count is not negative, unless the pointer is
    // null.
    for (const ParmVarDecl *P : getParams()) {
      const auto *CAT = P->getType()->getAs<CountAttributedType>();
      if (!CAT || CAT->isOrNull() || !CAT->getCountExpr())
        continue;
      if (auto N = P->getType()->getNullability();
          N && *N != NullabilityKind::NonNull)
        continue;
      const auto *DRE = dyn_cast<DeclRefExpr>(
          CAT->getCountExpr()->IgnoreParenImpCasts());
      const auto *N = DRE ? dyn_cast<ParmVarDecl>(DRE->getDecl()) : nullptr;
      if (auto X = N ? intVar(N) : std::nullopt)
        assertLE(Term::cst(0), Term::var(*X), 0);
    }
    // Every caller proved the _Pre.
    if (const auto *FD = dyn_cast<FunctionDecl>(D); FD && !CXX)
      assumeCond(preOf(Ctx, FD), [&](const CLeaf &L) -> Term {
        if (L.K != CLeaf::Param || L.Idx >= getParams().size())
          return {};
        auto X = intVar(getParams()[L.Idx]);
        return X ? Term::var(*X) : Term();
      });
    if (CXX)
      for (const ParmVarDecl *P : getParams())
        if (cxxTracked(P))
          cxxEntryRange(P);
  }
  ArrayRef<ParmVarDecl *> getParams() const {
    if (const auto *FD = dyn_cast<FunctionDecl>(D))
      return FD->parameters();
    if (const auto *BD = dyn_cast<BlockDecl>(D))
      return BD->parameters();
    return {};
  }

  void report(const Obligation &O, const Failure &F);
  void reportPre(const CallExpr *CE, const Failure &F);
  void record();
};

void Analyzer::run(bool OnlyPre) {
  PreOnly = OnlyPre;
  CXX = S.getLangOpts().SafeCXX && !S.getLangOpts().SafeC;
  ParentMap PM(D->getBody());
  Col.CXX = CXX;
  Col.D = D;
  Col.PM = &PM;
  Col.DefaultsDone = S.getLangOpts().getSafeCBounds() ==
                     LangOptions::SafeCBoundsMode::Proven;
  if (const auto *CD = dyn_cast<CXXConstructorDecl>(D); CD && CXX)
    for (const CXXCtorInitializer *I : CD->inits())
      Col.walk(I->getInit(), nullptr);
  Col.walk(D->getBody(), nullptr);
  findFreshVars(D->getBody());
  findArms(D->getBody());
  findEscapes(D->getBody(), nullptr);
  if (PreOnly)
    Col.Obls.clear();
  if (!CXX) {
    PreCalls PC;
    PC.TraverseStmt(D->getBody());
    for (const CallExpr *CE : PC.Calls)
      Col.Obls.push_back({CE, OblKind::Pre});
  }
  if (Col.Obls.empty())
    return;
  for (unsigned I = 0; I < Col.Obls.size(); ++I) {
    const Obligation &O = Col.Obls[I];
    const Stmt *T =
        (O.Kind == OblKind::BoundsCheck || O.Kind == OblKind::FlexCount)
            ? triggerOf(O.E)
            : O.E;
    Triggers[T].push_back(I);
  }
  if (!G) {
    record();
    return;
  }

  // Reverse post-order, so a block's forward predecessors come first.
  std::vector<const CFGBlock *> RPO;
  llvm::DenseMap<const CFGBlock *, unsigned> Index;
  {
    llvm::DenseSet<const CFGBlock *> Seen;
    llvm::SmallVector<std::pair<const CFGBlock *, unsigned>, 32> Stack;
    Stack.push_back({&G->getEntry(), 0});
    Seen.insert(&G->getEntry());
    std::vector<const CFGBlock *> Post;
    while (!Stack.empty()) {
      auto &[B, I] = Stack.back();
      if (I < B->succ_size()) {
        const CFGBlock *Succ = *(B->succ_begin() + I++);
        if (Succ && Seen.insert(Succ).second)
          Stack.push_back({Succ, 0});
        continue;
      }
      Post.push_back(B);
      Stack.pop_back();
    }
    RPO.assign(Post.rbegin(), Post.rend());
    for (unsigned I = 0; I < RPO.size(); ++I)
      Index[RPO[I]] = I;
  }

  llvm::DenseMap<const CFGBlock *, State> In;
  State Entry;
  Entry.Live = true;
  Entry.Deps = &Deps;
  St = &Entry;
  entryFacts();
  In[&G->getEntry()] = Entry;

  // Iterate to a fixed point, widening at loop heads.
  llvm::DenseMap<const CFGBlock *, unsigned> Visits;
  std::set<unsigned> Work{0};
  bool GaveUp = false;
  while (!Work.empty()) {
    unsigned BI = *Work.begin();
    Work.erase(Work.begin());
    const CFGBlock *B = RPO[BI];
    if (++Visits[B] > 40) {
      GaveUp = true;
      break;
    }
    State Cur = In[B];
    St = &Cur;
    if (Cur.Live)
      runBlock(B, /*Check=*/false);
    unsigned SI = 0;
    for (const CFGBlock::AdjacentBlock &Adj : B->succs()) {
      const CFGBlock *Succ = Adj.getReachableBlock();
      unsigned Idx = SI++;
      if (!Succ || !Index.count(Succ))
        continue;
      State Out = Cur;
      St = &Out;
      if (Out.Live)
        edge(B, Idx, Succ);
      dropTemps();
      State &Old = In[Succ];
      State New = Old;
      joinInto(New, Out);
      if (Index[Succ] <= BI)
        widen(New, Old);
      if (!(New == Old)) {
        Old = std::move(New);
        Work.insert(Index[Succ]);
      }
    }
  }

  if (!GaveUp) {
    for (const CFGBlock *B : *G) {
      State Cur = In.lookup(B);
      St = &Cur;
      runBlock(B, /*Check=*/true);
    }
  }
  record();
}

static bool isLibcDecl(const SourceManager &SM, const FunctionDecl *FD) {
  if (!FD)
    return false;
  SourceLocation L = FD->getLocation();
  if (SM.isInSystemHeader(L))
    return true;
  return llvm::sys::path::filename(SM.getFilename(SM.getSpellingLoc(L))) ==
         "safec.h";
}

void Analyzer::report(const Obligation &O, const Failure &F) {
  const Expr *E = O.E;
  SourceLocation Loc = E->getExprLoc();
  auto Note = [&](StringRef Key) { return S.SafeCDiag(Loc, Key); };
  switch (O.Kind) {
  case OblKind::CxxIndex:
  case OblKind::CxxNonEmpty:
  case OblKind::CxxSlice:
  case OblKind::CxxIter:
  case OblKind::CxxNoSize:
  case OblKind::CxxDefault:
    return reportCXX(O, F);
  case OblKind::Subscript: {
    const auto *ASE = cast<ArraySubscriptExpr>(E);
    std::string I = text(ASE->getIdx()->IgnoreImpCasts());
    std::string Base = text(ASE->getBase()->IgnoreImpCasts());
    int64_t Es = sizeOf(ASE->getType());
    const PtrVal &P = F.P;
    if (F.BoundsKnown && !P.CountText.empty() && P.CountElem == Es &&
        P.CountOff == 0 && P.Off.isConst() && P.Off.C == 0) {
      const std::string &N = P.CountText;
      bool Num = llvm::all_of(N, llvm::isDigit);
      std::string Cond, Check;
      if (F.LowerFails && F.UpperFails) {
        Cond = "0 <= " + I + " && " + I + " < " + N;
        Check = "if (" + I + " < 0 || " + I + " >= " + N + ") return -1;";
      } else if (F.LowerFails) {
        Cond = I + " >= 0";
        Check = "if (" + I + " < 0) return -1;";
      } else {
        Cond = I + " < " + N;
        Check = "if (" + I + " >= " + N + ") return -1;";
      }
      S.SafeCDiag(Loc, "bounds-subscript")
          << Cond << text(ASE)
          << (" ('" + Base + "' holds " + (Num ? N : "'" + N + "'") +
              (N == "1" ? " element)" : " elements)"));
      const Expr *Idx = ASE->getIdx()->IgnoreParenImpCasts();
      const auto *DRE = dyn_cast<DeclRefExpr>(Idx);
      if (DRE && isa<ParmVarDecl>(DRE->getDecl())) {
        // A _Pre can state it when the count is a constant or a parameter.
        const auto *FD = dyn_cast<FunctionDecl>(D);
        if (FD && !FD->isMain() &&
            (Num || llvm::any_of(getParams(), [&](const ParmVarDecl *P) {
               return P->getIdentifier() && P->getName() == N;
             })))
          Note("bounds-note-param-pre") << I << Check << Cond;
        else
          Note("bounds-note-param") << I << Check << Base;
        return;
      }
      Note("bounds-note-check") << Check;
      return;
    }
    S.SafeCDiag(Loc, "bounds-subscript-unknown")
        << text(ASE) << Base << (F.BoundsKnown ? 1 : 0);
    Note(F.BoundsKnown ? "bounds-note-offset" : "bounds-note-unknown");
    return;
  }
  case OblKind::Deref:
  case OblKind::Member:
  case OblKind::ToSingle: {
    const Expr *Ptr =
        O.Kind == OblKind::Deref    ? cast<UnaryOperator>(E)->getSubExpr()
        : O.Kind == OblKind::Member ? cast<MemberExpr>(E)->getBase()
                                    : cast<CastExpr>(E)->getSubExpr();
    StringRef Key = O.Kind == OblKind::Deref    ? "bounds-deref"
                    : O.Kind == OblKind::Member ? "bounds-member"
                                                : "bounds-single";
    if (O.Kind == OblKind::ToSingle)
      Loc = Ptr->getExprLoc();
    S.SafeCDiag(Loc, Key) << text(O.Kind == OblKind::ToSingle ? Ptr : E)
                          << text(Ptr->IgnoreImpCasts())
                          << (F.BoundsKnown ? 1 : 0);
    Note(F.BoundsKnown ? "bounds-note-offset" : "bounds-note-unknown");
    return;
  }
  case OblKind::ToIndexable:
  case OblKind::IndexableArith:
    S.SafeCDiag(Loc, "bounds-indexable") << text(E);
    return;
  case OblKind::BoundsCheck: {
    const Stmt *Guard = triggerOf(E);
    if (const auto *CE = dyn_cast<CallExpr>(Guard)) {
      const FunctionDecl *FD = CE->getDirectCallee();
      Loc = CE->getExprLoc();
      S.SafeCDiag(Loc, "bounds-call")
          << (isLibcDecl(Ctx.getSourceManager(), FD) ? 1 : 0)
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
  case OblKind::Ctype: {
    const auto *CE = cast<CallExpr>(E);
    std::string Arg = text(CE->getArg(0)->IgnoreImpCasts());
    S.SafeCDiag(Loc, "bounds-ctype") << CE->getDirectCallee()->getName();
    Note("bounds-note-ctype") << Arg;
    return;
  }
  case OblKind::FlexCount:
    if (const auto *GE = dyn_cast<Expr>(triggerOf(E)))
      Loc = GE->getExprLoc();
    S.SafeCDiag(Loc, "bounds-flex");
    return;
  case OblKind::TermStep:
    S.SafeCDiag(Loc, "bounds-term-step") << text(E);
    return;
  case OblKind::TermAssign:
    S.SafeCDiag(Loc, "bounds-term-assign") << text(E);
    return;
  case OblKind::TermFromIndexable:
    S.SafeCDiag(Loc, "bounds-term-from");
    return;
  case OblKind::Pre:
    return reportPre(cast<CallExpr>(E), F);
  }
}

/// The comparison that failed, with the arguments for the parameters.
void Analyzer::reportPre(const CallExpr *CE, const Failure &F) {
  const FunctionDecl *FD = CE->getDirectCallee();
  CCond C = preOf(Ctx, FD);
  if (F.Cmp >= C.size())
    return;
  auto Simple = [](StringRef T) {
    return T.find_first_of(" +*/%<>=!&|^?:,") == StringRef::npos ||
           (T.contains("->") && !T.contains(' '));
  };
  std::function<std::string(const Expr *, bool)> Go = [&](const Expr *E,
                                                          bool Negate) {
    E = E->IgnoreParenImpCasts();
    if (const auto *BO = dyn_cast<BinaryOperator>(E)) {
      BinaryOperatorKind Op = BO->getOpcode();
      if (Negate)
        Op = BinaryOperator::negateComparisonOp(Op);
      return Go(BO->getLHS(), false) + " " +
             BinaryOperator::getOpcodeStr(Op).str() + " " +
             Go(BO->getRHS(), false);
    }
    if (const auto *DRE = dyn_cast<DeclRefExpr>(E))
      if (const auto *P = dyn_cast<ParmVarDecl>(DRE->getDecl());
          P && P->getFunctionScopeIndex() < CE->getNumArgs()) {
        std::string T =
            text(CE->getArg(P->getFunctionScopeIndex())->IgnoreImpCasts());
        return Simple(T) ? T : "(" + T + ")";
      }
    return text(E);
  };
  const BinaryOperator *Src = C[F.Cmp].Src;
  S.SafeCDiag(CE->getExprLoc(), "pre-unproven") << Go(Src, false) << FD;
  S.SafeCDiag(Src->getExprLoc(), "pre-note");
  // With arithmetic in it, the comparison as an 'if' could wrap.
  if (isa<DeclRefExpr, IntegerLiteral>(Src->getLHS()->IgnoreParenImpCasts()) &&
      isa<DeclRefExpr, IntegerLiteral>(Src->getRHS()->IgnoreParenImpCasts()))
    S.SafeCDiag(CE->getExprLoc(), "bounds-note-check")
        << ("if (" + Go(Src, true) + ") return -1;");
}

void Analyzer::record() {
  const SourceManager &SM = Ctx.getSourceManager();
  llvm::DenseSet<const Expr *> Done;
  for (unsigned I = 0; I < Col.Obls.size(); ++I) {
    const Obligation &O = Col.Obls[I];
    if (!Done.insert(O.E).second)
      continue;
    auto It = Verdict.find(O.E);
    // CodeGen makes no check for a _Pre: a call that does not prove it is an
    // error, and in __unsafe code the caller answers for it.
    if (O.Kind == OblKind::Pre) {
      if ((It == Verdict.end() || !It->second) &&
          !SM.isInSystemHeader(O.E->getExprLoc()))
        reportPre(cast<CallExpr>(O.E), Failures.lookup(O.E));
      continue;
    }
    if (It != Verdict.end() && It->second) {
      if (!SafeCBoundsDropProofs)
        Ctx.SafeCBoundsVerdicts[O.E] = ASTContext::SafeCBoundsVerdict::Proven;
      continue;
    }
    // Unproven: an error, or in __unsafe code (where the error is not shown)
    // a run-time check.
    Ctx.SafeCBoundsVerdicts[O.E] = ASTContext::SafeCBoundsVerdict::Runtime;
    if (SM.isInSystemHeader(O.E->getExprLoc()))
      continue;
    report(O, Failures.lookup(O.E));
  }
}

} // namespace

void clang::checkSafeCStaticBounds(Sema &S, const Decl *D,
                                   AnalysisDeclContext &AC) {
  if (!D->getBody())
    return;
  // Without a CFG nothing is proven: every obligation is reported.
  // A graph of its own, which keeps two paths the one for warnings drops: past
  // a switch that covers its enum (an enum may hold any value of its type), and
  // past 'd < 10 || d > 5' (d may be a NaN, or change between the two reads).
  CFG::BuildOptions BO = AC.getCFGBuildOptions();
  BO.AssumeReachableDefaultInSwitchStatements = true;
  BO.PruneIncorrectLogic = false;
  BO.Observer = nullptr;
  BO.forcedBlkExprs = nullptr;
  std::unique_ptr<CFG> G = CFG::buildCFG(D, D->getBody(), &S.Context, BO);
  Analyzer(S, D, G.get()).run(/*OnlyPre=*/S.getLangOpts().SafeC &&
                              !safec::boundsProven(D));
}

void clang::checkSafeCXXDefaultBounds(Sema &S, const Expr *E) {
  if (S.getLangOpts().getSafeCBounds() != LangOptions::SafeCBoundsMode::Proven ||
      E->isInstantiationDependent())
    return;
  Analyzer(S, S.Context.getTranslationUnitDecl(), nullptr).runDefault(E);
}

bool clang::safeCCallsPre(const Decl *D) {
  PreCalls PC;
  if (D->getBody())
    PC.TraverseStmt(D->getBody());
  return !PC.Calls.empty();
}
