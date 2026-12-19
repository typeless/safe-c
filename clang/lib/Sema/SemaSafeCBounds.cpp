//===--- SemaSafeCBounds.cpp - Safe C static bounds -----------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// Safe C static bounds (safe-c-notes/static-bounds.md). Every expression at
// which CodeGen would emit a bounds check is an obligation. A flow-sensitive
// analysis over the CFG proves it from facts of the form 'x - y <= c' between
// integer variables (and ghost variables for the offset and count of local
// pointers), or reports it with the check to write. CodeGen emits no check for
// a proven obligation, keeps it for one in __unsafe code or a system header,
// and treats any other as a compiler bug.
//
// Values are mathematical integers. Arithmetic, signed or unsigned, is exact
// only where the facts show it does not wrap (Safe C compiles with -fwrapv).
// Pointer offsets and counts are in bytes from the pointer's lower bound.
//
//===----------------------------------------------------------------------===//

#include "SemaSafeCBounds.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Attr.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/ParentMap.h"
#include "clang/AST/SafeCTypes.h"
#include "clang/AST/StmtVisitor.h"
#include "clang/Analysis/Analyses/Dominators.h"
#include "clang/Analysis/Analyses/LiveVariables.h"
#include "clang/Analysis/Analyses/PostOrderCFGView.h"
#include "clang/Analysis/AnalysisDeclContext.h"
#include "clang/Analysis/CFG.h"
#include "clang/Basic/Builtins.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Lex/Lexer.h"
#include "clang/Lex/Preprocessor.h"
#include "clang/Sema/Sema.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/MapVector.h"
#include "llvm/ADT/ScopeExit.h"
#include "llvm/ADT/SmallSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/SaveAndRestore.h"
#include "llvm/Support/raw_ostream.h"
#include <functional>
#include <limits>
#include <map>
#include <optional>
#include <set>

using namespace clang;

// Forces the CodeGen backstop in tests: proofs are made but not recorded.
static llvm::cl::opt<bool> SafeCBoundsDropProofs(
    "safe-c-bounds-drop-proofs", llvm::cl::Hidden, llvm::cl::init(false),
    llvm::cl::desc("Safe C: do not record proven bounds obligations (tests "
                   "the CodeGen backstop)"));

static llvm::cl::opt<bool> SafeCBoundsCensus(
    "safe-c-bounds-census", llvm::cl::Hidden, llvm::cl::init(false),
    llvm::cl::desc("Safe C: print where each unproven access loses a fact "
                   "the code checks (safe-c-notes/dependence-census.md)"));

namespace {

using VarId = unsigned;
constexpr VarId Zero = 0;
// Facts beyond this magnitude are dropped, so sums of two never overflow.
constexpr int64_t Big = int64_t(1) << 61;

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
  return __builtin_add_overflow(A, B, &R) || R > Big || R < -Big;
}
static bool mulOv(int64_t A, int64_t B, int64_t &R) {
  return __builtin_mul_overflow(A, B, &R) || R > Big || R < -Big;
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

using Bounds = llvm::DenseMap<uint64_t, int64_t>;
static uint64_t boundKey(VarId X, VarId Y) { return (uint64_t(X) << 32) | Y; }
static std::optional<int64_t> boundOf(const Bounds &M, VarId X, VarId Y) {
  if (X == Y)
    return 0;
  auto It = M.find(boundKey(X, Y));
  if (It == M.end())
    return std::nullopt;
  return It->second;
}
/// Adds x - y <= c to the closed set M and closes it again; false if M
/// becomes contradictory.
static bool addBound(Bounds &M, VarId X, VarId Y, int64_t C) {
  if (X == Y)
    return C >= 0;
  if (auto Old = boundOf(M, X, Y); Old && *Old <= C)
    return true;
  llvm::SmallVector<std::pair<VarId, int64_t>, 8> In{{X, 0}}, Out{{Y, 0}};
  for (auto &[K, V] : M) {
    if (VarId(K & 0xffffffff) == X)
      In.push_back({VarId(K >> 32), V});
    if (VarId(K >> 32) == Y)
      Out.push_back({VarId(K & 0xffffffff), V});
  }
  for (auto [U, A] : In)
    for (auto [W, B] : Out) {
      int64_t T, R;
      if (addOv(A, C, T) || addOv(T, B, R))
        continue;
      if (U == W) {
        if (R < 0)
          return false;
        continue;
      }
      auto [It, New] = M.try_emplace(boundKey(U, W), R);
      if (!New)
        It->second = std::min(It->second, R);
    }
  return true;
}
static bool closeBounds(Bounds &M) {
  Bounds Old = std::move(M);
  M.clear();
  for (auto &[K, V] : Old)
    if (!addBound(M, VarId(K >> 32), VarId(K & 0xffffffff), V))
      return false;
  return true;
}
static void eraseVar(Bounds &M, VarId X) {
  llvm::SmallVector<uint64_t, 8> Del;
  for (auto &[K, V] : M)
    if (VarId(K >> 32) == X || VarId(K & 0xffffffff) == X)
      Del.push_back(K);
  for (uint64_t K : Del)
    M.erase(K);
}
/// x becomes x + k in M; a bound that would overflow is dropped.
static void shiftVar(Bounds &M, VarId X, int64_t K) {
  llvm::SmallVector<std::pair<uint64_t, int64_t>, 8> New;
  llvm::SmallVector<uint64_t, 8> Del;
  for (auto &[Key, V] : M) {
    VarId A = VarId(Key >> 32), B = VarId(Key & 0xffffffff);
    int64_t R = V;
    if ((A == X && addOv(V, K, R)) || (B == X && addOv(V, -K, R))) {
      Del.push_back(Key);
      continue;
    }
    if (A == X || B == X)
      New.push_back({Key, R});
  }
  for (uint64_t Key : Del)
    M.erase(Key);
  for (auto [Key, R] : New)
    M[Key] = R;
}

/// A closed set of difference constraints: D[(x, y)] = c means x - y <= c.
struct State {
  bool Live = false;
  llvm::DenseMap<uint64_t, int64_t> D;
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
  /// Null-terminated pointers whose current element is known not to be the
  /// terminator, so one step forward stays within the string: a local (an
  /// empty path) or a pointer field of a path through a local pointer
  /// (pathKey), with the local. Sorted.
  llvm::SmallVector<std::pair<std::string, const VarDecl *>, 2> NonTerm;
  bool nonTerm(const std::pair<std::string, const VarDecl *> &P) const {
    return llvm::is_contained(NonTerm, P);
  }
  void setNonTerm(std::pair<std::string, const VarDecl *> P) {
    if (!nonTerm(P))
      NonTerm.insert(llvm::lower_bound(NonTerm, P), std::move(P));
  }
  void dropNonTerm(const VarDecl *VD) {
    llvm::erase_if(NonTerm, [&](const auto &P) { return P.second == VD; });
  }
  void keepNonTermOf(const State &O) {
    llvm::erase_if(NonTerm, [&](const auto &P) { return !O.nonTerm(P); });
    llvm::erase_if(TermPaths, [&](const auto &P) {
      return !llvm::is_contained(O.TermPaths, P);
    });
  }
  /// Pointer fields of locals (by path key, with the local) a branch showed
  /// hold a terminator within their bounds ('s.p[s.len - 1] == 0').
  llvm::SmallVector<std::pair<std::string, const VarDecl *>, 1> TermPaths;
  /// What a local pointer may point into: locals of this function (arrays,
  /// and restrict parameters), and Outside, memory that is not a local of
  /// this function. A pointer with no entry may point anywhere.
  struct ObjSet {
    llvm::SmallVector<const VarDecl *, 2> Locals;
    bool Outside = false;
    bool operator==(const ObjSet &O) const {
      return Outside == O.Outside && Locals == O.Locals;
    }
    bool operator!=(const ObjSet &O) const { return !(*this == O); }
    void add(const VarDecl *VD) {
      if (!llvm::is_contained(Locals, VD))
        Locals.insert(llvm::lower_bound(Locals, VD), VD);
    }
    void addAll(const ObjSet &O) {
      for (const VarDecl *VD : O.Locals)
        add(VD);
      Outside |= O.Outside;
    }
  };
  llvm::DenseMap<const VarDecl *, ObjSet> Objs;
  /// Locals whose address was stored in memory, so Outside may reach them.
  /// Sorted; null stands for every local.
  llvm::SmallVector<const VarDecl *, 2> Escaped;
  void escape(const VarDecl *VD) {
    if (!llvm::is_contained(Escaped, VD))
      Escaped.insert(llvm::lower_bound(Escaped, VD), VD);
  }
  bool escaped(const VarDecl *VD) const {
    return llvm::is_contained(Escaped, nullptr) ||
           llvm::is_contained(Escaped, VD);
  }

  static uint64_t key(VarId X, VarId Y) { return boundKey(X, Y); }
  static VarId fst(uint64_t K) { return VarId(K >> 32); }
  static VarId snd(uint64_t K) { return VarId(K & 0xffffffff); }

  std::optional<int64_t> get(VarId X, VarId Y) const {
    return boundOf(D, X, Y);
  }

  /// For each flag (Analyzer::Flags, in order): what holds where the flag is
  /// not 0. Each step on D repeats on every Bounded Guard, so each stays
  /// true.
  struct Guard {
    enum Kind {
      /// No state this one covers has the flag not 0.
      None,
      /// The bounds D hold where the flag is not 0.
      Bounded,
      /// Nothing is known: the flag is dead here, and a write sets it again
      /// before a read.
      Unknown,
    };
    VarId Flag;
    Kind K = Bounded;
    Bounds D;
    bool operator==(const Guard &O) const {
      return Flag == O.Flag && K == O.K && (K != Bounded || D == O.D);
    }
    void set(Kind To) {
      K = To;
      D.clear();
    }
    void add(VarId X, VarId Y, int64_t C) {
      if (K != Bounded)
        return;
      if (!addBound(D, X, Y, C) ||
          (boundOf(D, Flag, Zero) == 0 && boundOf(D, Zero, Flag) == 0))
        set(None);
    }
  };
  llvm::SmallVector<Guard, 2> Guards;
  /// The most Bounded Guards a State keeps after a join: each step on D
  /// repeats on each one. Past it, the Guards of the flags last in
  /// Analyzer::Flags become Unknown.
  static constexpr unsigned MaxBoundedGuards = 8;
  void limitGuards() {
    unsigned N = 0;
    for (Guard &G : Guards)
      if (G.K == Guard::Bounded && ++N > MaxBoundedGuards)
        G.set(Guard::Unknown);
  }
  Guard *guardOf(VarId F) {
    for (Guard &G : Guards)
      if (G.Flag == F)
        return &G;
    return nullptr;
  }

  /// Adds x - y <= c and closes the set again.
  void addLE(VarId X, VarId Y, int64_t C) {
    if (!Live || C > Big || C < -Big)
      return;
    if (!addBound(D, X, Y, C)) {
      Live = false;
      return;
    }
    for (Guard &G : Guards)
      G.add(X, Y, C);
  }
  void close() {
    if (Live && !closeBounds(D))
      Live = false;
    for (Guard &G : Guards)
      if (G.K == Guard::Bounded && !closeBounds(G.D))
        G.set(Guard::None);
  }
  /// A change of flag X leaves its Guard as D; Analyzer::runBlock then sets
  /// it for a write of a pure truth value.
  void resetGuard(VarId X) {
    if (Guard *G = guardOf(X)) {
      G->K = Guard::Bounded;
      G->D = D;
    }
  }
  void kill(VarId X) {
    eraseVar(D, X);
    for (Guard &G : Guards)
      eraseVar(G.D, X);
    resetGuard(X);
    if (Deps)
      if (auto It = Deps->find(X); It != Deps->end())
        for (auto [Dv, C] : It->second)
          kill(Dv);
  }
  /// x becomes x + k.
  void shift(VarId X, int64_t K) {
    shiftVar(D, X, K);
    for (Guard &G : Guards)
      shiftVar(G.D, X, K);
    resetGuard(X);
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
           TermPaths == O.TermPaths && Objs == O.Objs &&
           Escaped == O.Escaped && Guards == O.Guards;
  }
};

/// Joins B into A (A becomes the weaker of the two).
static void joinInto(State &A, const State &B) {
  if (!B.Live)
    return;
  if (!A.Live) {
    A = B;
    A.limitGuards();
    return;
  }
  llvm::SmallVector<uint64_t, 8> Del;
  for (auto &[K, V] : A.D) {
    auto It = B.D.find(K);
    if (It == B.D.end())
      Del.push_back(K);
    else
      V = std::max(V, It->second);
  }
  for (uint64_t K : Del)
    A.D.erase(K);
  llvm::SmallVector<const VarDecl *, 4> DelU;
  for (auto &[VD, U] : A.Unit) {
    auto It = B.Unit.find(VD);
    if (It == B.Unit.end() || It->second != U)
      DelU.push_back(VD);
  }
  for (const VarDecl *VD : DelU)
    A.Unit.erase(VD);
  llvm::SmallVector<const VarDecl *, 4> DelO;
  for (auto &[VD, O] : A.Objs) {
    auto It = B.Objs.find(VD);
    if (It == B.Objs.end())
      DelO.push_back(VD);
    else
      O.addAll(It->second);
  }
  for (const VarDecl *VD : DelO)
    A.Objs.erase(VD);
  for (const VarDecl *VD : B.Escaped)
    A.escape(VD);
  A.keepNonTermOf(B);
  for (unsigned I = 0; I < A.Guards.size(); ++I) {
    State::Guard &GA = A.Guards[I];
    const State::Guard &GB = B.Guards[I];
    if (GB.K == State::Guard::None || GA.K == State::Guard::Unknown)
      continue;
    if (GA.K == State::Guard::None || GB.K == State::Guard::Unknown) {
      GA = GB;
      continue;
    }
    llvm::SmallVector<uint64_t, 8> DelG;
    for (auto &[K, V] : GA.D) {
      auto It = GB.D.find(K);
      if (It == GB.D.end())
        DelG.push_back(K);
      else
        V = std::max(V, It->second);
    }
    for (uint64_t K : DelG)
      GA.D.erase(K);
  }
  A.limitGuards();
}

using Thresholds = llvm::DenseMap<uint64_t, llvm::SmallVector<int64_t, 4>>;

/// Keeps only what Old already said and New still says, unweakened: the facts
/// at a loop head are the ones the back edge preserves. A weakened bound
/// rises to the next bound a branch condition states for the same pair
/// instead, if there is one.
static void widenBounds(Bounds &New, const Bounds &Old,
                        const Thresholds &Cands) {
  llvm::SmallVector<uint64_t, 8> Del;
  for (auto &[K, V] : New) {
    auto It = Old.find(K);
    if (It != Old.end() && V <= It->second)
      continue;
    std::optional<int64_t> Next;
    if (auto C = Cands.find(K); C != Cands.end())
      for (int64_t T : C->second)
        if (T >= V && (!Next || T < *Next))
          Next = T;
    if (Next)
      V = *Next;
    else
      Del.push_back(K);
  }
  for (uint64_t K : Del)
    New.erase(K);
}
static void widen(State &New, const State &Old, const Thresholds &Cands) {
  if (!Old.Live || !New.Live)
    return;
  widenBounds(New.D, Old.D, Cands);
  New.keepNonTermOf(Old);
  for (unsigned I = 0; I < New.Guards.size(); ++I)
    if (New.Guards[I].K == State::Guard::Bounded &&
        Old.Guards[I].K == State::Guard::Bounded)
      widenBounds(New.Guards[I].D, Old.Guards[I].D, Cands);
}

//===--- Contracts
//----------------------------------------------------------===//
//
// A contract condition is comparisons joined by '&&'. Each comparison is read
// over mathematical integers (no wrap-around: 'off + 4 <= n' means it with
// off and n as plain numbers) into atoms 'X - Y <= C' or 'X - Y != C', each X
// and Y a parameter, 'return', a field or nothing (0). A caller proves exactly
// these atoms and the callee assumes exactly them.

/// The same local, or the same path of fields from one.
static bool sameLValue(const Expr *A, const Expr *B) {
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

struct CLeaf {
  enum Kind : uint8_t { None, Param, Field, Result, Each, Local } K = None;
  unsigned Idx = 0;
  const FieldDecl *FD = nullptr;
  /// A loop _Invariant's operand: a local, a parameter, or a field of one.
  const Expr *LV = nullptr;
  bool operator==(const CLeaf &O) const {
    return K == O.K && Idx == O.Idx && FD == O.FD && sameLValue(LV, O.LV);
  }
};

/// X - Y <= C, or X - Y != C.
struct CAtom {
  CLeaf X, Y;
  int64_t C = 0;
  bool NE = false;
  bool operator==(const CAtom &O) const {
    return X == O.X && Y == O.Y && C == O.C && NE == O.NE;
  }
  bool uses(const CLeaf &L) const { return X == L || Y == L; }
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

/// The parameters and result a contract on D names: D's own if D is a
/// function, else those of the function D's type points to as written.
struct Proto {
  llvm::ArrayRef<ParmVarDecl *> Params;
  llvm::ArrayRef<QualType> ParamTypes;
  QualType Ret;
};

/// Where a contract is written: a declaration, or a function type that holds
/// one.
using ContractOwner = llvm::PointerUnion<const Decl *, const FunctionProtoType *>;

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

enum class CErr {
  None,
  Form,     // not allowed in a condition
  Shape,    // more than two values, or one twice
  Type,     // not an integer
  BitField, // an invariant's field that is a bit-field
  Volatile, // ... volatile or atomic
  Foreign,  // a field of another struct, a parameter of another function
  Big,      // a constant beyond what facts hold
  Unused,   // a comparison with no parameter, 'return' or field
  Flexible,
  EachNotConst,
};

class CondReader {
  const ASTContext &Ctx;
  SafeCContractKind K;
  ContractOwner Owner;

public:
  const Expr *Bad = nullptr;
  CErr Err = CErr::None;
  llvm::SmallVector<CLeaf, 1> Terminated, TerminatedIfNonZero;
  bool Guarded = false;
  bool HasWrites = false;
  llvm::SmallVector<unsigned, 2> Writes, WritesZero;
  CondReader(const ASTContext &Ctx, SafeCContractKind K, ContractOwner Owner)
      : Ctx(Ctx), K(K), Owner(Owner) {}

  bool read(const Expr *E, CCond &Out) {
    E = E->IgnoreParenImpCasts();
    const auto *BO = dyn_cast<BinaryOperator>(E);
    if (BO && BO->getOpcode() == BO_LAnd)
      return read(BO->getLHS(), Out) && read(BO->getRHS(), Out);
    if (BO && BO->getOpcode() == BO_LOr)
      return readIfNonZero(BO, Out);
    if (Guarded && !isTerminatedCall(E))
      return fail(E, CErr::Form);
    if (const auto *CE = dyn_cast<CallExpr>(E);
        CE && (CE->getBuiltinCallee() == Builtin::BI__builtin_safec_writes ||
               CE->getBuiltinCallee() ==
                   Builtin::BI__builtin_safec_writes_zero))
      return readWrites(CE);
    if (const auto *CE = dyn_cast<CallExpr>(E);
        CE && CE->getBuiltinCallee() == Builtin::BI__builtin_safec_terminated)
      return readTerminated(CE);
    if (!BO || !BO->isComparisonOp())
      return fail(E, CErr::Form);
    // A = LHS - RHS.
    Lin A;
    int64_t KA = 0;
    EachUses.clear();
    if (!lin(BO->getLHS(), 1, A, KA) || !lin(BO->getRHS(), -1, A, KA))
      return false;
    if (A.empty())
      return fail(BO, CErr::Unused);
    CCmp C;
    C.Src = BO;
    // Sign * A <= Bound.
    auto Make = [&](int64_t Sign, int64_t Bound, bool NE) {
      llvm::SmallVector<std::pair<CLeaf, int64_t>, 4> Sum;
      for (auto &[L, Co] : A) {
        auto It = llvm::find_if(Sum, [&](auto &P) { return P.first == L; });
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
        return fail(BO, CErr::Unused);
      if (At.X.K != CLeaf::None && At.Y.K != CLeaf::None)
        for (const CLeaf &Each : {At.X, At.Y})
          if (Each.K == CLeaf::Each)
            return fail(llvm::find_if(EachUses,
                                      [&](auto &U) { return U.first == Each; })
                            ->second,
                        CErr::EachNotConst);
      if (addOv(Bound, -Sign * KA, At.C))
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
      Out.push_back(std::move(C));
    return Ok;
  }

  static bool isTerminatedCall(const Expr *E) {
    const auto *CE = dyn_cast<CallExpr>(E->IgnoreParenImpCasts());
    return CE &&
           CE->getBuiltinCallee() == Builtin::BI__builtin_safec_terminated;
  }
  bool readIfNonZero(const BinaryOperator *BO, CCond &Out) {
    const auto *Eq = dyn_cast<BinaryOperator>(BO->getLHS()->IgnoreParenImpCasts());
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
      auto L = name(Arg);
      if (!L)
        return false;
      if (L->K != CLeaf::Param)
        return fail(Arg, CErr::Form);
      (Zero ? WritesZero : Writes).push_back(L->Idx);
    }
    HasWrites = true;
    return true;
  }
  bool readTerminated(const CallExpr *CE) {
    auto P = protoOf(Owner);
    if (K == SafeCContractKind::Invariant || !P || CE->getNumArgs() != 1 ||
        (K == SafeCContractKind::Post && P->Ret->isVoidType()))
      return fail(CE, CErr::Form);
    auto L = name(CE->getArg(0));
    if (!L)
      return false;
    if (L->K != CLeaf::Param && L->K != CLeaf::Result)
      return fail(CE, CErr::Form);
    QualType T = L->K == CLeaf::Result ? P->Ret : P->ParamTypes[L->Idx];
    if (!T->isPointerType() || T->getPointeeType()->isIncompleteType() ||
        Ctx.getTypeSizeInChars(T->getPointeeType()).getQuantity() != 1)
      return fail(CE, CErr::Form);
    (Guarded ? TerminatedIfNonZero : Terminated).push_back(*L);
    return true;
  }

  std::optional<CLeaf> leaf(const Expr *E) {
    auto L = name(E);
    if (!L || L->K == CLeaf::Result || L->K == CLeaf::Each ||
        L->K == CLeaf::Local)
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
    const auto *DRE = dyn_cast<DeclRefExpr>(E->IgnoreParenImpCasts());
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
  using Lin = llvm::SmallVector<std::pair<CLeaf, int64_t>, 4>;
  llvm::SmallVector<std::pair<CLeaf, const Expr *>, 2> EachUses;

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
        return fail(E, CErr::Big);
      if (addOv(KA, Sign * V.getExtValue(), KA))
        return fail(E, CErr::Big);
      return true;
    }
    if (auto Lf = leaf(E)) {
      L.push_back({*Lf, Sign});
      if (Lf->K == CLeaf::Each)
        EachUses.push_back({*Lf, E});
      return true;
    }
    return fail(E, CErr::Form);
  }
};

/// What a _Post says besides comparisons and _Terminated: the atoms that
/// hold when the result is not 0, and what the function stores through.
struct CExtra {
  llvm::SmallVector<CLeaf, 1> IfNonZero;
  bool HasWrites = false;
  llvm::SmallVector<unsigned, 2> Writes, WritesZero;
  bool operator==(const CExtra &O) const {
    return IfNonZero == O.IfNonZero && HasWrites == O.HasWrites &&
           Writes == O.Writes && WritesZero == O.WritesZero;
  }
};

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
      Extra->IfNonZero.append(R.TerminatedIfNonZero);
      Extra->HasWrites |= R.HasWrites;
      Extra->Writes.append(R.Writes);
      Extra->WritesZero.append(R.WritesZero);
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

/// What a function promises and requires, from its first declaration (Safe C
/// requires later ones to repeat it or say nothing), or, for a C library
/// function, what Safe C knows of its result.
struct FnContracts {
  CCond Pre, Post;
  llvm::SmallVector<CLeaf, 1> PreTerminated, PostTerminated,
      PostTerminatedIfNonZero;
  bool HasWrites = false;
  llvm::SmallVector<unsigned, 2> Writes, WritesZero;
};

/// Results of C library functions, as if declared with _Post (static-bounds.md,
/// "Library facts"); true for glibc, musl, picolibc and Apple's libc.
static void libraryPost(const ASTContext &Ctx, const FunctionDecl *FD,
                        FnContracts &C) {
  std::optional<SafeCLibraryPost> Fact = safeCLibraryPost(Ctx, FD);
  if (!Fact)
    return;
  if (std::holds_alternative<SafeCLibraryByte>(*Fact)) {
    CLeaf R{CLeaf::Result, 0, nullptr};
    CCmp Lo, Hi;
    Lo.Atoms.push_back({CLeaf(), R, 1, false});   // return >= -1
    Hi.Atoms.push_back({R, CLeaf(), 255, false}); // return <= 255
    C.Post.push_back(Lo);
    C.Post.push_back(Hi);
    return;
  }
  const auto &F = std::get<SafeCLibraryCount>(*Fact);
  CLeaf R{CLeaf::Result, 0, nullptr}, N{CLeaf::Param, F.Count, nullptr};
  CCmp Cmp;
  Cmp.Atoms.push_back({R, N, 0, false}); // return <= count
  if (F.MinusOne)
    Cmp.Atoms.push_back({CLeaf(), R, 1, false}); // return >= -1
  C.Post.push_back(Cmp);
}

/// The _Pre and _Post written on Owner, read; the parts that do not read are
/// left empty (they were reported where they were written).
static FnContracts readFnContracts(const ASTContext &Ctx,
                                   ContractOwner Owner) {
  FnContracts C;
  if (!readContracts<SafeCPreAttr>(Ctx, SafeCContractKind::Pre, Owner, C.Pre,
                                   C.PreTerminated)) {
    C.Pre.clear();
    C.PreTerminated.clear();
  }
  CExtra X;
  if (readContracts<SafeCPostAttr>(Ctx, SafeCContractKind::Post, Owner,
                                   C.Post, C.PostTerminated, &X)) {
    C.PostTerminatedIfNonZero = X.IfNonZero;
    C.HasWrites = X.HasWrites;
    C.Writes = X.Writes;
    C.WritesZero = X.WritesZero;
  } else {
    C.Post.clear();
    C.PostTerminated.clear();
  }
  return C;
}

/// Where FD's own declarations wrote the condition of its function type that
/// Part belongs to; the type's condition, if no declaration of FD wrote it
/// (the type is shared with another declaration that wrote the same one).
template <typename A>
static SourceLocation writtenAt(const SourceManager &SM, const FunctionDecl *FD,
                                ArrayRef<const Expr *> TypeConds,
                                const Expr *Part) {
  SourceLocation Loc = Part->getExprLoc();
  for (unsigned J = 0; J < TypeConds.size(); ++J) {
    SourceRange R = TypeConds[J]->getSourceRange();
    if (SM.isBeforeInTranslationUnit(Loc, R.getBegin()) ||
        SM.isBeforeInTranslationUnit(R.getEnd(), Loc))
      continue;
    for (const FunctionDecl *Redecl : FD->redecls()) {
      auto Written = Redecl->specific_attrs<A>();
      if (static_cast<unsigned>(std::distance(Written.begin(), Written.end())) ==
          TypeConds.size())
        return std::next(Written.begin(), J)->getCond()->getExprLoc();
    }
    break;
  }
  return Loc;
}

/// What a call names as its callee: the function, or the variable, parameter
/// or field it calls through; null for any other callee expression.
static const ValueDecl *calleeNamed(const CallExpr *CE) {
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

/// Where the contract a call uses is written: the function it calls by name,
/// or else the function type it calls through; null if that has none.
static ContractOwner calleeContractDecl(const CallExpr *CE) {
  if (const FunctionDecl *FD = CE->getDirectCallee())
    return FD;
  QualType T = CE->getCallee()->getType().getCanonicalType();
  if (T->isPointerType())
    T = T->getPointeeType().getCanonicalType();
  const auto *FPT = dyn_cast<FunctionProtoType>(T.getTypePtr());
  if (!FPT || !FPT->getExtraAttributeInfo().hasSafeCContract())
    return nullptr;
  return FPT;
}

/// The conjunction of a struct's _Invariant conditions.
static CCond invariantOf(const ASTContext &Ctx, const RecordDecl *RD) {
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

/// C names FD as a leaf of kind K.
static bool invariantUses(const CCond &C, CLeaf::Kind K, const FieldDecl *FD) {
  CLeaf L;
  L.K = K;
  L.FD = FD;
  return llvm::any_of(C, [&](const CCmp &Cmp) { return Cmp.uses(L); });
}

/// The invariant holds for all-zero fields.
static bool zeroSatisfies(const CCond &C) {
  for (const CCmp &Cmp : C)
    for (const CAtom &A : Cmp.Atoms)
      if (A.NE ? A.C == 0 : A.C < 0)
        return false;
  return true;
}

using OblKind = safec::core::CheckKind;
using safec::core::isContract;

struct Obligation {
  const Expr *E;
  OblKind Kind;
  /// Where it is checked, when that is not E (a return statement).
  const Stmt *At = nullptr;
};

/// What is known about a pointer value: its offset from its lower bound and
/// the size of its bounds, both in bytes.
struct PtrVal {
  bool Known = false;
  bool Null = false;
  Term Off, Cnt, Nul;
  /// How the count reads in the source, in elements of CountElem bytes.
  std::string CountText;
  int64_t CountElem = 0;
  /// Bytes from the pointer to where CountText starts counting.
  int64_t CountOff = 0;
  /// Where the bounds come from (an opaque value, or a local pointer read
  /// in the current state); two pointers compare only if both come from the
  /// same one.
  const void *Root = nullptr;
  /// The ghost holding the address Off and Cnt count from, shared by every
  /// pointer set from the same lower bound.
  std::optional<VarId> Base;
};

/// _Take(lv) where lv is a __counted_by field: lv, and the count fields
/// the take sets to 0 (a write to each).
static const MemberExpr *
takenCounts(const CallExpr *CE,
            llvm::SmallVectorImpl<const FieldDecl *> *Counts = nullptr) {
  const FunctionDecl *FD = CE->getDirectCallee();
  if (!FD || FD->getBuiltinID() != Builtin::BI__builtin_safec_take ||
      CE->getNumArgs() != 1)
    return nullptr;
  const auto *ME = dyn_cast<MemberExpr>(CE->getArg(0)->IgnoreParens());
  const auto *CAT = ME ? ME->getType()->getAs<CountAttributedType>() : nullptr;
  if (!CAT)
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

/// Finds every obligation in a body, as CodeGen decides where to check.
class Collector {
public:
  llvm::SmallVector<Obligation, 32> Obls;
  llvm::DenseSet<const VarDecl *> AddressTaken;
  /// The locals some pointer may point into: those whose address is taken,
  /// and those with an array in them that becomes a pointer other than to
  /// be subscripted.
  llvm::DenseSet<const VarDecl *> PointerReachable;
  llvm::DenseSet<const Stmt *> Seen;
  /// For contracts: which callees have a _Pre, which fields an _Invariant
  /// names, which types hold a struct with one.
  std::function<bool(ContractOwner)> HasPre;
  std::function<bool(const FieldDecl *)> IsInvField;
  std::function<bool(const FieldDecl *)> IsEachField;
  std::function<bool(QualType)> HoldsInv;
  llvm::SmallVector<const ReturnStmt *, 4> Returns;
  /// Where a parameter is first assigned, incremented or has its address
  /// taken.
  llvm::DenseMap<const ParmVarDecl *, std::pair<SourceLocation, bool>>
      ParamWrites;
  /// Initializers of static locals: constants, checked with the globals.
  llvm::DenseSet<const Stmt *> StaticInits;
  unsigned InStaticInit = 0;

  void walk(const Stmt *S, const Stmt *Parent) {
    if (!S || !Seen.insert(S).second)
      return;
    if (const auto *UE = dyn_cast<UnaryExprOrTypeTraitExpr>(S)) {
      if (UE->getKind() == UETT_SizeOf && UE->isArgumentType())
        for (const auto *AT =
                 dyn_cast<ArrayType>(UE->getArgumentType().getTypePtr());
             AT; AT = dyn_cast<ArrayType>(AT->getElementType().getTypePtr()))
          if (const auto *VAT = dyn_cast<VariableArrayType>(AT))
            walk(VAT->getSizeExpr(), S);
      if (!UE->isArgumentType() &&
          UE->getArgumentExpr()->getType()->isVariablyModifiedType())
        recordEscapes(UE->getArgumentExpr(), S);
      return;
    }
    if (isa<OffsetOfExpr, BlockExpr>(S))
      return;
    if (const auto *RS = dyn_cast<ReturnStmt>(S))
      Returns.push_back(RS);
    if (const auto *AS = dyn_cast<AttributedStmt>(S))
      for (const Attr *A : AS->getAttrs())
        if (const auto *IA = dyn_cast<SafeCInvariantAttr>(A))
          Obls.push_back({IA->getCond(), OblKind::LoopInv, AS});
    if (const auto *DS = dyn_cast<DeclStmt>(S))
      for (const Decl *Dc : DS->decls())
        if (const auto *VD = dyn_cast<VarDecl>(Dc);
            VD && VD->hasGlobalStorage() && VD->getInit())
          StaticInits.insert(VD->getInit());
    bool Static = StaticInits.count(S);
    InStaticInit += Static;
    llvm::scope_exit Leave([&] { InStaticInit -= Static; });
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
    recordDecay(S, Parent);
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
  void recordDecay(const Stmt *S, const Stmt *Parent) {
    const auto *CE = dyn_cast<ImplicitCastExpr>(S);
    if (!CE || CE->getCastKind() != CK_ArrayToPointerDecay)
      return;
    const auto *ASE = dyn_cast_or_null<ArraySubscriptExpr>(Parent);
    if (!ASE || ASE->getBase()->IgnoreParens() != CE)
      if (const VarDecl *VD = addressRoot(CE->getSubExpr()))
        PointerReachable.insert(VD);
  }
  void recordEscapes(const Stmt *S, const Stmt *Parent) {
    if (!S)
      return;
    recordDecay(S, Parent);
    if (const auto *UO = dyn_cast<UnaryOperator>(S);
        UO && UO->getOpcode() == UO_AddrOf)
      markAddressTaken(UO->getSubExpr());
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(S))
      recordEscapes(OVE->getSourceExpr(), Parent);
    const Stmt *Self = isa<ParenExpr>(S) ? Parent : S;
    for (const Stmt *C : S->children())
      recordEscapes(C, Self);
  }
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
  static const VarDecl *addressRoot(const Expr *E) {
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
    const auto *DRE = dyn_cast<DeclRefExpr>(E);
    return DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
  }
  void markAddressTaken(const Expr *E) {
    if (const VarDecl *VD = addressRoot(E)) {
      AddressTaken.insert(VD);
      PointerReachable.insert(VD);
    }
  }

  void paramWrite(const Expr *L, bool Address) {
    if (const auto *DRE = dyn_cast<DeclRefExpr>(L->IgnoreParens()))
      if (const auto *P = dyn_cast<ParmVarDecl>(DRE->getDecl()))
        ParamWrites.try_emplace(P, DRE->getExprLoc(), Address);
  }
  bool isInvWrite(const Expr *L) {
    L = L->IgnoreParens();
    if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(L)) {
      const auto *ME =
          dyn_cast<MemberExpr>(ASE->getBase()->IgnoreParenImpCasts());
      const auto *FD = ME ? dyn_cast<FieldDecl>(ME->getMemberDecl()) : nullptr;
      return FD && IsEachField && IsEachField(FD);
    }
    const auto *ME = dyn_cast<MemberExpr>(L);
    const auto *FD = ME ? dyn_cast<FieldDecl>(ME->getMemberDecl()) : nullptr;
    return FD && IsInvField && IsInvField(FD);
  }

  void classify(const Expr *E, const Stmt *Parent) {
    if (const auto *ILE = dyn_cast<InitListExpr>(E)) {
      if (!InStaticInit && HoldsInv && HoldsInv(ILE->getType()))
        Obls.push_back({E, OblKind::InvInit});
      return;
    }
    if (const auto *UO = dyn_cast<UnaryOperator>(E)) {
      if (UO->getOpcode() == UO_AddrOf) {
        markAddressTaken(UO->getSubExpr());
        paramWrite(UO->getSubExpr(), /*Address=*/true);
      }
      if (UO->isIncrementDecrementOp()) {
        paramWrite(UO->getSubExpr(), /*Address=*/false);
        if (isInvWrite(UO->getSubExpr()))
          Obls.push_back({E, OblKind::InvWrite});
      }
      if (UO->getOpcode() == UO_Deref &&
          safeCIsWidePointer(UO->getSubExpr()->getType()))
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
          P && P->getOpcode() == UO_AddrOf && !E->getType()->isArrayType())
        return;
      Obls.push_back({E, OblKind::Subscript});
      return;
    }
    if (const auto *ME = dyn_cast<MemberExpr>(E)) {
      if (ME->isArrow() && safeCIsWidePointer(ME->getBase()->getType()))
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
      if (safeCIsCtypeCall(CE))
        Obls.push_back({E, OblKind::Ctype});
      if (ContractOwner Owner = calleeContractDecl(CE);
          Owner && HasPre && HasPre(Owner))
        Obls.push_back({E, OblKind::Pre});
      // _Take zeroes the count: a write to a field an invariant may name.
      llvm::SmallVector<const FieldDecl *, 2> Counts;
      if (takenCounts(CE, &Counts) && IsInvField &&
          llvm::any_of(Counts, IsInvField))
        Obls.push_back({E, OblKind::InvWrite});
      return;
    }
    if (const auto *BO = dyn_cast<BinaryOperator>(E)) {
      if (BO->isAssignmentOp()) {
        paramWrite(BO->getLHS(), /*Address=*/false);
        if (isInvWrite(BO->getLHS()))
          Obls.push_back({E, OblKind::InvWrite});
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
  /// Contracts: the comparison that was not proven, or the struct whose
  /// invariant zero bytes break.
  int Cmp = -1;
  unsigned Atom = 0;
  int Terminated = -1;
  const RecordDecl *ZeroRecord = nullptr;
  const Expr *Element = nullptr;
  /// A loop _Invariant's operand the state keeps no facts on.
  const Expr *Operand = nullptr;
};

static const Expr *writtenLValue(const Expr *E) {
  if (const auto *BO = dyn_cast<BinaryOperator>(E); BO && BO->isAssignmentOp())
    return BO->getLHS();
  if (const auto *UO = dyn_cast<UnaryOperator>(E);
      UO && UO->isIncrementDecrementOp())
    return UO->getSubExpr();
  return nullptr;
}

static const Expr *readLValue(const Expr *E) {
  if (const auto *C = dyn_cast<ImplicitCastExpr>(E);
      C && C->getCastKind() == CK_LValueToRValue)
    return C->getSubExpr();
  return writtenLValue(E);
}

class Analyzer {
  Sema &S;
  ASTContext &Ctx;
  const Decl *D;
  CFG *G;
  AnalysisDeclContext *AC;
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
  llvm::DenseMap<const VarDecl *, VarId> IntVars, GhostOff, GhostCnt,
      GhostNul, GhostBase;
  llvm::StringMap<VarId> Paths;
  /// The least and greatest value a const table's initializer gives, or none
  /// when a value is unknown or too wide; computed once per table.
  llvm::DenseMap<const VarDecl *, std::optional<std::pair<int64_t, int64_t>>>
      TableRanges;
  llvm::DenseMap<const Expr *, VarId> Temps;
  llvm::SmallVector<VarId, 8> UsedTemps;
  llvm::DenseMap<const Stmt *, llvm::SmallVector<unsigned, 1>> Triggers;
  llvm::DenseSet<const Expr *> ExactIncs;
  struct HeldInc {
    VarId X, Old;
    int64_t K;
    QualType Ty;
  };
  llvm::DenseMap<const Expr *, HeldInc> HeldIncs;
  llvm::DenseMap<const Expr *, VarId> OldValues;
  llvm::DenseSet<const Expr *> Unsequenced;
  bool Strict = false;
  bool InUnsafeCode = false;
  State *St = nullptr;

  /// Per obligation: visited in the final pass, and proven at every visit.
  llvm::DenseMap<const Expr *, bool> Verdict;
  llvm::DenseMap<const Expr *, Failure> Failures;
  /// The same for contract obligations, by index (several can share an
  /// expression: a return value that is also a ctype call).
  llvm::DenseMap<unsigned, bool> CVerdict;
  llvm::DenseMap<unsigned, Failure> CFailures;

  llvm::DenseMap<ContractOwner, FnContracts> FnCache;
  llvm::DenseMap<const RecordDecl *, CCond> InvCache;
  /// A call's result and its arguments' values, for its _Post.
  llvm::DenseMap<const CallExpr *, VarId> CallResults;
  llvm::DenseMap<std::pair<const CallExpr *, unsigned>, VarId> CallArgs;
  llvm::DenseMap<std::pair<const Expr *, const FieldDecl *>, VarId> FieldTemps;

  enum class KillCause { CallOrStore, Other };
  struct CensusKill {
    const Stmt *At;
    std::string Key;
    KillCause Cause;
  };
  const Stmt *CensusAt = nullptr;
  std::vector<CensusKill> CensusKills;
  struct CensusRecord {
    llvm::DenseMap<const Stmt *, llvm::SmallVector<State, 1>> Before;
    llvm::DenseMap<std::pair<const CFGBlock *, unsigned>,
                   llvm::SmallVector<State, 1>>
        Edge;
    llvm::DenseSet<const CFGBlock *> Widened;
    llvm::DenseSet<const CFGBlock *> Capped;
    llvm::DenseSet<const Stmt *> Changes;
  };
  struct LoopPasses {
    std::vector<CensusRecord> Pass;
    std::vector<llvm::SmallVector<State, 1>> Head;
    bool GaveUp = false;
  };
  struct CensusStates : CensusRecord {
    bool GaveUp = false;
    std::function<LoopPasses(const CFGBlock *)> PassesOf;
    std::function<bool(const CFGBlock *, const CFGBlock *)> IsBackEdge;
  };
  CensusStates CensusStatesOf;
  CensusRecord *Recording = nullptr;
  struct CensusGraph {
    enum class DefKind { Write, Kill, OtherKill, Entry };
    struct Def {
      int Node;
      unsigned Loc;
      DefKind K;
    };
    struct Edge {
      unsigned From;
      unsigned To;
      int Def;
    };
    std::vector<const Stmt *> Nodes;
    std::vector<const CFGBlock *> BlockOf;
    std::vector<unsigned> PosOf;
    llvm::DenseMap<const Stmt *, unsigned> NodeOf;
    llvm::DenseMap<const CFGBlock *, llvm::SmallVector<unsigned, 8>> InBlock;
    llvm::DenseMap<const CFGBlock *, unsigned> Rpo;
    llvm::StringMap<unsigned> Locs;
    std::vector<Def> Defs;
    std::vector<llvm::SmallVector<unsigned, 2>> DefsAt;
    std::vector<llvm::SmallVector<unsigned, 4>> DefsOfLoc;
    std::vector<llvm::SmallVector<unsigned, 4>> Reads;
    std::vector<bool> Untracked;
    std::vector<unsigned> StatementOf;
    unsigned Statements = 0;
    llvm::DenseMap<const CFGBlock *, llvm::BitVector> In;
    std::unique_ptr<ControlDependencyCalculator> CD;
  };
  std::optional<CensusGraph> CG;

  std::optional<std::string> censusLoc(const Expr *L) {
    std::optional<std::string> K = storageKey(L);
    if (!K)
      return std::nullopt;
    if (const VarDecl *VD = localDecl(L->IgnoreParenImpCasts())) {
      QualType T = VD->getType();
      if (T->isIntegralOrEnumerationType() || T->isPointerType())
        return K;
      return std::nullopt;
    }
    return Paths.count(*K) ? K : std::nullopt;
  }
  void censusReads(const Stmt *S, llvm::SmallVectorImpl<std::string> &Keys,
                   bool &Untracked) {
    if (!S)
      return;
    const Expr *Read = nullptr;
    if (const auto *ICE = dyn_cast<ImplicitCastExpr>(S);
        ICE && ICE->getCastKind() == CK_LValueToRValue)
      Read = ICE->getSubExpr();
    else if (const auto *CAO = dyn_cast<CompoundAssignOperator>(S))
      Read = CAO->getLHS();
    else if (const auto *UO = dyn_cast<UnaryOperator>(S);
             UO && UO->isIncrementDecrementOp())
      Read = UO->getSubExpr();
    if (Read) {
      if (auto K = censusLoc(Read))
        Keys.push_back(*K);
      else if (Read->getType()->isIntegralOrEnumerationType())
        Untracked = true;
    }
    if (isa<UnaryExprOrTypeTraitExpr, OffsetOfExpr, BlockExpr>(S))
      return;
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(S))
      censusReads(OVE->getSourceExpr(), Keys, Untracked);
    for (const Stmt *C : S->children())
      censusReads(C, Keys, Untracked);
  }
  void censusCounts(const Stmt *S, llvm::SmallVectorImpl<std::string> &Keys) {
    if (!S)
      return;
    if (const auto *E = dyn_cast<Expr>(S))
      if (const auto *CAT = E->getType()->getAs<CountAttributedType>()) {
        const Expr *Bare = E->IgnoreParenImpCasts();
        if (const auto *OVE = dyn_cast<OpaqueValueExpr>(Bare))
          Bare = OVE->getSourceExpr()->IgnoreParenImpCasts();
        const auto *ME = dyn_cast<MemberExpr>(Bare);
        const VarDecl *Root = nullptr;
        std::optional<std::string> Key =
            ME ? pathKey(ME, Root) : std::nullopt;
        for (const TypeCoupledDeclRefInfo &I : CAT->dependent_decls()) {
          if (const auto *VD = dyn_cast<VarDecl>(I.getDecl());
              VD && isLocal(VD))
            Keys.push_back(llvm::utohexstr(uintptr_t(VD)));
          const auto *FD = dyn_cast<FieldDecl>(I.getDecl());
          if (FD && Key) {
            const auto *Self = cast<FieldDecl>(ME->getMemberDecl());
            std::string CK = Key->substr(0, Key->size() -
                                                fieldKey(Self).size()) +
                             fieldKey(FD);
            if (Paths.count(CK))
              Keys.push_back(CK);
          }
        }
      }
    if (isa<UnaryExprOrTypeTraitExpr, OffsetOfExpr, BlockExpr>(S))
      return;
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(S))
      censusCounts(OVE->getSourceExpr(), Keys);
    for (const Stmt *C : S->children())
      censusCounts(C, Keys);
  }
  bool censusOp(const Stmt *S) {
    if (!S)
      return false;
    if (const auto *BO = dyn_cast<BinaryOperator>(S)) {
      BinaryOperatorKind Op = BO->getOpcode();
      if (BO->isCompoundAssignmentOp())
        Op = BinaryOperator::getOpForCompoundAssignment(Op);
      auto Const = [&](const Expr *E) {
        return E->isIntegerConstantExpr(Ctx);
      };
      if (Op == BO_Mul || Op == BO_Div || Op == BO_Shl || Op == BO_Shr ||
          Op == BO_Or || Op == BO_Xor)
        return true;
      if (Op == BO_Rem && !Const(BO->getRHS()))
        return true;
      if (Op == BO_And && !Const(BO->getRHS()) && !Const(BO->getLHS()))
        return true;
    }
    if (const auto *UO = dyn_cast<UnaryOperator>(S);
        UO && UO->getOpcode() == UO_Not)
      return true;
    for (const Stmt *C : S->children())
      if (censusOp(C))
        return true;
    return false;
  }

public:
  Analyzer(Sema &S, const Decl *D, CFG *G, AnalysisDeclContext *AC)
      : S(S), Ctx(S.getASTContext()), D(D), G(G), AC(AC) {
    Col.HasPre = [this](ContractOwner Owner) {
      return !contracts(Owner).Pre.empty() ||
             !contracts(Owner).PreTerminated.empty();
    };
    Col.IsInvField = [this](const FieldDecl *FD) { return isInvField(FD); };
    Col.IsEachField = [this](const FieldDecl *FD) { return isEachField(FD); };
    Col.HoldsInv = [this](QualType T) {
      return safeCInvariantIn(Ctx, T) != nullptr;
    };
  }

  void run();
  std::vector<safec::core::Verdict> verdicts() const;
  /// A global or static variable's initializer, or its zero value.
  void checkGlobal(const VarDecl *VD);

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
  bool pointerReaches(const VarDecl *VD) const {
    return !isLocal(VD) || Col.PointerReachable.count(VD);
  }
  /// I is a path in a local's own storage ('s.f', 't->f' of an array t)
  /// that no pointer reaches: no call or store through a pointer writes it.
  bool privatePath(const VarInfo &I) const {
    return !I.Deref && I.Root && !I.Root->getType()->isPointerType() &&
           !pointerReaches(I.Root);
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
  /// The ghost of VD in M. A count is an object's size, so it fits
  /// ptrdiff_t; an offset or a terminator's position is the integer that
  /// pointer arithmetic added ('buf + a' is at 'a' for an unsigned 'a' past
  /// PTRDIFF_MAX too), so its variable has no type that bounds it.
  VarId ghost(llvm::DenseMap<const VarDecl *, VarId> &M, const VarDecl *VD) {
    auto [It, New] = M.try_emplace(VD, 0);
    if (New)
      It->second =
          newVar(&M == &GhostCnt ? Ctx.getPointerDiffType() : QualType(), VD);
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
      killVar(T);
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
  VarId Scratch[3] = {Zero, Zero, Zero};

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
      for (auto [V, KV] : L.T)
        for (auto &[Key, C] : St->D) {
          VarId Lo = State::fst(Key), Hi = State::snd(Key);
          VarId W = KV > 0 ? Hi : Lo;
          if ((KV > 0 ? Lo : Hi) != V || W == Zero || !DerivedOf.count(W) ||
              L.coef(W) || dependsOn(W, V))
            continue;
          Lin R = L;
          int64_t KC;
          if (mulOv(C, KV > 0 ? KV : -KV, KC) || addOv(R.C, KC, R.C) ||
              !linVar(R, V, -KV, false) || !linVar(R, W, KV, true))
            continue;
          if (provePairs(R, Subst + 1))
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
    // Only at the top: each step scans every fact.
    for (auto [V, KV] : Depth == 0 ? L.T : decltype(L.T)())
      for (auto &[Key, C] : St->D) {
        VarId W = State::snd(Key);
        if (C != 0 || State::fst(Key) != V || !DerivedOf.count(W) ||
            St->get(W, V) != 0 || dependsOn(W, V))
          continue;
        Lin R = L;
        if (linVar(R, V, -KV, false) && linVar(R, W, KV, true) &&
            proveLin(R, Depth + 1))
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
  /// The facts a derived variable has by its definition ('d == x + y'): its
  /// differences from each part, which the closure carries to a variable
  /// equal to it after the parts are killed, and, for a sum 'p + k', the
  /// bound from above a difference 'e - p' gives it ('(p + k) - e == k -
  /// (e - p)').
  void assertDefinition(VarId D) {
    auto It = DerivedOf.find(D);
    if (It == DerivedOf.end())
      return;
    auto [X, Y, CY] = It->second;
    assertDefinition(X);
    assertDefinition(Y);
    auto LoY = St->lb(Y), HiY = St->ub(Y);
    if (CY == 1) {
      if (HiY)
        St->addLE(D, X, *HiY);
      if (LoY)
        St->addLE(X, D, -*LoY);
      if (auto HiX = St->ub(X))
        St->addLE(D, Y, *HiX);
      if (auto LoX = St->lb(X))
        St->addLE(Y, D, -*LoX);
    } else {
      if (LoY)
        St->addLE(D, X, -*LoY);
      if (HiY)
        St->addLE(X, D, *HiY);
    }
    if (CY != 1 || X == Y)
      return;
    for (auto [P, K] : {std::pair(X, Y), std::pair(Y, X)})
      for (auto [Dv, A] : Deps.lookup(P)) {
        const DerivedInfo &J = DerivedOf.find(Dv)->second;
        if (J.CY == -1 && J.Y == P && J.X != P)
          if (auto C = St->get(K, Dv))
            St->addLE(D, J.X, *C);
      }
  }
  /// Puts into A and B the definition of every derived variable that either
  /// bounds, so a fact one holds only through a definition survives their
  /// join. Says whether A changed.
  bool defineDerived(State &A, State &B) {
    llvm::SmallVector<VarId, 8> Vars;
    for (const State *S : {&A, &B})
      for (const auto &KV : S->D)
        for (VarId V : {State::fst(KV.first), State::snd(KV.first)})
          if (DerivedOf.count(V))
            Vars.push_back(V);
    llvm::sort(Vars);
    Vars.erase(std::unique(Vars.begin(), Vars.end()), Vars.end());
    bool Changed = false;
    State *Saved = St;
    for (State *S : {&A, &B}) {
      if (!S->Live)
        continue;
      St = S;
      auto Before = S->D;
      for (VarId V : Vars)
        assertDefinition(V);
      if (S == &A)
        Changed = Before != S->D;
    }
    St = Saved;
    return Changed;
  }
  /// The value T, held in Scratch: what an assignment stores, kept while its
  /// target (and every derived variable that reads it) is killed.
  Term snapshot(Term T, unsigned I) {
    if (!T.Known || T.V == Zero)
      return T;
    assertDefinition(T.V);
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

  //===--- Contracts
  //--------------------------------------------------------===//

  const FnContracts &contracts(ContractOwner Owner) {
    const auto *FD = dyn_cast_if_present<FunctionDecl>(
        dyn_cast_if_present<const Decl *>(Owner));
    if (!FD) {
      auto It = FnCache.find(Owner);
      if (It != FnCache.end())
        return It->second;
      return FnCache[Owner] = readFnContracts(Ctx, Owner);
    }
    FD = FD->getCanonicalDecl();
    auto It = FnCache.find(FD);
    if (It != FnCache.end())
      return It->second;
    const auto *FPT = FD->getType()->getAs<FunctionProtoType>();
    FnContracts C = FPT ? readFnContracts(Ctx, FPT) : FnContracts();
    // A C library function's facts are believed only from its own headers.
    if (C.Pre.empty() && C.Post.empty() && C.PreTerminated.empty() &&
        C.PostTerminated.empty() && C.PostTerminatedIfNonZero.empty() &&
        !C.HasWrites && safec::isWrittenByLibrary(Ctx, FD))
      libraryPost(Ctx, FD, C);
    return FnCache[FD] = std::move(C);
  }
  const CCond &invariant(const RecordDecl *RD) {
    RD = cast<RecordDecl>(RD->getCanonicalDecl());
    auto It = InvCache.find(RD);
    if (It != InvCache.end())
      return It->second;
    return InvCache[RD] = invariantOf(Ctx, RD);
  }
  bool isInvField(const FieldDecl *FD) {
    return invariantUses(invariant(FD->getParent()), CLeaf::Field, FD);
  }
  bool isEachField(const FieldDecl *FD) {
    return invariantUses(invariant(FD->getParent()), CLeaf::Each, FD);
  }
  Term elementRead(const ArraySubscriptExpr *ASE, const FieldDecl *FD) {
    Term T = rangeTemp(ASE, ASE->getType());
    assumeCond(invariant(FD->getParent()), [&](const CLeaf &L) -> Term {
      return L.K == CLeaf::Each && L.FD == FD ? T : Term();
    });
    return T;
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
  bool proveAtom(const CAtom &A, LeafFn F) {
    Term X = A.X.K == CLeaf::None ? Term::cst(0) : F(A.X);
    Term Y = A.Y.K == CLeaf::None ? Term::cst(0) : F(A.Y);
    if (A.NE)
      return proveLE(X, Y, A.C - 1) || proveLE(Y, X, -A.C - 1);
    return proveLE(X, Y, A.C);
  }
  /// Every comparison (or those that use Only), proven; the first that is not
  /// goes in F.Cmp.
  bool proveCond(const CCond &C, LeafFn LF, Failure &F,
                 const CLeaf *Only = nullptr) {
    for (unsigned I = 0; I < C.size(); ++I) {
      if (Only && !C[I].uses(*Only))
        continue;
      for (unsigned J = 0; J < C[I].Atoms.size(); ++J)
        if (!proveAtom(C[I].Atoms[J], LF)) {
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
  /// The invariant of the struct whose field the path Key reads, for that
  /// struct: every one Safe C lets exist satisfies it between writes.
  void assumeInvariantAt(const std::string &Key, const FieldDecl *FD,
                         const VarDecl *Root) {
    const CCond &C = invariant(FD->getParent());
    if (C.empty())
      return;
    std::string Prefix = Key.substr(0, Key.size() - fieldKey(FD).size());
    assumeCond(C, [&](const CLeaf &L) -> Term {
      if (L.K != CLeaf::Field)
        return {};
      return Term::var(
          pathVar(Prefix + fieldKey(L.FD), L.FD->getType(), Root, L.FD));
    });
  }
  VarId fieldTemp(const Expr *E, const FieldDecl *FD) {
    auto [It, New] = FieldTemps.try_emplace({E, FD}, 0);
    if (New)
      It->second = newVar(FD->getType());
    St->kill(It->second);
    addRange(It->second, FD->getType());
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
    VarId V, Cnt = 0, Base = 0;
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
        CondVars[CO] = {newVar(QualType()), newVar(Ctx.getSizeType()),
                        newVar(QualType())};
      if (CondVars.count(CO))
        for (const Expr *A : {CO->getTrueExpr(), CO->getFalseExpr()}) {
          A = A->IgnoreParens();
          while (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(A))
            A = MSE->getWrappedExpr()->IgnoreParens();
          ArmOf[A] = CO;
        }
    }
    for (const Stmt *C : S->children())
      findArms(C);
  }
  void forgetCond(const ConditionalOperator *CO, const CondVar &C) {
    if (C.Cnt) {
      St->kill(C.V);
      St->kill(C.Cnt);
      St->kill(C.Base);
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
      assignInt(C.V, QualType(), P.Off);
      assignInt(C.Cnt, Ctx.getSizeType(), P.Cnt);
      if (P.Base)
        assignInt(C.Base, QualType(), Term::var(*P.Base));
      else
        St->kill(C.Base);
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
        !safec::isWrittenByLibrary(Ctx, FD))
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

  /// What a call writes, for the facts on paths. Every call may write errno
  /// or a C library buffer a local pointer points into, so '*p' paths die.
  void callEffect(const CallExpr *CE) {
    const FunctionDecl *FD = CE->getDirectCallee();
    if (FD && FD->getBuiltinID() == Builtin::BI__builtin_safec_take &&
        CE->getNumArgs() == 1)
      return takeEffect(CE->getArg(0));
    SafeCLibcWrites W = safeCLibcWrites(Ctx, FD);
    // A local struct whose address is never taken is out of every callee's
    // reach.
    if (InUnsafeCode) {
      killNuls();
    } else if (W == SafeCLibcWrites::Unknown) {
      killNulsMeeting(callWrites(CE, calleeContractDecl(CE)));
      if (!ownershipChecked())
        for (const Expr *Arg : CE->arguments())
          if (Arg->getType()->isPointerType())
            escape(objsOf(Arg));
    }
    if (W == SafeCLibcWrites::Unknown || InUnsafeCode)
      return killPaths(
          [&](const VarInfo &I) {
            return InUnsafeCode || !privatePath(I);
          },
          KillCause::CallOrStore);
    killPaths([](const VarInfo &I) { return I.Deref; },
              KillCause::CallOrStore);
    if (W == SafeCLibcWrites::Nothing)
      return;
    for (const Expr *Arg : CE->arguments()) {
      const Expr *A = safeCAsWritten(Arg);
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
  /// and the count it is __counted_by becomes 0. The count is killed, not
  /// set, because an invariant may name it: zero would contradict it.
  void takeEffect(const Expr *LV) {
    LV = LV->IgnoreParens();
    if (const VarDecl *VD = localDecl(LV)) {
      killRooted(VD);
      if (isPtrVar(VD)) {
        assignPtr(VD, PtrVal());
        setObjs(VD, ObjSet());
      }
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
          if (CensusAt)
            CensusKills.push_back({CensusAt, llvm::utohexstr(uintptr_t(VD)),
                                   KillCause::CallOrStore});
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
      if (auto It = Paths.find(CK); It != Paths.end()) {
        if (CensusAt)
          CensusKills.push_back({CensusAt, CK, KillCause::CallOrStore});
        St->kill(It->second);
      }
    }
  }

  /// A call's _Post, after it: about its result, and the values its arguments
  /// had (the call may change what an argument expression reads).
  void transferCall(const CallExpr *CE) {
    ContractOwner Owner = calleeContractDecl(CE);
    const FnContracts *C = Owner ? &contracts(Owner) : nullptr;
    if (!C || (C->Post.empty() && C->PostTerminated.empty() &&
               C->PostTerminatedIfNonZero.empty()))
      return callEffect(CE);
    llvm::SmallDenseMap<unsigned, VarId, 4> Snap;
    for (const CCmp &Cmp : C->Post)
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
    assumeCond(C->Post, [&](const CLeaf &L) -> Term {
      if (L.K == CLeaf::Result)
        return Term::var(R);
      if (L.K == CLeaf::Param)
        if (auto It = Snap.find(L.Idx); It != Snap.end())
          return Term::var(It->second);
      return {};
    });
    for (const CLeaf &L : C->PostTerminated) {
      if (L.K == CLeaf::Result) {
        CallFrame &Fr = callFrame(CE);
        for (VarId V : {Fr.Off, Fr.Cnt, Fr.Nul})
          St->kill(V);
        assumeTerminated(Term::var(Fr.Off), Term::var(Fr.Nul),
                         Term::var(Fr.Cnt));
        continue;
      }
      if (L.Idx >= CE->getNumArgs())
        continue;
      restoreTerminated(CE->getArg(L.Idx));
    }
  }
  void restoreTerminated(const Expr *Arg) {
    const VarDecl *VD = bytesOf(Arg);
    PtrVal P = evalPtr(Arg);
    if (!VD || !P.Known || P.Null || !P.Off.Known)
      return;
    VarId GN = ghost(GhostNul, VD);
    St->kill(GN);
    PtrVal Whole = wholeOf(VD);
    if (Whole.Known)
      assumeTerminated(P.Off, Term::var(GN), Whole.Cnt);
  }
  void assumeNonZeroResult(const Expr *E) {
    while (true) {
      E = stripOpaque(E);
      if (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(E))
        E = MSE->getWrappedExpr();
      else if (const auto *BCE = dyn_cast<BoundsCheckExpr>(E))
        E = BCE->getGuardedExpr();
      else
        break;
    }
    const auto *CE = dyn_cast<CallExpr>(E);
    ContractOwner Owner = CE ? calleeContractDecl(CE) : ContractOwner();
    if (!Owner)
      return;
    for (const CLeaf &L : contracts(Owner).PostTerminatedIfNonZero)
      if (L.K == CLeaf::Param && L.Idx < CE->getNumArgs())
        restoreTerminated(CE->getArg(L.Idx));
  }
  struct CallFrame {
    VarId Off = Zero, Cnt = Zero, Nul = Zero;
  };
  llvm::DenseMap<const CallExpr *, CallFrame> CallFrames;
  CallFrame &callFrame(const CallExpr *CE) {
    auto [It, New] = CallFrames.try_emplace(CE);
    if (New) {
      It->second.Off = newVar(QualType());
      It->second.Cnt = newVar(Ctx.getPointerDiffType());
      It->second.Nul = newVar(QualType());
    }
    return It->second;
  }
  void assumeTerminated(Term Off, Term Nul, Term Cnt) {
    assertLE(Term::cst(0), Off, 0);
    assertLE(Off, Nul, 0);
    assertLE(Nul, Cnt, -1);
  }
  bool proveTerminated(const PtrVal &P) {
    return P.Known && !P.Null && proveLE(Term::cst(0), P.Off, 0) &&
           proveLE(P.Off, P.Nul, 0) && proveLE(P.Nul, P.Cnt, -1);
  }
  static const Expr *stripOpaque(const Expr *E) {
    while (true) {
      E = E->IgnoreParenImpCasts();
      if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E))
        E = OVE->getSourceExpr();
      else
        return E;
    }
  }
  const VarDecl *bytesOf(const Expr *E) {
    while (true) {
      E = E->IgnoreParens();
      if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E))
        E = OVE->getSourceExpr();
      else if (const auto *PPE = dyn_cast<BoundsSafetyPointerPromotionExpr>(E))
        E = PPE->getPointer();
      else if (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(E))
        E = MSE->getWrappedExpr();
      else if (const auto *CE = dyn_cast<CastExpr>(E);
               CE && (CE->getCastKind() == CK_NoOp ||
                      CE->getCastKind() == CK_LValueToRValue ||
                      CE->getCastKind() == CK_BitCast ||
                      CE->getCastKind() == CK_BoundsSafetyPointerCast ||
                      CE->getCastKind() == CK_ArrayToPointerDecay))
        E = CE->getSubExpr();
      else if (const auto *BO = dyn_cast<BinaryOperator>(E);
               BO && (BO->getOpcode() == BO_Add ||
                      BO->getOpcode() == BO_Sub) &&
               BO->getLHS()->getType()->isPointerType())
        E = BO->getLHS();
      else
        break;
    }
    const auto *DRE = dyn_cast<DeclRefExpr>(E);
    const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
    if (!VD)
      return nullptr;
    if (byteArray(DRE))
      return VD;
    if (!isLocal(VD) || !VD->getType()->isPointerType() ||
        sizeOf(VD->getType()->getPointeeType()) != 1)
      return nullptr;
    if (isPtrVar(VD)) {
      auto U = St->Unit.find(VD);
      return U != St->Unit.end() && U->second == 1 ? VD : nullptr;
    }
    return VD->getType()->getAs<CountAttributedType>() ? VD : nullptr;
  }
  PtrVal wholeOf(const VarDecl *VD) {
    PtrVal P;
    if (isPtrVar(VD))
      return readPtrVar(VD);
    if (const auto *CAT = Ctx.getAsConstantArrayType(VD->getType())) {
      P.Known = true;
      P.Off = Term::cst(0);
      P.Cnt = Term::cst(int64_t(CAT->getZExtSize()));
      P.Nul = Term::var(ghost(GhostNul, VD));
      return P;
    }
    const auto *CAT = VD->getType()->getAs<CountAttributedType>();
    if (!CAT || CAT->isOrNull() || CAT->getKind() != CountAttributedType::CountedBy)
      return P;
    Term N = evalInt(CAT->getCountExpr());
    if (!N.Known)
      return P;
    P.Known = true;
    P.Off = Term::cst(0);
    P.Cnt = N;
    P.Nul = Term::var(ghost(GhostNul, VD));
    return P;
  }

  /// A parameter's value, as a contract reads it.
  Term paramTerm(const CLeaf &L) {
    ArrayRef<ParmVarDecl *> Ps = getParams();
    if (L.K != CLeaf::Param || L.Idx >= Ps.size())
      return {};
    if (auto X = intVar(Ps[L.Idx])) {
      addRange(*X, Ps[L.Idx]->getType());
      return Term::var(*X);
    }
    return {};
  }

  bool provePre(const CallExpr *CE, Failure &F) {
    const FnContracts &C = contracts(calleeContractDecl(CE));
    const auto &PT = C.PreTerminated;
    for (unsigned I = 0; I < PT.size(); ++I)
      if (PT[I].K != CLeaf::Param || PT[I].Idx >= CE->getNumArgs() ||
          !proveTerminated(evalPtr(CE->getArg(PT[I].Idx)))) {
        F.Terminated = I;
        return false;
      }
    return proveCond(
        C.Pre,
        [&](const CLeaf &L) -> Term {
          if (L.K == CLeaf::Param && L.Idx < CE->getNumArgs())
            return evalInt(CE->getArg(L.Idx));
          return {};
        },
        F);
  }
  bool provePost(const Expr *RetValue, Failure &F) {
    const auto *Fn = cast<FunctionDecl>(D);
    const auto &PT = contracts(Fn).PostTerminated;
    for (unsigned I = 0; I < PT.size(); ++I) {
      bool Ok = false;
      if (PT[I].K == CLeaf::Result)
        Ok = proveTerminated(evalPtr(RetValue));
      else if (PT[I].Idx < Fn->getNumParams())
        Ok = proveTerminated(wholeOf(Fn->getParamDecl(PT[I].Idx)));
      if (!Ok) {
        F.Terminated = I;
        return false;
      }
    }
    const auto &PTZ = contracts(Fn).PostTerminatedIfNonZero;
    if (!PTZ.empty()) {
      Term R = evalInt(RetValue);
      if (!(R.isConst() && R.C == 0)) {
        State Saved = *St;
        assume(RetValue, true);
        for (unsigned I = 0; I < PTZ.size(); ++I)
          if (St->Live && !(PTZ[I].Idx < Fn->getNumParams() &&
                            proveTerminated(
                                wholeOf(Fn->getParamDecl(PTZ[I].Idx))))) {
            *St = std::move(Saved);
            F.Terminated = PT.size() + I;
            return false;
          }
        *St = std::move(Saved);
      }
    }
    return proveCond(
        contracts(cast<FunctionDecl>(D)).Post,
        [&](const CLeaf &L) -> Term {
          if (L.K == CLeaf::Result)
            return evalInt(RetValue);
          return paramTerm(L);
        },
        F);
  }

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
        if (isInvField(F)) {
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
  bool proveInvWrite(const Expr *E, Failure &F) {
    InvWriteInfo W = invWriteOf(E);
    if (W.Element)
      return proveElementWrite(E, W, F);
    QualType FT = W.FD->getType();
    const VarDecl *Root = nullptr;
    std::optional<std::string> Key = pathKey(W.ME, Root);
    std::string Prefix =
        Key ? Key->substr(0, Key->size() - fieldKey(W.Self).size()) : "";
    if (Key)
      Key = Prefix + fieldKey(W.FD);
    // The object's fields before the write: its path variables, or fresh
    // values that satisfy the invariant.
    auto Before = [&](const CLeaf &L) -> Term {
      if (L.K != CLeaf::Field)
        return {};
      if (Key)
        return Term::var(
            pathVar(Prefix + fieldKey(L.FD), L.FD->getType(), Root, L.FD));
      auto It = FieldTemps.find({E, L.FD});
      return Term::var(It != FieldTemps.end() ? It->second
                                              : fieldTemp(E, L.FD));
    };
    const CCond &C = invariant(W.FD->getParent());
    if (Key) {
      assumeInvariantAt(*Key, W.FD, Root);
    } else {
      for (const CCmp &Cmp : C)
        for (const CAtom &A : Cmp.Atoms)
          for (const CLeaf *L : {&A.X, &A.Y})
            if (L->K == CLeaf::Field)
              fieldTemp(E, L->FD);
      assumeCond(C, Before);
    }
    CLeaf Self;
    Self.K = CLeaf::Field;
    Self.FD = W.FD;
    Term Old = Before(Self);
    if (isa<CallExpr>(E)) {
      return proveCond(
          C,
          [&](const CLeaf &L) -> Term {
            return llvm::is_contained(W.Counts, L.FD) ? Term::cst(0)
                                                      : Before(L);
          },
          F, &Self);
    }
    Term New = valueAfterWrite(E, Old, FT);
    return proveCond(
        C,
        [&](const CLeaf &L) -> Term { return L.FD == W.FD ? New : Before(L); },
        F, &Self);
  }
  bool proveElementWrite(const Expr *E, const InvWriteInfo &W, Failure &F) {
    CLeaf Each;
    Each.K = CLeaf::Each;
    Each.FD = W.FD;
    Term New =
        valueAfterWrite(E, elementRead(W.Element, W.FD), W.Element->getType());
    return proveCond(
        invariant(W.FD->getParent()),
        [&](const CLeaf &L) -> Term { return L == Each ? New : Term(); }, F,
        &Each);
  }
  Term valueAfterWrite(const Expr *E, Term Old, QualType FT) {
    Term New;
    if (const auto *UO = dyn_cast<UnaryOperator>(E)) {
      New = addTerms(Old, Term::cst(UO->isIncrementOp() ? 1 : -1));
    } else {
      const auto *BO = cast<BinaryOperator>(E);
      if (BO->getOpcode() == BO_Assign)
        return evalInt(BO->getRHS());
      const auto *CAO = cast<CompoundAssignOperator>(BO);
      if (Ctx.hasSameUnqualifiedType(CAO->getComputationLHSType(), FT) ||
          fits(Old, CAO->getComputationLHSType()))
        New = binop(BO->getOpcode(), Old, evalInt(BO->getRHS()),
                    CAO->getComputationResultType(), BO);
    }
    if (New.Known && !fits(New, FT))
      return Term();
    return New;
  }

  /// The named fields of RD in the order an initializer list holds them.
  static llvm::SmallVector<const FieldDecl *, 8>
  initFields(const RecordDecl *RD) {
    llvm::SmallVector<const FieldDecl *, 8> Fs;
    for (const FieldDecl *F : RD->fields())
      if (!F->isUnnamedBitField())
        Fs.push_back(F);
    return Fs;
  }
  bool zeroOk(QualType T, Failure &F) {
    if (const RecordDecl *RD = safeCInvariantZeroFails(Ctx, T)) {
      F.ZeroRecord = RD;
      return false;
    }
    return true;
  }
  bool proveInvInit(const InitListExpr *ILE, Failure &F) {
    if (ILE->isTransparent())
      return true;
    for (const Expr *I : ILE->inits())
      if (isa<ImplicitValueInitExpr>(I) && !zeroOk(I->getType(), F))
        return false;
    if (ILE->hasArrayFiller() && !zeroOk(ILE->getArrayFiller()->getType(), F))
      return false;
    const RecordDecl *RD = ILE->getType()->getAsRecordDecl();
    if (!RD || RD->isUnion())
      return true;
    auto Fs = initFields(RD);
    if (ILE->getNumInits() > Fs.size())
      return false;
    for (unsigned I = ILE->getNumInits(); I < Fs.size(); ++I)
      if (!zeroOk(Fs[I]->getType(), F))
        return false;
    const CCond &C = invariant(RD);
    using ElementValues = llvm::SmallVector<std::pair<const Expr *, Term>, 4>;
    llvm::SmallDenseMap<const FieldDecl *, ElementValues, 1> Elements;
    unsigned Passes = 1;
    for (unsigned J = 0; J < Fs.size(); ++J) {
      if (!isEachField(Fs[J]))
        continue;
      ElementValues &Vs = Elements[Fs[J]];
      const Expr *Init = J < ILE->getNumInits() ? ILE->getInit(J) : nullptr;
      const auto *List = dyn_cast_or_null<InitListExpr>(Init);
      if (Init && !List && !isa<ImplicitValueInitExpr>(Init))
        Vs.push_back({Init, Term()});
      if (List) {
        for (const Expr *X : List->inits())
          if (isa<ImplicitValueInitExpr>(X))
            Vs.push_back({nullptr, Term::cst(0)});
          else
            Vs.push_back({X, evalInt(X)});
        const Expr *Filler = List->getArrayFiller();
        if (Filler && !isa<ImplicitValueInitExpr>(Filler))
          Vs.push_back({Filler, evalInt(Filler)});
      }
      const ConstantArrayType *CAT =
          Ctx.getAsConstantArrayType(Fs[J]->getType());
      if (Vs.empty() ||
          (List && (!CAT || CAT->getSize().ugt(List->getNumInits()))))
        Vs.push_back({nullptr, Term::cst(0)});
      Passes = std::max<unsigned>(Passes, Vs.size());
    }
    for (unsigned K = 0; K < Passes; ++K)
      if (!proveCond(
              C,
              [&](const CLeaf &L) -> Term {
                if (L.K == CLeaf::Each) {
                  const ElementValues &Vs = Elements.find(L.FD)->second;
                  const auto &[Src, Value] =
                      Vs[std::min<size_t>(K, Vs.size() - 1)];
                  F.Element = Src;
                  return Value;
                }
                if (L.K != CLeaf::Field)
                  return {};
                unsigned I = llvm::find(Fs, L.FD) - Fs.begin();
                if (I >= ILE->getNumInits() ||
                    isa<ImplicitValueInitExpr>(ILE->getInit(I)))
                  return Term::cst(0);
                return evalInt(ILE->getInit(I));
              },
              F))
        return false;
    return true;
  }

  std::optional<SourceLocation> reportContract(const Obligation &O,
                                               const Failure &F);
  std::string renderCond(const Expr *E, ContractOwner Owner, SafeCContractKind K,
                         llvm::function_ref<std::string(const CLeaf &)> Leaf,
                         bool Negate);
  std::string checkFor(const CCmp &Cmp, unsigned Atom, ContractOwner Owner,
                       SafeCContractKind K,
                       llvm::function_ref<std::string(const CLeaf &)> Leaf);

  //===--- Integer types
  //---------------------------------------------------===//

  /// The range of T, each end absent when it is beyond what facts hold.
  std::pair<std::optional<int64_t>, std::optional<int64_t>>
  typeRange(QualType T) const {
    if (T.isNull())
      return {std::nullopt, std::nullopt};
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

  /// T provably lies within Ty's range.
  bool fits(Term T, QualType Ty) {
    if (!T.Known)
      return false;
    auto [Lo, Hi] = typeRange(Ty);
    if (!Lo && !Ty->isSignedIntegerOrEnumerationType())
      Lo = 0;
    if (Lo && !proveLE(Term::cst(*Lo), T, 0))
      return false;
    if (Hi)
      return proveLE(T, Term::cst(*Hi), 0);
    // A type too wide for facts: T fits if it is at most a variable whose own
    // type is no wider.
    // A scaled value fits if its bounds, scaled, stay within what facts hold
    // (2^61, well inside a 64-bit type); a bound alone says nothing of
    // 1000 * x for x below 2^60.
    if (T.V == Zero)
      return true;
    if (T.S == 1 && T.C < 0 && Ty->isSignedIntegerOrEnumerationType() &&
        !proveLE(Term::cst(-Big - 1), T, 0))
      return false;
    if (T.S != 1) {
      auto U = St->ub(T.V), L = St->lb(T.V);
      int64_t M;
      return U && !mulOv(*U, T.S, M) && !addOv(M, T.C, M) &&
             (!Ty->isSignedIntegerOrEnumerationType() ||
              (L && !mulOv(*L, T.S, M) && !addOv(M, T.C, M)));
    }
    if (T.C <= 0 && !Vars[T.V].Ty.isNull() && maxWithin(Vars[T.V].Ty, Ty))
      return true;
    if (St->ub(T.V) ||
        proveLE(T.C <= 0 ? Term::var(T.V) : T, Term::cst(Big), 0))
      return true;
    llvm::SmallVector<VarId, 4> Above;
    for (auto &[K, C] : St->D)
      if (State::fst(K) == T.V)
        Above.push_back(State::snd(K));
    if (auto It = Deps.find(T.V); It != Deps.end())
      for (auto [Dv, C] : It->second) {
        const DerivedInfo &I = DerivedOf.find(Dv)->second;
        Above.push_back(I.X == T.V ? I.Y : I.X);
      }
    return llvm::any_of(Above, [&](VarId Y) {
      return Y != Zero && !Vars[Y].Ty.isNull() && maxWithin(Vars[Y].Ty, Ty) &&
             proveLE(T, Term::var(Y), 0);
    });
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
  bool maxWithin(QualType A, QualType B) const {
    if (!A->isSignedIntegerOrEnumerationType() &&
        B->isSignedIntegerOrEnumerationType())
      return Ctx.getIntWidth(A) < Ctx.getIntWidth(B);
    return Ctx.getIntWidth(A) <= Ctx.getIntWidth(B);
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
        for (auto &[Key, C] : St->D)
          if (State::fst(Key) == V)
            Push(State::snd(Key));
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
    if (!TT.Known || TT.V == Zero) {
      TT = Term::var(tempFor(Key, Ty));
      int64_t C;
      if (L.V == Zero && R.S == 1 && R.V != Zero && R.V != TT.V &&
          !addOv(L.C, -R.C, C)) {
        Term Sum = Term::var(derived(TT.V, R.V, 1));
        assertLE(Sum, Term::cst(C), 0);
        assertLE(Term::cst(C), Sum, 0);
      }
    }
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
    auto Difference = [&](VarId V) -> const DerivedInfo * {
      auto It = DerivedOf.find(V);
      return It != DerivedOf.end() && It->second.CY == -1 &&
                     It->second.X != It->second.Y
                 ? &It->second
                 : nullptr;
    };
    if (B.V == Zero) {
      St->addLE(A.V, Zero, floorDiv(R, A.S));
      if (const DerivedInfo *I = Difference(A.V))
        St->addLE(I->X, I->Y, floorDiv(R, A.S));
      return;
    }
    if (A.V == Zero) {
      // B.S*y >= -R
      St->addLE(Zero, B.V, floorDiv(R, B.S));
      if (const DerivedInfo *I = Difference(B.V))
        St->addLE(I->Y, I->X, floorDiv(R, B.S));
      return;
    }
    if (A.S == B.S && A.V != B.V) {
      St->addLE(A.V, B.V, floorDiv(R, A.S));
      for (VarId V : {A.V, B.V})
        if (const DerivedInfo *I = Difference(V)) {
          if (auto Lo = St->lb(V))
            St->addLE(I->Y, I->X, -*Lo);
          if (auto Hi = St->ub(V))
            St->addLE(I->X, I->Y, *Hi);
        }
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
    if ((A.V == Zero || A.S == 1) && (B.V == Zero || B.S == 1) && A.V != B.V)
      for (const auto &[Key, C1] : St->D) {
        VarId M = State::snd(Key);
        if (State::fst(Key) != A.V || M == B.V)
          continue;
        int64_t Path;
        if (auto C2 = St->get(M, B.V); C2 && !addOv(C1, *C2, Path) && Path <= R)
          return true;
      }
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
          ME->getType().isVolatileQualified() || FD->getType()->isAtomicType())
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

  std::optional<std::string> storageKey(const Expr *L) {
    if (!L)
      return std::nullopt;
    L = L->IgnoreParens();
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(L))
      L = OVE->getSourceExpr()->IgnoreParens();
    if (const auto *UO = dyn_cast<UnaryOperator>(L);
        UO && UO->getOpcode() == UO_Deref) {
      const VarDecl *VD = localDecl(UO->getSubExpr()->IgnoreParenImpCasts());
      if (!isLocal(VD))
        return std::nullopt;
      return "*" + llvm::utohexstr(uintptr_t(VD));
    }
    if (const auto *DRE = dyn_cast<DeclRefExpr>(L)) {
      const auto *VD = dyn_cast<VarDecl>(DRE->getDecl());
      if (!isLocal(VD))
        return std::nullopt;
      return llvm::utohexstr(uintptr_t(VD));
    }
    const VarDecl *Root = nullptr;
    return pathKey(L, Root);
  }

  /// The variable that holds an integer local, or a path of fields from one,
  /// when the state keeps facts on it.
  std::optional<VarId> keptVar(const Expr *L) {
    if (const auto *DRE = dyn_cast<DeclRefExpr>(L)) {
      const auto *VD = dyn_cast<VarDecl>(DRE->getDecl());
      std::optional<VarId> V = VD ? intVar(VD) : std::nullopt;
      if (V)
        addRange(*V, VD->getType());
      return V;
    }
    if (!isa<MemberExpr>(L) || !L->getType()->isIntegralOrEnumerationType())
      return std::nullopt;
    const VarDecl *Root = nullptr;
    auto K = pathKey(L, Root);
    if (!K)
      return std::nullopt;
    const auto *FD = dyn_cast<FieldDecl>(cast<MemberExpr>(L)->getMemberDecl());
    VarId V = pathVar(*K, L->getType(), Root, FD);
    if (FD)
      assumeInvariantAt(*K, FD, Root);
    return V;
  }
  /// The current value of an integer lvalue.
  Term evalLValue(const Expr *L) {
    L = L->IgnoreParens();
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(L))
      return evalLValue(OVE->getSourceExpr());
    if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(L))
      if (const auto *ME =
              dyn_cast<MemberExpr>(ASE->getBase()->IgnoreParenImpCasts()))
        if (const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
            FD && isEachField(FD)) {
          const VarDecl *Root = nullptr;
          if (pathKey(ME, Root))
            return elementRead(ASE, FD);
        }
    if (isa<DeclRefExpr>(L) || (isa<MemberExpr>(L) &&
                                 L->getType()->isIntegralOrEnumerationType())) {
      if (auto V = keptVar(L))
        return Term::var(*V);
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
    } else if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(L);
               ASE && L->getType()->isIntegralOrEnumerationType() &&
               L->getType().isConstQualified() &&
               !L->getType().isVolatileQualified()) {
      const auto *DRE =
          dyn_cast<DeclRefExpr>(ASE->getBase()->IgnoreParenImpCasts());
      const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
      if (VD && VD->hasGlobalStorage() && !VD->isWeak()) {
        auto [It, New] = TableRanges.try_emplace(VD);
        if (New)
          It->second = [&]() -> std::optional<std::pair<int64_t, int64_t>> {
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
              if (X.isSigned() ? X.getSignificantBits() > 62
                               : X.getActiveBits() > 61)
                return std::nullopt;
              Include(X.isSigned() ? X.getSExtValue()
                                   : int64_t(X.getZExtValue()));
            }
            if (CAT->getSize().ugt(ILE->getNumInits()))
              Include(0);
            if (!Lo)
              return std::nullopt;
            return std::make_pair(*Lo, *Hi);
          }();
        if (const auto &Range = It->second) {
          Term T = rangeTemp(L, L->getType());
          assertLE(Term::cst(Range->first), T, 0);
          assertLE(T, Term::cst(Range->second), 0);
          return T;
        }
      }
    }
    return rangeTemp(L, L->getType());
  }

  Term evalInt(const Expr *E) {
    E = E->IgnoreParens();
    QualType Ty = E->getType();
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
    // check; the value is the call's, which may carry a _Post.
    if (const auto *BCE = dyn_cast<BoundsCheckExpr>(E);
        BCE && isa<CallExpr>(BCE->getGuardedExpr()->IgnoreParens()))
      return evalInt(BCE->getGuardedExpr());
    if (!Ty->isIntegralOrEnumerationType())
      return {};
    if (Unsequenced.count(E))
      return rangeTemp(E, Ty);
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
        if (auto It = HeldIncs.find(UO); It != HeldIncs.end())
          return Term::var(It->second.Old);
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
        return binop(BO->getOpcode(), evalInt(BO->getLHS()),
                     evalInt(BO->getRHS()), Ty, E);
      }
    }
    // strlen of a local string: the length its to-indexable bounds have.
    if (const auto *CE = dyn_cast<CallExpr>(E)) {
      const FunctionDecl *FD = CE->getDirectCallee();
      if (FD && FD->getIdentifier() && FD->getName() == "strlen" &&
          CE->getNumArgs() == 1 &&
          safeCLibcWrites(Ctx, FD) == SafeCLibcWrites::Nothing)
        if (auto L = strLenOf(CE->getArg(0)))
          return Term::var(*L);
      if (FD && FD->getIdentifier() && FD->getName() == "strlen" &&
          CE->getNumArgs() == 1 &&
          safeCLibcWrites(Ctx, FD) == SafeCLibcWrites::Nothing) {
        const Expr *A = stripOpaque(CE->getArg(0));
        if (const auto *TFI = dyn_cast<TerminatedByFromIndexableExpr>(A)) {
          PtrVal P = evalPtr(TFI->getPointer());
          Term R = rangeTemp(E, Ty);
          if (Term End = addTerms(P.Off, R);
              End.Known && R.Known && proveTerminated(P))
            assertLE(End, P.Nul, 0);
          return R;
        }
      }
    }
    // A call whose _Post the call's transfer recorded.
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
    case BO_Shl:
    case BO_ShlAssign: {
      // c << n for a constant c >= 0 is in [c << lo, c << hi] when n is in
      // [lo, hi] and c << hi stays below the type's maximum.
      VarId T = tempFor(Key, Ty);
      addRange(T, Ty);
      if (!L.isConst() || L.C < 0 || !R.Known || R.V == Zero || R.S != 1)
        return Term::var(T);
      auto Lo = St->lb(R.V), Hi = St->ub(R.V);
      int64_t NLo, NHi;
      if (!Lo || !Hi || addOv(*Lo, R.C, NLo) || addOv(*Hi, R.C, NHi) ||
          NLo < 0 || NHi >= 62 || (L.C >> (62 - NHi)) != 0 ||
          (L.C << NHi) > typeMax(Ty))
        return Term::var(T);
      assertLE(Term::cst(L.C << NLo), Term::var(T), 0);
      assertLE(Term::var(T), Term::cst(L.C << NHi), 0);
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
        int64_t Divisor = !R.isConst()  ? 0
                          : Div         ? R.C
                          : R.C < 63 && Ty->isIntegerType() &&
                                  uint64_t(R.C) < Ctx.getIntWidth(Ty)
                              ? int64_t(1) << R.C
                              : 0;
        if (Divisor > 0 && L.Known && L.V != Zero)
          if (auto U = St->ub(L.V)) {
            int64_t M;
            if (!mulOv(*U, L.S, M) && !addOv(M, L.C, M))
              assertLE(Term::var(T), Term::cst(floorDiv(M, Divisor)), 0);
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
          P.Base = ghost(GhostBase, VD);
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
    if (const VarDecl *VD = byteArray(A))
      P.Nul = Term::var(ghost(GhostNul, VD));
    if (const auto *DRE = dyn_cast<DeclRefExpr>(A))
      if (const auto *VD = dyn_cast<VarDecl>(DRE->getDecl()))
        P.Base = ghost(GhostBase, VD);
    return P;
  }
  std::optional<int64_t> zeroInInit(const VarDecl *VD) {
    const ConstantArrayType *CAT = Ctx.getAsConstantArrayType(VD->getType());
    if (!CAT || sizeOf(CAT->getElementType()) != 1 || !VD->getInit() ||
        !VD->hasLocalStorage())
      return std::nullopt;
    int64_t N = int64_t(CAT->getZExtSize());
    const Expr *Init = VD->getInit()->IgnoreParenImpCasts();
    if (const auto *IL = dyn_cast<InitListExpr>(Init)) {
      if (IL->getNumInits() == 1)
        if (const auto *SL =
                dyn_cast<StringLiteral>(IL->getInit(0)->IgnoreParenImpCasts()))
          Init = SL;
    }
    if (const auto *SL = dyn_cast<StringLiteral>(Init)) {
      int64_t L = int64_t(SL->getLength());
      return L < N ? std::optional<int64_t>(L) : std::nullopt;
    }
    const auto *IL = dyn_cast<InitListExpr>(Init);
    if (!IL)
      return std::nullopt;
    for (unsigned I = 0; I < IL->getNumInits(); ++I)
      if (auto C = constant(IL->getInit(I)); C && *C == 0)
        return int64_t(I);
    int64_t Given = int64_t(IL->getNumInits());
    return Given < N ? std::optional<int64_t>(Given) : std::nullopt;
  }
  const VarDecl *byteArray(const Expr *A) {
    const auto *DRE = dyn_cast<DeclRefExpr>(A->IgnoreParens());
    const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
    const ConstantArrayType *CAT =
        VD ? Ctx.getAsConstantArrayType(VD->getType()) : nullptr;
    return CAT && sizeOf(CAT->getElementType()) == 1 ? VD : nullptr;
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
      if (safeCIsWidePointer(UO->getSubExpr()->getType()))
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
  /// __single pointers, the smallest element any of them names; the void
  /// pointer '__unsafe_forge_single' makes names none, and the type it is
  /// cast to is the one its __unsafe code vouches for.
  PtrVal singleVal(const Expr *E) {
    PtrVal P;
    int64_t Sz = 0;
    while (true) {
      QualType T = E->getType();
      if (!T->isSinglePointerType() || T->isBoundsAttributedType())
        return P;
      int64_t S1 = pointeeSize(T);
      if (!S1) {
        if (Sz && isa<ForgePtrExpr>(E->IgnoreParens()))
          break;
        return P;
      }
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
    P.Known = true;
    P.Off = Term{true, ghost(GhostOff, VD), U, 0};
    P.Cnt = Term{true, ghost(GhostCnt, VD), U, 0};
    P.Nul = Term{true, ghost(GhostNul, VD), U, 0};
    P.CountElem = U;
    // Two reads of the variable in one state have the same lower bound.
    P.Root = VD;
    P.Base = ghost(GhostBase, VD);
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
        !safec::isWrittenByLibrary(Ctx, FD))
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
    // checks it.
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
    if (const auto *CO = dyn_cast<ConditionalOperator>(E))
      if (auto It = CondVars.find(CO); It != CondVars.end() && It->second.Cnt) {
        P.Known = true;
        P.Off = Term::var(It->second.V);
        P.Cnt = Term::var(It->second.Cnt);
        P.Base = It->second.Base;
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
    if (const auto *BCE = dyn_cast<BoundsCheckExpr>(E);
        BCE && isa<CallExpr>(BCE->getGuardedExpr()->IgnoreParens()))
      return evalPtr(BCE->getGuardedExpr());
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
    if (const auto *FP = dyn_cast<ForgePtrExpr>(E))
      if (const Expr *Size = FP->getSize()) {
        Term N = evalInt(Size);
        if (!N.Known)
          return P;
        P.Known = true;
        P.Off = Term::cst(0);
        P.Cnt = N;
        P.CountText = text(Size);
        P.CountElem = 1;
        P.Root = FP;
        return P;
      }
    if (const auto *PPE = dyn_cast<BoundsSafetyPointerPromotionExpr>(E)) {
      P = promotion(PPE);
      if (const auto *DRE = dyn_cast<DeclRefExpr>(stripOpaque(PPE->getPointer())))
        if (const auto *PV = dyn_cast<ParmVarDecl>(DRE->getDecl());
            PV && P.Known && !Col.ParamWrites.count(PV))
          P.Base = ghost(GhostBase, PV);
      if (const VarDecl *VD = bytesOf(PPE->getPointer());
          VD && !isPtrVar(VD) && !Ctx.getAsConstantArrayType(VD->getType()) &&
          isa<DeclRefExpr>(stripOpaque(PPE->getPointer())) &&
          P.Known && P.Off.isConst() && P.Off.C == 0)
        P.Nul = Term::var(ghost(GhostNul, VD));
      return P;
    }
    if (const auto *CE = dyn_cast<CallExpr>(E))
      if (const FunctionDecl *FD = CE->getDirectCallee();
          FD && llvm::any_of(contracts(FD).PostTerminated, [](const CLeaf &L) {
            return L.K == CLeaf::Result;
          })) {
        CallFrame &Fr = callFrame(CE);
        P.Known = true;
        P.Off = Term::var(Fr.Off);
        P.Cnt = Term::var(Fr.Cnt);
        P.Nul = Term::var(Fr.Nul);
        P.CountElem = 1;
        P.Root = CE;
        return P;
      }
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
        if (safeCIsWidePointer(CE->getSubExpr()->getType()) ||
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
      if (UO->isPostfix() && ExactIncs.count(UO))
        if (const auto *DRE =
                dyn_cast<DeclRefExpr>(UO->getSubExpr()->IgnoreParens()))
          if (const auto *VD = dyn_cast<VarDecl>(DRE->getDecl());
              VD && isPtrVar(VD)) {
            P = readPtrVar(VD);
            int64_t Step = UO->isIncrementOp() ? pointeeSize(VD->getType())
                                               : -pointeeSize(VD->getType());
            P.Off = sub(P.Off, Term::cst(Step));
            P.Known = P.Known && P.Off.Known;
            return P;
          }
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

  static constexpr char NullPointerRoot = 0;
  /// One end of a pointer comparison in a bounds check: a position in bytes
  /// from the lower bound of the value Root.
  Term position(const Expr *E, const void *&Root, PtrVal *Of = nullptr) {
    while (true) {
      E = E->IgnoreParens();
      const auto *CE = dyn_cast<CastExpr>(E);
      if (!CE ||
          (CE->getCastKind() != CK_BoundsSafetyPointerCast &&
           CE->getCastKind() != CK_BitCast && CE->getCastKind() != CK_NoOp))
        break;
      E = CE->getSubExpr();
    }
    if (E->isNullPointerConstant(Ctx, Expr::NPC_ValueDependentIsNotNull) !=
        Expr::NPCK_NotNull) {
      Root = &NullPointerRoot;
      return Term::cst(0);
    }
    if (const auto *GB = dyn_cast<GetBoundExpr>(E)) {
      PtrVal P = evalPtr(GB->getSubExpr());
      Root = P.Root;
      if (Of)
        *Of = P;
      if (!P.Known)
        return {};
      return GB->getBoundKind() == GetBoundExpr::BK_Upper ? P.Cnt
                                                          : Term::cst(0);
    }
    PtrVal P = evalPtr(E);
    Root = P.Root;
    if (Of)
      *Of = P;
    return P.Known ? P.Off : Term();
  }

  /// The positions of two pointers, from one lower bound: both read the same
  /// value, or both are set from the same lower bound and lie between it and
  /// their upper bounds, where a position is the address less the lower
  /// bound (no arithmetic wrapped around the address space to reach it).
  bool positions(const Expr *L, const Expr *R, Term &PL, Term &PR,
                 const void *&Root) {
    const void *RR = nullptr;
    PtrVal VL, VR;
    PL = position(L, Root, &VL);
    PR = position(R, RR, &VR);
    if (Root && Root == RR)
      return true;
    auto Within = [&](Term At, const PtrVal &V) {
      return At.Known && V.Known && proveLE(Term::cst(0), At, 0) &&
             proveLE(At, V.Cnt, 0);
    };
    return VL.Base && VR.Base &&
           proveLE(Term::var(*VL.Base), Term::var(*VR.Base), 0) &&
           proveLE(Term::var(*VR.Base), Term::var(*VL.Base), 0) &&
           Within(PL, VL) && Within(PR, VR);
  }

  Term ptrDiff(const BinaryOperator *BO) {
    const void *Root = nullptr;
    Term A, B;
    bool Same = positions(BO->getLHS(), BO->getRHS(), A, B, Root);
    int64_t Es = pointeeSize(BO->getLHS()->getType());
    if (!Same || !Es || !A.Known || !B.Known)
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

  /// Whether E is 0 or 1: a comparison, a logical operator, '!', or '&' or
  /// '|' of two such.
  static bool truthValued(const Expr *E) {
    E = E->IgnoreParenImpCasts();
    if (const auto *U = dyn_cast<UnaryOperator>(E))
      return U->getOpcode() == UO_LNot;
    const auto *B = dyn_cast<BinaryOperator>(E);
    if (!B)
      return false;
    if (B->getOpcode() == BO_And || B->getOpcode() == BO_Or)
      return truthValued(B->getLHS()) && truthValued(B->getRHS());
    return B->isComparisonOp() || B->isLogicalOp();
  }

  /// Where E being Truth shows a local is not 0: that local.
  static const VarDecl *flagShownNonZero(const Expr *E, bool Truth) {
    E = E->IgnoreParenImpCasts();
    if (const auto *BO = dyn_cast<BinaryOperator>(E);
        BO && (BO->getOpcode() == BO_NE || BO->getOpcode() == BO_EQ) &&
        Truth == (BO->getOpcode() == BO_NE)) {
      const Expr *L = BO->getLHS()->IgnoreParenImpCasts();
      const Expr *R = BO->getRHS()->IgnoreParenImpCasts();
      if (isa<IntegerLiteral>(L))
        std::swap(L, R);
      if (const auto *IL = dyn_cast<IntegerLiteral>(R); !IL || IL->getValue() != 0)
        return nullptr;
      E = L;
    } else if (!Truth) {
      return nullptr;
    }
    const auto *DRE = dyn_cast<DeclRefExpr>(E);
    return DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
  }

  /// Records what E being Truth says.
  void assume(const Expr *E, bool Truth) {
    E = E->IgnoreParens();
    if (const VarDecl *Flag = flagShownNonZero(E, Truth))
      if (auto X = intVar(Flag))
        meetGuard(*X);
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
    if (const auto *CE = dyn_cast<CallExpr>(E);
        CE && CE->getNumArgs() >= 1 &&
        (CE->getBuiltinCallee() == Builtin::BI__builtin_expect ||
         CE->getBuiltinCallee() ==
             Builtin::BI__builtin_expect_with_probability))
      return assume(CE->getArg(0), Truth);
    if (const auto *BO = dyn_cast<BinaryOperator>(E)) {
      BinaryOperatorKind Op = BO->getOpcode();
      if (Op == BO_EQ || Op == BO_NE)
        for (auto [B, Z] : {std::pair(BO->getLHS(), BO->getRHS()),
                            {BO->getRHS(), BO->getLHS()}}) {
          const Expr *Inner = B->IgnoreParenImpCasts();
          auto C = constant(Z);
          if (C && *C == 0 && truthValued(Inner))
            return assume(Inner, (Op == BO_NE) == Truth);
        }
      if (Op == BO_LAnd || Op == BO_LOr ||
          ((Op == BO_And || Op == BO_Or) && truthValued(BO))) {
        if ((Op == BO_LAnd || Op == BO_And) == Truth) {
          assume(BO->getLHS(), Truth);
          assume(BO->getRHS(), Truth);
        }
        return;
      }
      if (Op == BO_Comma)
        return assume(BO->getRHS(), Truth);
      if (BO->isComparisonOp()) {
        if (BO->getLHS()->getType()->isPointerType() &&
            (Op == BO_EQ || Op == BO_NE))
          for (auto [P, Other] : {std::pair(BO->getLHS(), BO->getRHS()),
                                  {BO->getRHS(), BO->getLHS()}})
            if (Other->isNullPointerConstant(
                    Ctx, Expr::NPC_ValueDependentIsNotNull) !=
                    Expr::NPCK_NotNull &&
                (Op == BO_NE) == Truth)
              assumeNonZeroResult(P);
        Term L, R;
        bool Positions = BO->getLHS()->getType()->isPointerType() &&
                         BO->getRHS()->getType()->isPointerType();
        if (Positions) {
          const void *Root = nullptr;
          if (!positions(BO->getLHS(), BO->getRHS(), L, R, Root) ||
              Root == &NullPointerRoot)
            return;
        } else if (!BO->getLHS()->getType()->isIntegralOrEnumerationType() ||
                   !BO->getRHS()->getType()->isIntegralOrEnumerationType()) {
          return;
        } else {
          L = evalInt(BO->getLHS());
          R = evalInt(BO->getRHS());
        }
        if (!Truth)
          Op = BinaryOperator::negateComparisonOp(Op);
        if (!Positions)
          for (auto [H, Other] :
               {std::pair(BO->getLHS(), R), {BO->getRHS(), L}}) {
            if (auto Head = headOf(H);
                Head && Other.isConst() &&
                ((Op == BO_NE && Other.C == 0) ||
                 (Op == BO_EQ && Other.C != 0)))
              St->setNonTerm(std::move(*Head));
            if (Op == BO_EQ && Other.isConst() && Other.C == 0) {
              zeroElement(H);
              zeroAt(H);
            }
            if (Other.isConst() && ((Op == BO_NE && Other.C == 0) ||
                                    (Op == BO_EQ && Other.C != 0))) {
              nonZeroAt(H);
              assumeNonZeroResult(H);
            }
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
    if (E->getType()->isPointerType() && Truth)
      assumeNonZeroResult(E);
    if (!E->getType()->isIntegralOrEnumerationType())
      return;
    if (auto Head = headOf(E); Head && Truth)
      St->setNonTerm(std::move(*Head));
    if (Truth) {
      nonZeroAt(E);
      assumeNonZeroResult(E);
    } else {
      zeroAt(E);
    }
    Term T = evalInt(E);
    if (Truth)
      assumeNE(T, Term::cst(0));
    else {
      assertLE(T, Term::cst(0), 0);
      assertLE(Term::cst(0), T, 0);
    }
  }
  struct ByteAt {
    VarId Nul;
    Term At;
    PtrVal P;
  };
  std::optional<ByteAt> byteAt(const Expr *E) {
    E = E->IgnoreParens();
    while (const auto *CE = dyn_cast<CastExpr>(E)) {
      if (CE->getCastKind() != CK_LValueToRValue &&
          (CE->getCastKind() != CK_IntegralCast ||
           Ctx.getIntWidth(CE->getType()) <
               Ctx.getIntWidth(CE->getSubExpr()->getType())))
        return std::nullopt;
      E = CE->getSubExpr()->IgnoreParens();
    }
    const Expr *Base = nullptr;
    Term I = Term::cst(0);
    if (const auto *UO = dyn_cast<UnaryOperator>(E);
        UO && UO->getOpcode() == UO_Deref)
      Base = UO->getSubExpr();
    else if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(E)) {
      Base = ASE->getBase();
      I = evalInt(ASE->getIdx());
    }
    if (!Base || sizeOf(E->getType()) != 1 || !I.Known)
      return std::nullopt;
    const Expr *Head = Base->IgnoreParenImpCasts();
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(Head))
      Head = OVE->getSourceExpr()->IgnoreParenImpCasts();
    const auto *DRE = dyn_cast<DeclRefExpr>(Head);
    const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
    if (!VD)
      return std::nullopt;
    if (isPtrVar(VD)) {
      auto U = St->Unit.find(VD);
      if (U == St->Unit.end() || U->second != 1)
        return std::nullopt;
    } else if (!byteArray(Head) &&
               !(isLocal(VD) && VD->getType()->getAs<CountAttributedType>() &&
                 sizeOf(VD->getType()->getPointeeType()) == 1)) {
      return std::nullopt;
    }
    PtrVal P = evalPtr(Base);
    Term At = add(P.Off, I);
    if (!P.Known || P.Null || !At.Known)
      return std::nullopt;
    return ByteAt{ghost(GhostNul, VD), At, P};
  }
  void zeroAt(const Expr *E) {
    auto B = byteAt(E);
    if (!B || !proveLE(Term::cst(0), B->At, 0) ||
        !proveLE(B->At, B->P.Cnt, -1) ||
        proveLE(B->At, Term::var(B->Nul), 0))
      return;
    Term At = snapshot(B->At, 0), Cnt = snapshot(B->P.Cnt, 1);
    St->kill(B->Nul);
    assertLE(At, Term::var(B->Nul), 0);
    assertLE(Term::var(B->Nul), Cnt, -1);
    assertLE(Term::cst(0), Term::var(B->Nul), 0);
    dropSnapshots();
  }
  void nonZeroAt(const Expr *E) {
    if (auto B = byteAt(E); B && proveLE(B->At, Term::var(B->Nul), 0))
      assertLE(B->At, Term::var(B->Nul), -1);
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
    auto Head = terminatedOf(P);
    return Head && St->nonTerm(*Head);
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
  static bool paramIsConst(const CallExpr *CE, unsigned I) {
    const auto *FPT = CE->getCallee()
                          ->getType()
                          ->getPointeeOrArrayElementType()
                          ->getAs<FunctionProtoType>();
    return FPT && I < FPT->getNumParams() &&
           FPT->getParamType(I)->isPointerType() &&
           FPT->getParamType(I)->getPointeeType().isConstQualified();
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
  /// The null-terminated pointer p when E reads its current element ('*p' or
  /// 'p[0]', converted only to a type that keeps every value), as NonTerm
  /// keys it.
  std::optional<std::pair<std::string, const VarDecl *>>
  headOf(const Expr *E) {
    E = E->IgnoreParens();
    while (const auto *CE = dyn_cast<ImplicitCastExpr>(E)) {
      if (CE->getCastKind() != CK_LValueToRValue &&
          (CE->getCastKind() != CK_IntegralCast ||
           Ctx.getIntWidth(CE->getType()) <
               Ctx.getIntWidth(CE->getSubExpr()->getType())))
        return std::nullopt;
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
      return std::nullopt;
    return terminatedOf(Base);
  }
  /// P, a local null-terminated pointer or a pointer field of a path through
  /// a local pointer, as NonTerm keys it.
  std::optional<std::pair<std::string, const VarDecl *>>
  terminatedOf(const Expr *P) {
    P = P->IgnoreParenImpCasts();
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(P))
      P = OVE->getSourceExpr()->IgnoreParenImpCasts();
    const auto *VTT = P->getType()->getAs<ValueTerminatedType>();
    if (!VTT || !VTT->getTerminatorValue(Ctx).isZero())
      return std::nullopt;
    if (const auto *ME = dyn_cast<MemberExpr>(P)) {
      const VarDecl *Root = nullptr;
      if (auto Key = pathKey(ME, Root);
          Key && Root && Root->getType()->isPointerType())
        return std::pair(std::move(*Key), Root);
      return std::nullopt;
    }
    const auto *DRE = dyn_cast<DeclRefExpr>(P);
    const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
    if (!isLocal(VD))
      return std::nullopt;
    return std::pair(std::string(), VD);
  }
  /// strlen(p) for a local null-terminated pointer p, while neither p nor
  /// any memory changes: the same calls and stores that end NonTerm end it.
  llvm::DenseMap<const VarDecl *, VarId> StrLen;
  std::optional<VarId> strLenOf(const Expr *P) {
    P = safeCAsWritten(P);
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
    E = safeCAsWritten(E);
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
        CE->getNumArgs() < 3 ||
        safeCLibcWrites(Ctx, FD) != SafeCLibcWrites::Args ||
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
    if (isa<DeclStmt>(S) && unknownWrite(S))
      return dropStrings();
    if (const auto *DS = dyn_cast<DeclStmt>(S)) {
      for (const Decl *Dc : DS->decls())
        if (const auto *VD = dyn_cast<VarDecl>(Dc)) {
          if (VD->hasLocalStorage() && pointerReaches(VD))
            return dropStrings();
          dropString(VD);
        }
      return;
    }
    if (isa<CompoundLiteralExpr>(S) || unknownWrite(S))
      return dropStrings();
    const Expr *LHS = nullptr;
    if (const auto *BO = dyn_cast<BinaryOperator>(S);
        BO && BO->isAssignmentOp())
      LHS = BO->getLHS();
    else if (const auto *UO = dyn_cast<UnaryOperator>(S);
             UO && UO->isIncrementDecrementOp())
      LHS = UO->getSubExpr();
    if (LHS) {
      const VarDecl *VD = localRoot(LHS);
      if (VD && !pointerReaches(VD)) {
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
    SafeCLibcWrites W =
        FD && FD->getBuiltinID() != Builtin::BI__builtin_safec_take
            ? safeCLibcWrites(Ctx, FD)
            : SafeCLibcWrites::Unknown;
    if (W == SafeCLibcWrites::Nothing)
      return;
    bool Arrays = W == SafeCLibcWrites::Unknown;
    for (const Expr *Arg : CE->arguments()) {
      QualType T = safeCAsWritten(Arg)->getType();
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

  /// 'n <= (size_t)(upper - p)', the room a check compares a size with, as
  /// positions: n + p <= upper. A constant
  /// upper bound less a variable offset is no one term ('512 - m'), so the
  /// difference itself is unknown. n is not negative, so a difference at
  /// least n is too, and a conversion no narrower than the difference's
  /// type keeps its value.
  bool proveRoom(const BinaryOperator *BO) {
    if (BO->getOpcode() != BO_LE)
      return false;
    const Expr *Size = BO->getLHS();
    const Expr *Room = BO->getRHS()->IgnoreParens();
    if (!Size->getType()->isUnsignedIntegerOrEnumerationType())
      return false;
    while (const auto *CE = dyn_cast<ImplicitCastExpr>(Room)) {
      if (CE->getCastKind() != CK_IntegralCast ||
          Ctx.getIntWidth(CE->getType()) <
              Ctx.getIntWidth(CE->getSubExpr()->getType()))
        return false;
      Room = CE->getSubExpr()->IgnoreParens();
    }
    const auto *Diff = dyn_cast<BinaryOperator>(Room);
    if (!Diff || Diff->getOpcode() != BO_Sub ||
        !Diff->getLHS()->getType()->isPointerType() ||
        pointeeSize(Diff->getLHS()->getType()) != 1)
      return false;
    const void *Root = nullptr;
    Term Upper, At;
    bool Same = positions(Diff->getLHS(), Diff->getRHS(), Upper, At, Root);
    Term N = evalInt(Size);
    if (!Same || !Upper.Known || !At.Known || !N.Known)
      return false;
    if (!St->Live)
      return true;
    for (bool Expand : {false, true}) {
      Lin F;
      if (linAdd(F, N, 1, Expand) && linAdd(F, At, 1, Expand) &&
          linAdd(F, Upper, -1, Expand) && proveLin(F))
        return true;
    }
    return false;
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
      if (proveRoom(BO))
        return true;
      Term L, R;
      if (BO->getLHS()->getType()->isPointerType()) {
        const void *Root = nullptr;
        if (!positions(BO->getLHS(), BO->getRHS(), L, R, Root))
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

  void killPaths(llvm::function_ref<bool(const VarInfo &)> Pred,
                 KillCause Cause) {
    for (auto &[K, V] : Paths)
      if (Pred(Vars[V])) {
        if (CensusAt)
          CensusKills.push_back(
              {CensusAt, K.str(), InUnsafeCode ? KillCause::Other : Cause});
        killVar(V);
      }
  }
  /// Kills X. A derived variable that reads X dies with it; when another
  /// variable E holds X's value ('at = t->len' before 't->len = need'), the
  /// same sum over E takes its facts first.
  void killVar(VarId X) {
    auto It = Deps.find(X);
    if (It != Deps.end() && St->Live) {
      VarId E = Zero;
      for (auto &[K, C] : St->D)
        if (C == 0 && State::fst(K) == X && State::snd(K) != Zero &&
            St->get(State::snd(K), X) == 0 && !dependsOn(State::snd(K), X)) {
          E = State::snd(K);
          break;
        }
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
    killPaths([&](const VarInfo &I) { return I.Root == VD; },
              KillCause::Other);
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
  /// The path is a field an _Invariant names. Only an lvalue of its struct
  /// (or of one holding it) can write it: its address is never taken, and
  /// no cast, union or 'void *' reaches the struct's bytes as another type
  /// (static-bounds.md, "Invariants: why they are sound").
  bool isInvPath(const VarInfo &I) {
    return I.Field && !I.Deref && isInvField(I.Field);
  }
  /// A store of type T through memory, into what the fresh local Fresh
  /// points to when that is known.
  void killStore(QualType T, const VarDecl *Fresh = nullptr) {
    killNuls();
    killIntStore(T, Fresh);
  }
  using ObjSet = State::ObjSet;
  static bool ownershipChecked() {
    auto &Opts = llvm::cl::getRegisteredOptions();
    auto It = Opts.find("safe-c-ownership");
    return It != Opts.end() &&
           static_cast<llvm::cl::opt<bool> *>(It->second)->getValue();
  }
  bool restrictParam(const VarDecl *VD) const {
    const auto *P = dyn_cast<ParmVarDecl>(VD);
    const auto *FD = dyn_cast<FunctionDecl>(D);
    if (!P || !FD || P->getDeclContext() != FD ||
        !P->getType()->isPointerType())
      return false;
    const FunctionDecl *First = FD->getFirstDecl();
    unsigned I = P->getFunctionScopeIndex();
    return I < First->getNumParams() &&
           First->getParamDecl(I)->getType().isRestrictQualified();
  }
  std::optional<ObjSet> objsOfDecl(const VarDecl *VD) {
    ObjSet S;
    if (VD->getType()->isArrayType()) {
      if (VD->hasLocalStorage() && !isa<ParmVarDecl>(VD))
        S.add(VD);
      else
        S.Outside = true;
      return S;
    }
    if (isPtrVar(VD)) {
      auto It = St->Objs.find(VD);
      if (It == St->Objs.end())
        return std::nullopt;
      return It->second;
    }
    const auto *P = dyn_cast<ParmVarDecl>(VD);
    if (P && Col.ParamWrites.count(P))
      return std::nullopt;
    if (restrictParam(VD))
      S.add(VD);
    else if (P || !VD->hasLocalStorage())
      S.Outside = true;
    else
      return std::nullopt;
    return S;
  }
  std::optional<ObjSet> objsOf(const Expr *E) {
    ObjSet S;
    while (true) {
      E = E->IgnoreParens();
      if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E))
        E = OVE->getSourceExpr();
      else if (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(E))
        E = MSE->getWrappedExpr();
      else if (const auto *BCE = dyn_cast<BoundsCheckExpr>(E))
        E = BCE->getGuardedExpr();
      else if (const auto *PPE = dyn_cast<BoundsSafetyPointerPromotionExpr>(E))
        E = PPE->getPointer();
      else if (const auto *TFI = dyn_cast<TerminatedByFromIndexableExpr>(E))
        E = TFI->getPointer();
      else if (const auto *TIE = dyn_cast<TerminatedByToIndexableExpr>(E))
        E = TIE->getPointer();
      else if (const auto *CE = dyn_cast<CastExpr>(E)) {
        if (CE->getCastKind() == CK_NullToPointer)
          return S;
        if (CE->getCastKind() == CK_IntegralToPointer)
          return std::nullopt;
        if (CE->getCastKind() == CK_LValueToRValue &&
            !isa<DeclRefExpr>(CE->getSubExpr()->IgnoreParens())) {
          S.Outside = true;
          return S;
        }
        E = CE->getSubExpr();
      } else {
        break;
      }
    }
    if (const auto *DRE = dyn_cast<DeclRefExpr>(E)) {
      const auto *VD = dyn_cast<VarDecl>(DRE->getDecl());
      if (!VD) {
        S.Outside = true;
        return S;
      }
      return objsOfDecl(VD);
    }
    if (const auto *UO = dyn_cast<UnaryOperator>(E)) {
      if (UO->isIncrementDecrementOp())
        return objsOf(UO->getSubExpr());
      if (UO->getOpcode() != UO_AddrOf)
        return std::nullopt;
      const Expr *Sub = UO->getSubExpr()->IgnoreParens();
      if (const VarDecl *R = localRoot(Sub); R && R->hasLocalStorage()) {
        S.add(R);
        return S;
      }
      if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(Sub))
        return objsOf(ASE->getBase());
      if (const auto *In = dyn_cast<UnaryOperator>(Sub);
          In && In->getOpcode() == UO_Deref)
        return objsOf(In->getSubExpr());
      if (const auto *ME = dyn_cast<MemberExpr>(Sub); ME && ME->isArrow())
        return objsOf(ME->getBase());
      return std::nullopt;
    }
    if (const auto *BO = dyn_cast<BinaryOperator>(E)) {
      if (BO->getOpcode() == BO_Comma)
        return objsOf(BO->getRHS());
      if ((BO->getOpcode() == BO_Add || BO->getOpcode() == BO_Sub) &&
          BO->getType()->isPointerType())
        return objsOf(BO->getLHS()->getType()->isPointerType()
                          ? BO->getLHS()
                          : BO->getRHS());
      return std::nullopt;
    }
    if (const auto *CO = dyn_cast<AbstractConditionalOperator>(E)) {
      auto T = objsOf(CO->getTrueExpr()), F = objsOf(CO->getFalseExpr());
      if (!T || !F)
        return std::nullopt;
      T->addAll(*F);
      return T;
    }
    if (const auto *CE = dyn_cast<CallExpr>(E)) {
      S.Outside = true;
      for (const Expr *Arg : CE->arguments())
        if (Arg->getType()->isPointerType()) {
          auto A = objsOf(Arg);
          if (!A)
            return std::nullopt;
          S.addAll(*A);
        }
      return S;
    }
    if (isa<StringLiteral, PredefinedExpr>(E)) {
      S.Outside = true;
      return S;
    }
    return std::nullopt;
  }
  bool meets(const std::optional<ObjSet> &A, const std::optional<ObjSet> &B) {
    if (!A || !B)
      return true;
    for (const VarDecl *VD : A->Locals)
      if (llvm::is_contained(B->Locals, VD))
        return true;
    if (A->Outside && B->Outside)
      return true;
    auto Reached = [&](const ObjSet &O) {
      return llvm::any_of(O.Locals,
                          [&](const VarDecl *VD) { return St->escaped(VD); });
    };
    return (A->Outside && Reached(*B)) || (B->Outside && Reached(*A));
  }
  void killNulsMeeting(const std::optional<ObjSet> &W) {
    if (W && W->Locals.empty() && !W->Outside)
      return;
    for (auto &[VD, G] : GhostNul)
      if (meets(objsOfDecl(VD), W))
        St->kill(G);
    for (auto &[CE, Fr] : CallFrames)
      St->kill(Fr.Nul);
  }
  void escape(const std::optional<ObjSet> &O) {
    if (!O)
      return St->escape(nullptr);
    for (const VarDecl *VD : O->Locals)
      St->escape(VD);
  }
  void escapeInit(const Expr *E) {
    E = E->IgnoreParenImpCasts();
    if (const auto *ILE = dyn_cast<InitListExpr>(E)) {
      for (const Expr *I : ILE->inits())
        escapeInit(I);
      return;
    }
    if (E->getType()->isPointerType())
      escape(objsOf(E));
  }
  void setObjs(const VarDecl *VD, const std::optional<ObjSet> &O) {
    if (O)
      St->Objs[VD] = *O;
    else
      St->Objs.erase(VD);
  }
  std::optional<ObjSet> storeBaseObjs(const Expr *L) {
    L = L->IgnoreParens();
    if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(L))
      return objsOf(ASE->getBase());
    if (const auto *UO = dyn_cast<UnaryOperator>(L);
        UO && UO->getOpcode() == UO_Deref)
      return objsOf(UO->getSubExpr());
    return std::nullopt;
  }
  std::optional<ObjSet> callWrites(const CallExpr *CE, ContractOwner Owner) {
    const FnContracts *C = Owner ? &contracts(Owner) : nullptr;
    bool Declared = C && C->HasWrites;
    ObjSet W;
    W.Outside = !Declared;
    for (unsigned I = 0; I < CE->getNumArgs(); ++I) {
      const Expr *Arg = CE->getArg(I);
      if (!Arg->getType()->isPointerType())
        continue;
      if (Declared ? !llvm::is_contained(C->Writes, I) : paramIsConst(CE, I))
        continue;
      auto O = objsOf(Arg);
      if (!O)
        return std::nullopt;
      W.addAll(*O);
    }
    return W;
  }
  llvm::DenseSet<const CallExpr *> RestrictReported;
  void checkRestrict(const CallExpr *CE) {
    const FunctionDecl *FD = CE->getDirectCallee();
    if (!FD || InUnsafeCode)
      return;
    const FunctionDecl *First = FD->getFirstDecl();
    if (!hasRestrictParam(FD))
      return;
    for (unsigned I = 0; I < CE->getNumArgs() && I < First->getNumParams();
         ++I) {
      QualType PT = First->getParamDecl(I)->getType();
      if (!PT->isPointerType() || !PT.isRestrictQualified())
        continue;
      auto A = objsOf(CE->getArg(I));
      for (unsigned J = 0; J < CE->getNumArgs(); ++J) {
        if (J == I || !CE->getArg(J)->getType()->isPointerType())
          continue;
        if (A && !meets(A, objsOf(CE->getArg(J))))
          continue;
        if (RestrictReported.insert(CE).second) {
          S.SafeCDiag(CE->getArg(I)->getExprLoc(), "restrict-overlap")
              << text(CE->getArg(I)->IgnoreImpCasts())
              << text(CE->getArg(J)->IgnoreImpCasts()) << FD;
          censusSkip(CE->getArg(I)->getExprLoc(), "kind");
        }
        return;
      }
    }
  }
  static bool hasRestrictParam(const FunctionDecl *FD) {
    return !FD->isExternallyVisible() &&
           llvm::any_of(FD->getFirstDecl()->parameters(),
                        [](const ParmVarDecl *P) {
                          return P->getType()->isPointerType() &&
                                 P->getType().isRestrictQualified();
                        });
  }
  llvm::SmallVector<const CallExpr *, 4> RestrictCalls;
  void findRestrictCalls() {
    std::function<void(const Stmt *)> Walk = [&](const Stmt *S0) {
      if (!S0)
        return;
      if (const auto *CE = dyn_cast<CallExpr>(S0))
        if (const FunctionDecl *FD = CE->getDirectCallee();
            FD && hasRestrictParam(FD))
          RestrictCalls.push_back(CE);
      if (const auto *OVE = dyn_cast<OpaqueValueExpr>(S0))
        Walk(OVE->getSourceExpr());
      for (const Stmt *Ch : S0->children())
        Walk(Ch);
    };
    Walk(D->getBody());
  }
  void reportRestrictCalls() {
    for (const CallExpr *CE : RestrictCalls)
      if (RestrictReported.insert(CE).second) {
        S.SafeCDiag(CE->getExprLoc(), "restrict-overlap")
            << text(CE->getArg(0)->IgnoreImpCasts())
            << text(CE->getArg(CE->getNumArgs() - 1)->IgnoreImpCasts())
            << CE->getDirectCallee();
        censusSkip(CE->getExprLoc(), "kind");
      }
  }
  void checkWrites() {
    const auto *FD = dyn_cast<FunctionDecl>(D);
    if (!FD)
      return;
    const FnContracts &C = contracts(FD);
    if (!C.HasWrites)
      return;
    const Stmt *Bad = nullptr;
    const ParmVarDecl *NonZero = nullptr;
    auto ParamOf = [&](const Expr *B) -> const ParmVarDecl * {
      while (true) {
        B = B->IgnoreParenImpCasts();
        if (const auto *OVE = dyn_cast<OpaqueValueExpr>(B))
          B = OVE->getSourceExpr();
        else if (const auto *PPE =
                     dyn_cast<BoundsSafetyPointerPromotionExpr>(B))
          B = PPE->getPointer();
        else if (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(B))
          B = MSE->getWrappedExpr();
        else if (const auto *BCE = dyn_cast<BoundsCheckExpr>(B))
          B = BCE->getGuardedExpr();
        else if (const auto *UO = dyn_cast<UnaryOperator>(B);
                 UO && UO->isIncrementDecrementOp())
          B = UO->getSubExpr();
        else if (const auto *BO = dyn_cast<BinaryOperator>(B);
                 BO && (BO->getOpcode() == BO_Add ||
                        BO->getOpcode() == BO_Sub) &&
                 BO->getType()->isPointerType())
          B = BO->getLHS()->getType()->isPointerType() ? BO->getLHS()
                                                       : BO->getRHS();
        else
          break;
      }
      const auto *DRE = dyn_cast<DeclRefExpr>(B);
      const auto *P = DRE ? dyn_cast<ParmVarDecl>(DRE->getDecl()) : nullptr;
      return P && P->getDeclContext() == FD ? P : nullptr;
    };
    auto Listed = [&](const ParmVarDecl *P, bool Zero) {
      unsigned I = P->getFunctionScopeIndex();
      return llvm::is_contained(C.Writes, I) ||
             (Zero && llvm::is_contained(C.WritesZero, I));
    };
    auto Store = [&](const Expr *L, const Expr *R, bool Plain) {
      L = L->IgnoreParens();
      if (const auto *DRE = dyn_cast<DeclRefExpr>(L)) {
        const auto *VD = dyn_cast<VarDecl>(DRE->getDecl());
        if (!VD || !VD->hasLocalStorage() || VD->getDeclContext() != FD)
          Bad = L;
        else if (const auto *P = dyn_cast<ParmVarDecl>(VD);
                 P && Plain && (Listed(P, true)))
          Bad = L;
        return;
      }
      if (const VarDecl *Root = localRoot(L);
          Root && Root->hasLocalStorage() && Root->getDeclContext() == FD)
        return;
      const Expr *Base = nullptr;
      if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(L))
        Base = ASE->getBase();
      else if (const auto *UO = dyn_cast<UnaryOperator>(L);
               UO && UO->getOpcode() == UO_Deref)
        Base = UO->getSubExpr();
      else if (const auto *ME = dyn_cast<MemberExpr>(L); ME && ME->isArrow())
        Base = ME->getBase();
      const ParmVarDecl *P = Base ? ParamOf(Base) : nullptr;
      std::optional<int64_t> V = Plain && R ? constant(R) : std::nullopt;
      bool Zero = V && *V == 0;
      if (P && !Listed(P, Zero) && Listed(P, true))
        NonZero = P;
      else if (!P || !Listed(P, Zero))
        Bad = L;
    };
    std::function<void(const Stmt *)> Walk = [&](const Stmt *S0) {
      if (!S0 || Bad || NonZero)
        return;
      if (isa<GCCAsmStmt, MSAsmStmt, AtomicExpr, PseudoObjectExpr>(S0)) {
        Bad = S0;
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
        if (!Callee || CE->getBuiltinCallee() == Builtin::BI__builtin_safec_take) {
          Bad = CE;
          return;
        }
        unsigned BuiltinID = CE->getBuiltinCallee();
        bool CompilerBuiltin =
            BuiltinID && !Ctx.BuiltinInfo.isPredefinedLibFunction(BuiltinID);
        if (CompilerBuiltin)
          for (unsigned I = 0; I < CE->getNumArgs(); ++I) {
            QualType T = I < Callee->getNumParams()
                             ? Callee->getParamDecl(I)->getType()
                             : CE->getArg(I)->getType();
            if (!T->isPointerType() || T->getPointeeType().isConstQualified())
              continue;
            const Expr *Arg = CE->getArg(I)->IgnoreParenImpCasts();
            while (const auto *OVE = dyn_cast<OpaqueValueExpr>(Arg))
              Arg = OVE->getSourceExpr()->IgnoreParenImpCasts();
            const auto *Addr = dyn_cast<UnaryOperator>(Arg);
            const VarDecl *Root = Addr && Addr->getOpcode() == UO_AddrOf
                                      ? localRoot(Addr->getSubExpr())
                                      : nullptr;
            if (!Root || !Root->hasLocalStorage() ||
                Root->getDeclContext() != FD || isa<ParmVarDecl>(Root)) {
              Bad = CE;
              return;
            }
          }
        if (safeCLibcWrites(Ctx, Callee) != SafeCLibcWrites::Nothing &&
            !CompilerBuiltin) {
          const FnContracts &CC = contracts(Callee);
          if (!CC.HasWrites) {
            Bad = CE;
            return;
          }
          for (bool Zero : {false, true})
            for (unsigned I : Zero ? CC.WritesZero : CC.Writes) {
              const ParmVarDecl *P =
                  I < CE->getNumArgs() ? ParamOf(CE->getArg(I)) : nullptr;
              if (!P || !Listed(P, Zero)) {
                Bad = CE;
                return;
              }
            }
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
  void killNuls() {
    for (auto &[VD, G] : GhostNul)
      St->kill(G);
    for (auto &[CE, Fr] : CallFrames)
      St->kill(Fr.Nul);
  }
  void killIntStore(QualType T, const VarDecl *Fresh) {
    llvm::SmallSet<uint64_t, 4> Sizes;
    bool Some = !InUnsafeCode && storeSizes(T, Sizes);
    killPaths([&](const VarInfo &I) {
      if (InUnsafeCode)
        return true;
      if (privatePath(I))
        return false;
      if (Fresh && outsideFresh(I))
        return false;
      if (isInvPath(I))
        return safeCMayHold(Ctx, T, I.Field->getParent());
      return !Some || I.Deref || !Sizes.empty();
    }, KillCause::CallOrStore);
  }

  /// A store to the field path Key: the other paths it may alias lose their
  /// facts; the path itself gets the value stored, when that is known and
  /// does not read another path (which the store may have changed).
  void storePath(const std::string &Key, const VarDecl *Root,
                 const FieldDecl *FD, QualType Ty, Term T) {
    killNuls();
    VarId P = pathVar(Key, Ty, Root, FD);
    // Another field of the same object is other bytes (a path never goes
    // through a union), so a store here leaves it alone.
    // A field an invariant names is only ever this field of its struct:
    // only a store to the same field can write it, and a store to it writes
    // nothing else.
    bool Inv = !InUnsafeCode && isInvField(FD);
    auto Other = [&](const VarInfo &I) {
      if (&I == &Vars[P])
        return false;
      if (InUnsafeCode)
        return true;
      if (I.Root == Root && !I.Deref)
        return false;
      if (Inv || isInvPath(I))
        return I.Field == FD;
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
      }, KillCause::CallOrStore);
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
      }, KillCause::CallOrStore);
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
    if (!T.Known || !T.isConst())
      return;
    auto It = Deps.find(X);
    if (It == Deps.end())
      return;
    for (auto [Dv, C] : It->second) {
      const DerivedInfo &I = DerivedOf.find(Dv)->second;
      if (I.X == I.Y)
        continue;
      if (I.Y == X)
        assertEq(Dv, Term::var(I.X, I.CY * T.C));
      else if (I.CY == 1)
        assertEq(Dv, Term::var(I.Y, T.C));
    }
  }
  void deriveIndexedOffsets(const Stmt *S0) {
    if (!S0)
      return;
    if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(S0)) {
      const auto *Base = dyn_cast<DeclRefExpr>(stripOpaque(ASE->getBase()));
      const auto *Idx = dyn_cast<DeclRefExpr>(ASE->getIdx()->IgnoreParenImpCasts());
      const auto *PV = Base ? dyn_cast<VarDecl>(Base->getDecl()) : nullptr;
      const auto *IV = Idx ? dyn_cast<VarDecl>(Idx->getDecl()) : nullptr;
      if (PV && IV && isPtrVar(PV) && sizeOf(ASE->getType()) == 1)
        if (auto X = intVar(IV))
          derived(ghost(GhostOff, PV), *X, 1);
    }
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(S0))
      deriveIndexedOffsets(OVE->getSourceExpr());
    for (const Stmt *Ch : S0->children())
      deriveIndexedOffsets(Ch);
  }

  void assignPtr(const VarDecl *VD, PtrVal P) {
    VarId GO = ghost(GhostOff, VD), GC = ghost(GhostCnt, VD),
          GN = ghost(GhostNul, VD), GB = ghost(GhostBase, VD);
    auto Old = St->Unit.find(VD);
    // p = p + k: shift the offset, keep the count.
    if (P.Known && Old != St->Unit.end() && P.Off.V == GO &&
        P.Off.S == Old->second && P.Off.C % Old->second == 0 && P.Cnt.V == GC &&
        P.Cnt.S == Old->second && P.Cnt.C == 0) {
      St->shift(GO, P.Off.C / Old->second);
      return;
    }
    auto Unit = [&] {
      for (int64_t Cand : {pointeeSize(VD->getType()), int64_t(1)}) {
        if (Cand <= 0 || !P.Known || P.Null)
          continue;
        auto Fits = [&](Term T) {
          return T.C % Cand == 0 && (T.V == Zero || T.S == Cand);
        };
        if (Fits(P.Off) && Fits(P.Cnt))
          return Cand;
      }
      return int64_t(0);
    };
    int64_t U = Unit();
    if (!U) {
      auto Pinned = [&](Term &T) {
        if (!T.Known || T.V == Zero)
          return;
        auto Lo = St->lb(T.V), Hi = St->ub(T.V);
        int64_t C;
        if (Lo && Hi && *Lo == *Hi && !mulOv(*Lo, T.S, C) &&
            !addOv(C, T.C, C))
          T = Term::cst(C);
      };
      Pinned(P.Off);
      Pinned(P.Cnt);
      U = Unit();
    }
    auto Ok = [&](Term T) {
      return T.C % U == 0 && (T.V == Zero || T.S == U);
    };
    auto Div = [&](Term T) {
      return T.V == Zero ? Term::cst(T.C / U) : Term::var(T.V, T.C / U);
    };
    // The new offset and count may read the old ones ('p = p + n'): hold
    // them aside while the ghosts are killed.
    Term Off, Cnt, Nul;
    llvm::SmallVector<std::tuple<VarId, std::optional<int64_t>,
                                 std::optional<int64_t>>,
                      4>
        Stepped;
    if (U) {
      Off = Div(P.Off);
      Cnt = Div(P.Cnt);
      if (P.Nul.Known && Ok(P.Nul))
        Nul = Div(P.Nul);
      if (auto I = Off.Known ? DerivedOf.find(Off.V) : DerivedOf.end();
          I != DerivedOf.end() && Deps.count(GO) &&
          (I->second.X == GO || (I->second.Y == GO && I->second.CY == 1))) {
        VarId Step = I->second.X == GO ? I->second.Y : I->second.X;
        int64_t StepC = I->second.X == GO ? I->second.CY : 1;
        for (auto [Dv, A] : Deps.find(GO)->second) {
          const DerivedInfo &J = DerivedOf.find(Dv)->second;
          VarId Other = J.X == GO ? J.Y : J.X;
          if (Dv == Off.V || dependsOn(Other, GO) || dependsOn(Other, GC) ||
              dependsOn(Other, GN) || dependsOn(Other, GB))
            continue;
          int64_t K;
          if (mulOv(A, Off.C, K))
            continue;
          auto Sum = [&](std::optional<int64_t> X,
                         std::optional<int64_t> Y) -> std::optional<int64_t> {
            int64_t R;
            if (!X || !Y || addOv(*X, *Y, R) || addOv(R, K, R))
              return std::nullopt;
            return R;
          };
          auto Neg = [](std::optional<int64_t> X) -> std::optional<int64_t> {
            if (!X || *X == INT64_MIN)
              return std::nullopt;
            return -*X;
          };
          if (A * StepC == -1)
            Stepped.push_back({Dv, Sum(Neg(St->get(Step, Dv)), 0),
                               Sum(St->get(Dv, Step), 0)});
          else
            Stepped.push_back({Dv, Sum(St->lb(Dv), St->lb(Step)),
                               Sum(St->ub(Dv), St->ub(Step))});
        }
      }
      unsigned I = 0;
      for (Term *T : {&Off, &Cnt, &Nul})
        if (T->Known && (dependsOn(T->V, GO) || dependsOn(T->V, GC) ||
                         dependsOn(T->V, GN)))
          *T = snapshot(*T, I++);
    }
    St->kill(GO);
    St->kill(GC);
    St->kill(GN);
    if (!U || P.Base != GB)
      St->kill(GB);
    St->Unit.erase(VD);
    if (U) {
      if (P.Base && *P.Base != GB)
        assertEq(GB, Term::var(*P.Base));
      assertEq(GO, Off);
      if (Off.Known)
        assertDefinition(Off.V);
      assertEq(GC, Cnt);
      if (Nul.Known)
        assertEq(GN, Nul);
      St->Unit[VD] = U;
      for (auto [Dv, Lo, Hi] : Stepped) {
        if (Lo)
          assertLE(Term::cst(*Lo), Term::var(Dv), 0);
        if (Hi)
          assertLE(Term::var(Dv), Term::cst(*Hi), 0);
      }
    }
    dropSnapshots();
  }

  /// An expression CodeGen evaluates for T, the sizes of its variable-length
  /// arrays and the operands of its typeof, has side effects. A typedef's
  /// were evaluated at the typedef.
  bool evaluatedTypeWrites(QualType T) const {
    while (T->isVariablyModifiedType()) {
      const Type *Ty = T.getTypePtr();
      if (isa<TypedefType, AutoType, DecltypeType>(Ty))
        return false;
      if (const auto *TE = dyn_cast<TypeOfExprType>(Ty))
        return evaluatesWrite(TE->getUnderlyingExpr());
      if (const auto *VAT = dyn_cast<VariableArrayType>(Ty);
          VAT && VAT->getSizeExpr() && evaluatesWrite(VAT->getSizeExpr()))
        return true;
      if (const auto *AT = dyn_cast<ArrayType>(Ty))
        T = AT->getElementType();
      else if (const auto *PT = dyn_cast<PointerType>(Ty))
        T = PT->getPointeeType();
      else if (const auto *BT = dyn_cast<BlockPointerType>(Ty))
        T = BT->getPointeeType();
      else if (const auto *AdT = dyn_cast<AdjustedType>(Ty))
        T = AdT->getAdjustedType();
      else if (const auto *FT = dyn_cast<FunctionType>(Ty))
        T = FT->getReturnType();
      else if (const auto *AtT = dyn_cast<AtomicType>(Ty))
        T = AtT->getValueType();
      else
        T = T.getSingleStepDesugaredType(Ctx);
    }
    return false;
  }

  /// E has side effects, counting those of the variably modified types and
  /// the inline assembly in it, which HasSideEffects skips.
  bool evaluatesWrite(const Expr *E) const {
    return E->HasSideEffects(Ctx) || nestedTypeWrites(E);
  }

  bool nestedTypeWrites(const Stmt *S) const {
    if (!S)
      return false;
    if (isa<GCCAsmStmt, MSAsmStmt>(S))
      return true;
    if (const auto *UE = dyn_cast<UnaryExprOrTypeTraitExpr>(S))
      return (UE->getKind() == UETT_SizeOf ||
              UE->getKind() == UETT_CountOf) &&
             Ctx.getAsVariableArrayType(UE->getTypeOfArgument()) &&
             (UE->isArgumentType()
                  ? evaluatedTypeWrites(UE->getArgumentType())
                  : evaluatesWrite(UE->getArgumentExpr()));
    QualType T;
    if (const auto *CE = dyn_cast<ExplicitCastExpr>(S))
      T = CE->getType();
    else if (const auto *CL = dyn_cast<CompoundLiteralExpr>(S))
      T = CL->getType();
    if (!T.isNull() && evaluatedTypeWrites(T))
      return true;
    if (const auto *DS = dyn_cast<DeclStmt>(S);
        DS && llvm::any_of(DS->decls(), [this](const Decl *Dc) {
          if (const auto *VD = dyn_cast<VarDecl>(Dc))
            return evaluatedTypeWrites(VD->getType());
          const auto *TD = dyn_cast<TypedefNameDecl>(Dc);
          return TD && evaluatedTypeWrites(TD->getUnderlyingType());
        }))
      return true;
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(S);
        OVE && nestedTypeWrites(OVE->getSourceExpr()))
      return true;
    return llvm::any_of(S->children(),
                        [this](const Stmt *C) { return nestedTypeWrites(C); });
  }

  /// S, a CFG element, is of a class no sorter names and not reviewed as
  /// writing nothing, or evaluates an expression with side effects for a
  /// variably modified type, which the CFG holds only in part: it may
  /// write any memory.
  bool unknownWrite(const Stmt *S) const {
    if (isa<UnaryExprOrTypeTraitExpr, ExplicitCastExpr, DeclStmt>(S))
      return nestedTypeWrites(S);
    return !isa<DeclStmt, CompoundLiteralExpr, CallExpr, GCCAsmStmt,
                MSAsmStmt, BinaryOperator, UnaryOperator, InitListExpr,
                ImplicitValueInitExpr, NoInitExpr, DesignatedInitUpdateExpr,
                CastExpr, DeclRefExpr, MemberExpr, ArraySubscriptExpr,
                ExtVectorElementExpr, IntegerLiteral, FloatingLiteral,
                CharacterLiteral, StringLiteral, PredefinedExpr,
                AddrLabelExpr, UnaryExprOrTypeTraitExpr, OffsetOfExpr,
                TypeTraitExpr, ConditionalOperator, BinaryConditionalOperator,
                BoundsSafetyPointerPromotionExpr, TerminatedByFromIndexableExpr,
                TerminatedByToIndexableExpr, GetBoundExpr, ForgePtrExpr,
                MaterializeTemporaryExpr, StmtExpr, AttributedStmt, ReturnStmt,
                RecoveryExpr>(S);
  }
  const VarDecl *localDecl(const Expr *L) {
    const auto *DRE = dyn_cast<DeclRefExpr>(L->IgnoreParens());
    return DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
  }

  void transfer(const Stmt *St0) {
    if (const auto *AS = dyn_cast<AttributedStmt>(St0)) {
      for (const Attr *A : AS->getAttrs())
        if (const auto *IA = dyn_cast<SafeCInvariantAttr>(A))
          assumeCond(loopCond(IA->getCond()),
                     [&](const CLeaf &L) { return loopLeaf(L); });
      return;
    }
    const auto *E = dyn_cast<Expr>(St0);
    if (isa<DeclStmt>(St0) && unknownWrite(St0)) {
      killNuls();
      killPaths([](const VarInfo &) { return true; }, KillCause::Other);
    }
    if (const auto *DS = dyn_cast<DeclStmt>(St0)) {
      for (const Decl *Dc : DS->decls()) {
        const auto *VD = dyn_cast<VarDecl>(Dc);
        if (!VD)
          continue;
        killRooted(VD);
        if (pointerReaches(VD) && VD->getInit()) {
          killNulsMeeting(objsOfDecl(VD));
          killIntStore(VD->getType(), nullptr);
        }
        if (auto It = GhostNul.find(VD); It != GhostNul.end())
          St->kill(It->second);
        if (auto It = GhostBase.find(VD); It != GhostBase.end())
          St->kill(It->second);
        if (auto Z = zeroInInit(VD)) {
          VarId G = ghost(GhostNul, VD);
          assertLE(Term::cst(*Z), Term::var(G), 0);
          assertLE(Term::var(G), wholeOf(VD).Cnt, -1);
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
        else if (isPtrVar(VD)) {
          auto O = VD->getInit() ? objsOf(VD->getInit())
                                 : std::optional<ObjSet>(ObjSet());
          assignPtr(VD, VD->getInit() ? evalPtr(VD->getInit()) : PtrVal());
          setObjs(VD, O);
        } else if (VD->getInit() &&
                   (pointerReaches(VD) || !VD->getType()->isPointerType())) {
          escapeInit(VD->getInit());
        }
      }
      return;
    }
    if (const auto *ILE = dyn_cast<InitListExpr>(St0))
      return escapeInit(ILE);
    if (isa<GCCAsmStmt, MSAsmStmt>(St0) || unknownWrite(St0)) {
      killNuls();
      return killPaths([](const VarInfo &) { return true; },
                       KillCause::Other);
    }
    if (!E)
      return;
    if (const auto *CL = dyn_cast<CompoundLiteralExpr>(E))
      return killStore(CL->getType());
    if (const auto *CE = dyn_cast<CallExpr>(E))
      return transferCall(CE);
    if (const auto *BO = dyn_cast<BinaryOperator>(E);
        BO && BO->isAssignmentOp()) {
      const Expr *LHS = BO->getLHS()->IgnoreParens();
      const VarDecl *VD = localDecl(LHS);
      if (BO->getRHS()->getType()->isPointerType() && (!VD || pointerReaches(VD)))
        escape(objsOf(BO->getRHS()));
      if (VD)
        killRooted(VD);
      if (VD && !isPtrVar(VD))
        if (auto It = GhostNul.find(VD); It != GhostNul.end())
          St->kill(It->second);
      if (auto X = VD ? intVar(VD) : std::nullopt) {
        Term T;
        if (BO->getOpcode() == BO_Assign)
          T = evalInt(BO->getRHS());
        else {
          const auto *CAO = cast<CompoundAssignOperator>(BO);
          Term L = Term::var(*X);
          if (Ctx.hasSameUnqualifiedType(CAO->getComputationLHSType(),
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
        std::optional<ObjSet> ObjsAfter;
        bool SetObjs = false;
        if (BO->getOpcode() == BO_Assign) {
          ObjsAfter = objsOf(BO->getRHS());
          SetObjs = true;
          P = evalPtr(BO->getRHS());
        }
        else if (BO->getOpcode() == BO_AddAssign ||
                 BO->getOpcode() == BO_SubAssign) {
          P = readPtrVar(VD);
          Term I = scaleTerm(evalInt(BO->getRHS()), pointeeSize(VD->getType()));
          P.Off =
              BO->getOpcode() == BO_SubAssign ? sub(P.Off, I) : add(P.Off, I);
          P.Known = P.Known && P.Off.Known;
        }
        assignPtr(VD, P);
        if (SetObjs)
          setObjs(VD, ObjsAfter);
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
          if (Ctx.hasSameUnqualifiedType(CAO->getComputationLHSType(), FT) ||
              fits(Old, CAO->getComputationLHSType()))
            T = binop(BO->getOpcode(), Old, evalInt(BO->getRHS()),
                      CAO->getComputationResultType(), BO);
          if (T.Known && !fits(T, FT))
            T = Term();
        }
        return storePath(*Key, Root, FD, FT, T);
      }
      if (BO->getOpcode() == BO_Assign && !VD) {
        if (auto C = constant(BO->getRHS()); C && *C == 0) {
          killIntStore(LHS->getType(), freshTarget(LHS));
          zeroAt(LHS);
          return;
        }
      }
      if (auto O = storeBaseObjs(LHS)) {
        killIntStore(LHS->getType(), freshTarget(LHS));
        killNulsMeeting(O);
        return;
      }
      // A variable whose address is taken (or a global) is memory a
      // pointer may read ('*p' paths).
      if (!VD || pointerReaches(VD))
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
          if (UO->isPostfix() && !Unsequenced.count(UO)) {
            auto [It, New] = OldValues.try_emplace(UO, 0);
            if (New)
              It->second = newVar(VD->getType());
            St->kill(It->second);
            St->addLE(It->second, *X, 0);
            St->addLE(*X, It->second, 0);
            HeldIncs[UO] = {*X, It->second, K, VD->getType()};
          }
          St->kill(*X);
          addRange(*X, VD->getType());
        }
        return;
      }
      if (VD && isPtrVar(VD)) {
        killRooted(VD);
        int64_t Bytes = K * pointeeSize(VD->getType());
        if (auto U = St->Unit.find(VD);
            U != St->Unit.end() && Bytes && Bytes % U->second == 0) {
          St->shift(ghost(GhostOff, VD), Bytes / U->second);
          if (UO->isPostfix())
            ExactIncs.insert(UO);
          return;
        }
        assignPtr(VD, PtrVal());
        return;
      }
      const VarDecl *Root = nullptr;
      if (auto Key = !VD ? intPath(Sub, Root) : std::nullopt) {
        QualType FT = Sub->getType();
        const auto *FD =
            cast<FieldDecl>(cast<MemberExpr>(Sub)->getMemberDecl());
        Term New =
            addTerms(Term::var(pathVar(*Key, FT, Root, FD)), Term::cst(K));
        bool Exact = fits(New, FT);
        if (Exact && UO->isPostfix())
          ExactIncs.insert(UO);
        return storePath(*Key, Root, FD, FT, Exact ? New : Term());
      }
      if (VD)
        killRooted(VD);
      if (auto O = storeBaseObjs(Sub)) {
        killIntStore(Sub->getType(), freshTarget(Sub));
        killNulsMeeting(O);
        return;
      }
      if (!VD || pointerReaches(VD))
        killStore(Sub->getType(), freshTarget(Sub));
    }
  }

  void edge(const CFGBlock *B, unsigned SuccIdx, const CFGBlock *Succ) {
    llvm::scope_exit Restore([&] {
      for (auto &[UO, H] : HeldIncs) {
        if (fits(addTerms(Term::var(H.Old), Term::cst(H.K)), H.Ty)) {
          St->addLE(H.X, H.Old, H.K);
          St->addLE(H.Old, H.X, -H.K);
        }
        St->kill(H.Old);
      }
    });
    const Stmt *T = B->getTerminatorStmt();
    if (const auto *SS = dyn_cast_or_null<SwitchStmt>(T)) {
      const auto *CS = dyn_cast_or_null<CaseStmt>(Succ->getLabel());
      if (!CS || CS->getRHS() || !SS->getCond())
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
    const auto *Cond = dyn_cast_or_null<Expr>(
        B->getTerminatorCondition(/*StripParens=*/false));
    bool Truth = SuccIdx == 0;
    while (Cond) {
      const Expr *Bare = Cond->IgnoreParenImpCasts();
      if (const auto *UO = dyn_cast<UnaryOperator>(Bare);
          UO && UO->getOpcode() == UO_LNot) {
        Cond = UO->getSubExpr();
        Truth = !Truth;
        continue;
      }
      if (const auto *BO = dyn_cast<BinaryOperator>(Bare);
          BO && (BO->isLogicalOp() || BO->isCommaOp())) {
        if (BO->isLogicalOp() &&
            llvm::any_of(*B, [&](const CFGElement &El) {
              auto CS = El.getAs<CFGStmt>();
              return CS && CS->getStmt() == BO;
            })) {
          std::function<void(const Expr *, bool)> AssumeEach =
              [&](const Expr *E, bool T) {
                const Expr *X = E->IgnoreParenImpCasts();
                if (const auto *U = dyn_cast<UnaryOperator>(X);
                    U && U->getOpcode() == UO_LNot)
                  return AssumeEach(U->getSubExpr(), !T);
                const auto *L = dyn_cast<BinaryOperator>(X);
                if (L && L->isCommaOp())
                  return AssumeEach(L->getRHS(), T);
                if (L && L->isLogicalOp()) {
                  if ((L->getOpcode() == BO_LAnd) != T)
                    return;
                  if (!L->getRHS()->HasSideEffects(Ctx))
                    AssumeEach(L->getLHS(), T);
                  return AssumeEach(L->getRHS(), T);
                }
                assume(E, T);
              };
          AssumeEach(BO, Truth);
          return;
        }
        Cond = BO->getRHS();
        continue;
      }
      break;
    }
    if (Cond)
      assume(Cond, Truth);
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
    F.UpperFails = !proveLE(Pos, P.Cnt, -Size) &&
                   !(Size == 1 && proveLE(Pos, P.Nul, 0) &&
                     proveLE(P.Nul, P.Cnt, -1));
    return !F.LowerFails && !F.UpperFails;
  }

  bool prove(const Obligation &O, Failure &F) {
    const Expr *E = O.E;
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
      PtrVal P = evalPtr(cast<CastExpr>(E)->getSubExpr());
      return P.Null || (P.Known && proveLE(Term::cst(0), P.Off, 0));
    }
    case OblKind::IndexableArith: {
      if (const auto *UO = dyn_cast<UnaryOperator>(E))
        return UO->isIncrementOp();
      const auto *BO = cast<BinaryOperator>(E);
      const Expr *IntE = BO->getLHS()->getType()->isPointerType()
                             ? BO->getRHS()
                             : BO->getLHS();
      Term I = evalInt(IntE);
      bool Sub = BO->getOpcode() == BO_Sub || BO->getOpcode() == BO_SubAssign;
      return Sub ? proveLE(I, Term::cst(0), 0) : proveLE(Term::cst(0), I, 0);
    }
    case OblKind::BoundsCheck: {
      llvm::SaveAndRestore<bool> InCheck(Strict, true);
      return proveCond(cast<BoundsCheckExpr>(E)->getCond());
    }
    case OblKind::Ctype: {
      Term T = evalInt(cast<CallExpr>(E)->getArg(0));
      return proveLE(Term::cst(-1), T, 0) && proveLE(T, Term::cst(255), 0);
    }
    case OblKind::TermFromIndexable: {
      const auto *TFI = cast<TerminatedByFromIndexableExpr>(E);
      if (literalHoldsTerminator(TFI))
        return true;
      const auto *VTT = TFI->getType()->getAs<ValueTerminatedType>();
      return !TFI->getPointerToTerminator() && VTT &&
             VTT->getTerminatorValue(Ctx) == 0 &&
             sizeOf(TFI->getType()->getPointeeType()) == 1 &&
             proveTerminated(evalPtr(TFI->getPointer()));
    }
    case OblKind::TermStep:
      return proveTermStep(E);
    case OblKind::FlexCount:
    case OblKind::TermAssign:
      return false;
    case OblKind::Pre:
      return provePre(cast<CallExpr>(E), F);
    case OblKind::Post:
      return provePost(E, F);
    case OblKind::InvWrite:
      return proveInvWrite(E, F);
    case OblKind::InvInit:
      return proveInvInit(cast<InitListExpr>(E), F);
    case OblKind::LoopInv: {
      CCond C = loopCond(E);
      for (const CCmp &Cmp : C)
        for (const CAtom &A : Cmp.Atoms)
          for (const CLeaf *L : {&A.X, &A.Y})
            if (L->K == CLeaf::Local && !keptVar(L->LV)) {
              F.Operand = L->LV;
              return false;
            }
      return proveCond(C, [&](const CLeaf &L) { return loopLeaf(L); }, F);
    }
    }
    return false;
  }
  /// A loop _Invariant's condition, as Sema read it.
  CCond loopCond(const Expr *Cond) {
    CondReader R(Ctx, SafeCContractKind::Loop, ContractOwner());
    CCond C;
    R.read(Cond, C);
    return C;
  }
  Term loopLeaf(const CLeaf &L) {
    std::optional<VarId> V =
        L.K == CLeaf::Local ? keptVar(L.LV) : std::nullopt;
    return V ? Term::var(*V) : Term();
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
      else if (const auto *MSE = dyn_cast<MaterializeSequenceExpr>(P))
        P = MSE->getWrappedExpr();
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
      if (isContract(O.Kind)) {
        auto [CIt, CNew] = CVerdict.try_emplace(Idx, Proven);
        if (!CNew)
          CIt->second = CIt->second && Proven;
        if (!Proven && !CFailures.count(Idx))
          CFailures[Idx] = F;
        continue;
      }
      auto [VIt, New] = Verdict.try_emplace(O.E, Proven);
      if (!New)
        VIt->second = VIt->second && Proven;
      if (!Proven && !Failures.count(O.E))
        Failures[O.E] = F;
    }
  }

  void stepNode(const Stmt *Elt) {
    if (St->Live) {
      auto [Written, Truth] = truthWrite(Elt);
      std::optional<State> Before;
      if (Written)
        Before = *St;
      transfer(Elt);
      if (Before && St->Live) {
        VarId X = *intVar(Written);
        State::Guard G = guardWith(*Before, X, Truth);
        State Set;
        Set.Live = G.K == State::Guard::Bounded;
        Set.Deps = St->Deps;
        Set.D = std::move(G.D);
        Set.kill(X);
        Set.addLE(X, Zero, 1);
        Set.addLE(Zero, X, -1);
        if (Set.Live)
          G.D = std::move(Set.D);
        else
          G.set(State::Guard::None);
        *St->guardOf(X) = std::move(G);
      }
      armDone(Elt);
      nonTermAfter(Elt);
      snprintfAfter(Elt);
    }
    if (unknownWrite(Elt)) {
      for (auto &[UO, H] : HeldIncs)
        St->kill(H.Old);
      HeldIncs.clear();
    }
    if (const auto *E = dyn_cast<Expr>(Elt))
      if (auto K = storageKey(writtenLValue(E))) {
        llvm::SmallVector<const Expr *, 2> Later;
        for (auto &[UO, H] : HeldIncs)
          if (UO != E && storageKey(writtenLValue(UO)) == K)
            Later.push_back(UO);
        for (const Expr *UO : Later) {
          St->kill(HeldIncs.find(UO)->second.Old);
          HeldIncs.erase(UO);
        }
      }
    dropTemps();
  }

  void runBlock(const CFGBlock *B, bool Check) {
    ExactIncs.clear();
    HeldIncs.clear();
    for (const CFGElement &El : *B) {
      auto CS = El.getAs<CFGStmt>();
      if (!CS)
        continue;
      const Stmt *Elt = CS->getStmt();
      InUnsafeCode = S.isInSafeCUnsafeRegion(Elt->getBeginLoc());
      llvm::SaveAndRestore<const Stmt *> CensusAtElt(
          CensusAt, Check && SafeCBoundsCensus ? Elt : nullptr);
      if (Recording)
        Recording->Before[Elt].push_back(*St);
      if (Check) {
        checkAt(Elt);
        if (const auto *CE = dyn_cast<CallExpr>(Elt); CE && St->Live)
          checkRestrict(CE);
      }
      stepNode(Elt);
      if (Recording && !(*St == Recording->Before[Elt].back()))
        Recording->Changes.insert(Elt);
    }
    // The block that branches on a ?: condition forgets the last value: an
    // arm that is not a CFG element of its own leaves it unknown.
    if (const auto *CO =
            dyn_cast_or_null<ConditionalOperator>(B->getTerminatorStmt()))
      if (auto It = CondVars.find(CO); It != CondVars.end() && St->Live)
        forgetCond(CO, It->second);
  }

  void entryFacts() {
    for (const ParmVarDecl *P : getParams()) {
      if (auto X = intVar(P))
        addRange(*X, P->getType());
      if (const auto *CAT = P->getType()->getAs<CountAttributedType>();
          CAT && !CAT->isOrNull() &&
          CAT->getKind() == CountAttributedType::CountedBy)
        if (Term N = evalInt(CAT->getCountExpr()); N.Known) {
          assertLE(Term::cst(0), N, 0);
          if (int64_t Es = sizeOf(P->getType()->getPointeeType()); Es > 0)
            assertLE(N, Term::cst(Big / Es), 0);
        }
      if (isPtrVar(P)) {
        ObjSet O;
        if (restrictParam(P))
          O.add(P);
        else
          O.Outside = true;
        St->Objs[P] = O;
        if (P->getType()->isBidiIndexablePointerType()) {
          ghost(GhostOff, P);
          ghost(GhostCnt, P);
          St->Unit[P] = 1;
        }
      }
    }
    // Every caller proved the preconditions, as these atoms.
    if (const auto *FD = dyn_cast<FunctionDecl>(D)) {
      assumeCond(contracts(FD).Pre,
                 [&](const CLeaf &L) { return paramTerm(L); });
      for (const CLeaf &L : contracts(FD).PreTerminated) {
        if (L.K != CLeaf::Param || L.Idx >= FD->getNumParams())
          continue;
        const ParmVarDecl *P = FD->getParamDecl(L.Idx);
        if (isPtrVar(P)) {
          VarId GO = ghost(GhostOff, P), GC = ghost(GhostCnt, P);
          St->Unit[P] = 1;
          assertLE(Term::cst(0), Term::var(GO), 0);
          assertLE(Term::var(GO), Term::var(GC), 0);
        }
        PtrVal W = wholeOf(P);
        if (W.Known)
          assumeTerminated(W.Off, W.Nul, W.Cnt);
      }
    }
  }
  ArrayRef<ParmVarDecl *> getParams() const {
    if (const auto *FD = dyn_cast<FunctionDecl>(D))
      return FD->parameters();
    if (const auto *BD = dyn_cast<BlockDecl>(D))
      return BD->parameters();
    return {};
  }

  /// A local integer whose every write is a constant or a truth value, with
  /// the values written. A State that pins a flag live at a block to one of
  /// its values is kept apart there from the States that do not.
  struct Flag {
    const VarDecl *VD;
    VarId X;
    llvm::SmallVector<int64_t, 2> Values;
  };
  /// In VarId order.
  llvm::SmallVector<Flag, 2> Flags;
  /// Blocks that hold one State whatever its flags: those a back edge
  /// reaches, where widening depends on the order States arrive in, and those
  /// whose States outnumbered MaxStatesPerBlock, which n independent flags
  /// would make 2^n.
  llvm::DenseSet<const CFGBlock *> SingleState;
  static constexpr unsigned MaxStatesPerBlock = 8;
  static constexpr unsigned MaxPassesAtHead = 8;
  /// For each block, whether each flag may be live at its start: live at the
  /// end of every predecessor. A block with no entry keys every flag.
  llvm::DenseMap<const CFGBlock *, llvm::SmallVector<bool, 4>> FlagLiveIn;
  void findFlagLiveness() {
    if (Flags.empty() || !AC)
      return;
    LiveVariables *LV = AC->getAnalysis<LiveVariables>();
    if (!LV)
      return;
    for (const CFGBlock *B : *G) {
      llvm::SmallVector<bool, 4> LiveIn(Flags.size(), true);
      for (const CFGBlock::AdjacentBlock &P : B->preds())
        if (const CFGBlock *PB = P.getReachableBlock())
          for (unsigned I = 0; I < Flags.size(); ++I)
            LiveIn[I] = LiveIn[I] && LV->isLive(PB, Flags[I].VD);
      FlagLiveIn[B] = std::move(LiveIn);
    }
  }
  void findFlags(const Stmt *Body) {
    llvm::MapVector<const VarDecl *, llvm::SmallVector<int64_t, 2>> Written;
    llvm::DenseSet<const VarDecl *> OtherWrite;
    auto Note = [&](const VarDecl *VD, const Expr *V) {
      if (auto K = constant(V))
        Written[VD].push_back(*K);
      else if (truthValued(V))
        Written[VD].append({0, 1});
      else
        OtherWrite.insert(VD);
    };
    std::function<void(const Stmt *)> Walk = [&](const Stmt *S0) {
      if (!S0)
        return;
      if (const auto *DS = dyn_cast<DeclStmt>(S0))
        for (const Decl *Dc : DS->decls())
          if (const auto *VD = dyn_cast<VarDecl>(Dc); VD && VD->getInit())
            Note(VD, VD->getInit());
      if (const auto *BO = dyn_cast<BinaryOperator>(S0);
          BO && BO->isAssignmentOp())
        if (const VarDecl *VD = localDecl(BO->getLHS())) {
          if (BO->getOpcode() == BO_Assign)
            Note(VD, BO->getRHS());
          else
            OtherWrite.insert(VD);
        }
      if (const auto *UO = dyn_cast<UnaryOperator>(S0);
          UO && UO->isIncrementDecrementOp())
        if (const VarDecl *VD = localDecl(UO->getSubExpr()))
          OtherWrite.insert(VD);
      for (const Stmt *C : S0->children())
        Walk(C);
    };
    Walk(Body);
    for (auto &[VD, Values] : Written) {
      if (OtherWrite.count(VD) || isa<ParmVarDecl>(VD))
        continue;
      if (auto X = intVar(VD)) {
        llvm::sort(Values);
        Values.erase(std::unique(Values.begin(), Values.end()), Values.end());
        Flags.push_back({VD, *X, std::move(Values)});
      }
    }
    llvm::sort(Flags, [](const Flag &A, const Flag &B) { return A.X < B.X; });
  }
  using FlagKey = llvm::SmallVector<int64_t, 4>;
  static constexpr int64_t FlagUnknown = std::numeric_limits<int64_t>::min();
  FlagKey keyOf(const State &S, const CFGBlock *B) const {
    FlagKey K;
    if (SingleState.count(B)) {
      K.assign(Flags.size(), FlagUnknown);
      return K;
    }
    auto Live = FlagLiveIn.find(B);
    for (unsigned I = 0; I < Flags.size(); ++I) {
      auto L = S.lb(Flags[I].X), U = S.ub(Flags[I].X);
      bool Keyed = Live == FlagLiveIn.end() || Live->second[I];
      K.push_back(Keyed && L && U && *L == *U &&
                          llvm::binary_search(Flags[I].Values, *L)
                      ? *L
                      : FlagUnknown);
    }
    return K;
  }
  /// Orders the live States of block B by key and joins those that share one.
  void normalize(llvm::SmallVectorImpl<State> &List, const CFGBlock *B) const {
    llvm::SmallVector<std::pair<FlagKey, State>, 2> Keyed;
    for (State &S : List)
      if (S.Live)
        Keyed.push_back({keyOf(S, B), std::move(S)});
    llvm::stable_sort(
        Keyed, [](const auto &A, const auto &B) { return A.first < B.first; });
    List.clear();
    for (unsigned I = 0; I < Keyed.size(); ++I) {
      if (I > 0 && Keyed[I].first == Keyed[I - 1].first)
        joinInto(List.back(), Keyed[I].second);
      else
        List.push_back(std::move(Keyed[I].second));
    }
  }

  /// Adds to the State what holds where flag X is not 0.
  void meetGuard(VarId X) {
    const State::Guard *G = St->guardOf(X);
    if (!G || G->K == State::Guard::Unknown)
      return;
    if (G->K == State::Guard::None) {
      St->Live = false;
      return;
    }
    Bounds Under = G->D;
    for (auto &[K, V] : Under)
      St->addLE(State::fst(K), State::snd(K), V);
  }
  /// The bounds of Base with E assumed true, as a Guard of flag X.
  State::Guard guardWith(const State &Base, VarId X, const Expr *E) {
    State Under = Base;
    State *Saved = St;
    St = &Under;
    size_t NTemps = UsedTemps.size();
    assume(E, true);
    for (size_t I = NTemps; I < UsedTemps.size(); ++I)
      killVar(UsedTemps[I]);
    UsedTemps.resize(NTemps);
    St = Saved;
    if (!Under.Live)
      return {X, State::Guard::None, {}};
    return {X, State::Guard::Bounded, std::move(Under.D)};
  }
  /// The flag and the truth value of a write 'f = E' (or 'int f = E') of a
  /// pure truth value E to a flag f, or none.
  std::pair<const VarDecl *, const Expr *> truthWrite(const Stmt *Elt) const {
    const VarDecl *X = nullptr;
    const Expr *E = nullptr;
    if (const auto *BO = dyn_cast<BinaryOperator>(Elt);
        BO && BO->getOpcode() == BO_Assign) {
      if (const auto *DRE =
              dyn_cast<DeclRefExpr>(BO->getLHS()->IgnoreParenImpCasts()))
        X = dyn_cast<VarDecl>(DRE->getDecl());
      E = BO->getRHS();
    } else if (const auto *DS = dyn_cast<DeclStmt>(Elt);
               DS && DS->isSingleDecl()) {
      X = dyn_cast<VarDecl>(DS->getSingleDecl());
      E = X ? X->getInit() : nullptr;
    }
    if (!X || !E || !truthValued(E) || E->HasSideEffects(Ctx) ||
        llvm::none_of(Flags, [&](const Flag &F) { return F.VD == X; }))
      return {nullptr, nullptr};
    return {X, E};
  }

  std::optional<SourceLocation> report(const Obligation &O, const Failure &F);
  void record();
  void census(const Obligation &O, const Failure &F, SourceLocation ErrorAt);
  void censusSkip(SourceLocation ErrorAt, StringRef Reason) {
    if (!SafeCBoundsCensus || S.isInSafeCUnsafeRegion(ErrorAt))
      return;
    llvm::errs() << "safe-c-census: "
                 << Ctx.getSourceManager().getFileLoc(ErrorAt).printToString(
                        Ctx.getSourceManager())
                 << " skip " << Reason << "\n";
  }
  void checkPostParams();
};

void Analyzer::run() {
  Col.walk(D->getBody(), nullptr);
  Unsequenced =
      safeCUnsequenced(
          D->getBody(), [&](const Expr *L) { return storageKey(L); },
          [](const std::string &A, const std::string &B) { return A == B; })
          .Reads;
  findFreshVars(D->getBody());
  findArms(D->getBody());
  checkWrites();
  findRestrictCalls();
  deriveIndexedOffsets(D->getBody());
  findFlags(D->getBody());
  findFlagLiveness();
  const auto *FD = dyn_cast<FunctionDecl>(D);
  bool HasPost = FD && (!contracts(FD).Post.empty() ||
                        !contracts(FD).PostTerminated.empty() ||
                        !contracts(FD).PostTerminatedIfNonZero.empty());
  if (HasPost) {
    checkPostParams();
    for (const ReturnStmt *RS : Col.Returns)
      if (const Expr *RV = RS->getRetValue())
        Col.Obls.push_back({RV, OblKind::Post, RS});
  }
  if (Col.Obls.empty() && !HasPost && RestrictCalls.empty())
    return;
  for (unsigned I = 0; I < Col.Obls.size(); ++I) {
    const Obligation &O = Col.Obls[I];
    const Stmt *T =
        O.At ? O.At
        : (O.Kind == OblKind::BoundsCheck || O.Kind == OblKind::FlexCount)
            ? triggerOf(O.E)
            : O.E;
    Triggers[T].push_back(I);
  }
  if (!G) {
    reportRestrictCalls();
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
    for (const CFGBlock *B : RPO)
      for (const CFGBlock::AdjacentBlock &P : B->preds())
        if (const CFGBlock *PB = P.getReachableBlock();
            PB && Index.count(PB) && Index[PB] >= Index[B])
          SingleState.insert(B);
  }

  llvm::DenseMap<const CFGBlock *, llvm::SmallVector<State, 1>> In;
  State Entry;
  Entry.Live = true;
  Entry.Deps = &Deps;
  St = &Entry;
  entryFacts();
  for (const Flag &F : Flags)
    Entry.Guards.push_back({F.X, State::Guard::Bounded, Entry.D});
  Entry.limitGuards();
  In[&G->getEntry()].push_back(Entry);

  Thresholds Cands;
  {
    State Scratch = Entry;
    St = &Scratch;
    auto Bare = [&](const Expr *E) {
      for (;;) {
        E = E->IgnoreParens();
        const auto *CE = dyn_cast<CastExpr>(E);
        if (!CE ||
            (CE->getCastKind() != CK_IntegralCast &&
             CE->getCastKind() != CK_NoOp) ||
            !CE->getSubExpr()->getType()->isIntegralOrEnumerationType())
          return E;
        E = CE->getSubExpr();
      }
    };
    auto Record = [&](Term X, Term Y, int64_t C) {
      if (!X.Known || !Y.Known || X.V == Y.V || (X.V != Zero && X.S != 1) ||
          (Y.V != Zero && Y.S != 1))
        return;
      int64_t Bound, Past;
      if (addOv(C, Y.C, Bound) || addOv(Bound, -X.C, Bound) ||
          addOv(Bound, 1, Past))
        return;
      auto &L = Cands[State::key(X.V, Y.V)];
      L.push_back(Bound);
      L.push_back(Past);
    };
    std::function<void(const Expr *)> Collect = [&](const Expr *E) {
      E = E->IgnoreParenImpCasts();
      if (const auto *CE = dyn_cast<CallExpr>(E);
          CE && CE->getNumArgs() >= 1 &&
          (CE->getBuiltinCallee() == Builtin::BI__builtin_expect ||
           CE->getBuiltinCallee() ==
               Builtin::BI__builtin_expect_with_probability))
        return Collect(CE->getArg(0));
      const auto *BO = dyn_cast<BinaryOperator>(E);
      if (!BO)
        return;
      if (BO->getOpcode() == BO_EQ || BO->getOpcode() == BO_NE)
        for (const Expr *Z : {BO->getLHS(), BO->getRHS()})
          if (auto C = constant(Z); C && *C == 0)
            Collect(Z == BO->getLHS() ? BO->getRHS() : BO->getLHS());
      if (BO->isLogicalOp() || ((BO->getOpcode() == BO_And ||
                                 BO->getOpcode() == BO_Or) &&
                                truthValued(BO))) {
        Collect(BO->getLHS());
        Collect(BO->getRHS());
        return;
      }
      if (!BO->isRelationalOp() && BO->getOpcode() != BO_EQ)
        return;
      auto HeadValue = [&](const Expr *E) -> std::optional<Term> {
        E = Bare(E);
        int64_t Step = 0;
        if (const auto *UO = dyn_cast<UnaryOperator>(E);
            UO && UO->isIncrementDecrementOp()) {
          if (UO->isPrefix())
            Step = UO->isIncrementOp() ? 1 : -1;
          E = Bare(UO->getSubExpr());
        }
        if (!E->getType()->isIntegralOrEnumerationType() ||
            E->HasSideEffects(Ctx))
          return std::nullopt;
        return addTerms(evalInt(E), Term::cst(Step));
      };
      auto PtrOffset = [&](const Expr *E) -> std::optional<Term> {
        const VarDecl *VD = localDecl(E->IgnoreParenImpCasts());
        if (!VD || !isPtrVar(VD))
          return std::nullopt;
        return Term::var(ghost(GhostOff, VD));
      };
      auto DifferenceOffsets =
          [&](const Expr *X) -> std::optional<std::pair<Term, Term>> {
        const auto *S = dyn_cast<BinaryOperator>(X->IgnoreParenCasts());
        if (!S || S->getOpcode() != BO_Sub ||
            !S->getLHS()->getType()->isPointerType() ||
            pointeeSize(S->getLHS()->getType()) !=
                pointeeSize(S->getRHS()->getType()))
          return std::nullopt;
        auto A = PtrOffset(S->getLHS()), B = PtrOffset(S->getRHS());
        if (!A || !B)
          return std::nullopt;
        return std::pair(*A, *B);
      };
      std::function<void(const Expr *)> Differences = [&](const Expr *X) {
        if (auto AB = DifferenceOffsets(X)) {
          Record(AB->second, AB->first, -1);
          return Record(AB->second, AB->first, 0);
        }
        if (const auto *S = dyn_cast<BinaryOperator>(X->IgnoreParenCasts())) {
          Differences(S->getLHS());
          Differences(S->getRHS());
        }
      };
      std::optional<Term> HL, HR;
      if (!BO->getLHS()->getType()->isPointerType()) {
        Differences(BO->getLHS());
        Differences(BO->getRHS());
      }
      if (BO->getLHS()->getType()->isPointerType()) {
        if (pointeeSize(BO->getLHS()->getType()) ==
            pointeeSize(BO->getRHS()->getType())) {
          HL = PtrOffset(BO->getLHS());
          HR = PtrOffset(BO->getRHS());
        }
      } else if (auto AB = DifferenceOffsets(BO->getLHS())) {
        if (auto K = constant(BO->getRHS())) {
          HL = AB->first;
          HR = addTerms(AB->second, Term::cst(*K));
        }
      } else if (auto AB = DifferenceOffsets(BO->getRHS())) {
        if (auto K = constant(BO->getLHS())) {
          HL = addTerms(AB->second, Term::cst(*K));
          HR = AB->first;
        }
      } else {
        HL = HeadValue(BO->getLHS());
        HR = HeadValue(BO->getRHS());
      }
      if (!HL || !HR)
        return;
      Term TL = *HL, TR = *HR;
      if (BO->getOpcode() == BO_EQ) {
        Record(TL, TR, 0);
        return Record(TR, TL, 0);
      }
      bool Strict = BO->getOpcode() == BO_LT || BO->getOpcode() == BO_GT;
      if (BO->getOpcode() == BO_GT || BO->getOpcode() == BO_GE)
        std::swap(TL, TR);
      Record(TL, TR, Strict ? -1 : 0);
      Record(TR, TL, Strict ? 0 : -1);
    };
    for (const CFGBlock *B : RPO)
      if (B->succ_size() == 2)
        if (const auto *Cond = dyn_cast_or_null<Expr>(
                B->getTerminatorCondition(/*StripParens=*/false)))
          Collect(Cond);
    for (const Obligation &O : Col.Obls)
      if (O.Kind == OblKind::LoopInv)
        for (const CCmp &Cmp : loopCond(O.E))
          for (const CAtom &A : Cmp.Atoms) {
            int64_t Below = A.C;
            if (!A.NE || !addOv(A.C, -1, Below))
              Record(A.X.K == CLeaf::None ? Term::cst(0) : loopLeaf(A.X),
                     A.Y.K == CLeaf::None ? Term::cst(0) : loopLeaf(A.Y),
                     Below);
          }
    dropTemps();
  }

  auto OutAlong = [&](const CFGBlock *B, unsigned Idx, const CFGBlock *Succ,
                      const State &Cur) {
    State Out = Cur;
    St = &Out;
    if (Out.Live)
      edge(B, Idx, Succ);
    dropTemps();
    if (Out.Live)
      if (auto Live = FlagLiveIn.find(Succ); Live != FlagLiveIn.end())
        for (unsigned I = 0; I < Flags.size(); ++I)
          if (!Live->second[I])
            Out.Guards[I].set(State::Guard::Unknown);
    return Out;
  };

  using BlockStates =
      llvm::DenseMap<const CFGBlock *, llvm::SmallVector<State, 1>>;
  using RefinementCounts =
      std::map<std::pair<const CFGBlock *, FlagKey>, unsigned>;
  const unsigned MaxRefinements = 8;
  auto Arrive = [&](BlockStates &In, const CFGBlock *Succ, State &Out,
                    bool WidenHere, RefinementCounts &Refinements,
                    llvm::DenseSet<const CFGBlock *> &Widened,
                    llvm::DenseSet<const CFGBlock *> &Capped) {
    FlagKey K = keyOf(Out, Succ);
    llvm::SmallVector<State, 1> &List = In[Succ];
    auto Same = llvm::find_if(
        List, [&](const State &S) { return keyOf(S, Succ) == K; });
    State Old = Same != List.end() ? *Same : State();
    State Seen = Old;
    bool Defined = defineDerived(Old, Out);
    State New = Old;
    joinInto(New, Out);
    if (WidenHere) {
      widen(New, Old, Cands);
      Widened.insert(Succ);
    }
    State Weaker = Seen;
    joinInto(Weaker, New);
    bool Grew = !(Weaker == Seen);
    bool Refined = !Grew && (Defined || !(New == Old)) &&
                   ++Refinements[{Succ, K}] <= MaxRefinements;
    if (Grew || Refined)
      Old = std::move(New);
    if (Same != List.end())
      *Same = std::move(Old);
    else
      List.push_back(std::move(Old));
    normalize(List, Succ);
    if (List.size() > MaxStatesPerBlock) {
      SingleState.insert(Succ);
      Capped.insert(Succ);
      normalize(List, Succ);
    }
    return Grew || Refined;
  };

  // Iterate to a fixed point, widening at loop heads.
  llvm::DenseMap<const CFGBlock *, unsigned> Visits;
  llvm::DenseSet<const CFGBlock *> Widened;
  llvm::DenseSet<const CFGBlock *> Capped;
  RefinementCounts Refinements;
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
    llvm::SmallVector<State, 1> Curs = In[B];
    for (State &Cur : Curs) {
      if (Widened.count(B))
        Cur.close();
      St = &Cur;
      if (Cur.Live)
        runBlock(B, /*Check=*/false);
      unsigned SI = 0;
      for (const CFGBlock::AdjacentBlock &Adj : B->succs()) {
        const CFGBlock *Succ = Adj.getReachableBlock();
        unsigned Idx = SI++;
        if (!Succ || !Index.count(Succ))
          continue;
        State Out = OutAlong(B, Idx, Succ, Cur);
        St = &Out;
        if (!Out.Live)
          continue;
        if (Arrive(In, Succ, Out, Index[Succ] <= BI, Refinements, Widened,
                   Capped))
          Work.insert(Index[Succ]);
      }
    }
  }

  CensusStatesOf.GaveUp = GaveUp;
  CensusStatesOf.Widened = Widened;
  CensusStatesOf.Capped = Capped;
  if (GaveUp)
    reportRestrictCalls();
  if (!GaveUp) {
    bool ReportedEnd = false;
    llvm::SaveAndRestore<CensusRecord *> RecordChecks(
        Recording, SafeCBoundsCensus ? &CensusStatesOf : nullptr);
    for (const CFGBlock *B : *G) {
      llvm::SmallVector<State, 1> Curs = In.lookup(B);
      if (Curs.empty())
        Curs.emplace_back();
      for (State &Cur : Curs) {
        if (Widened.count(B))
          Cur.close();
        St = &Cur;
        runBlock(B, /*Check=*/true);
        // A _Post holds at every return; leaving by the end of the body is
        // one with no value to prove it of.
        if (HasPost && !ReportedEnd && Cur.Live && !B->hasNoReturnElement() &&
            llvm::is_contained(B->succs(), &G->getExit()) &&
            llvm::none_of(*B, [](const CFGElement &El) {
              auto CS = El.getAs<CFGStmt>();
              return CS && isa<ReturnStmt>(CS->getStmt());
            })) {
          S.SafeCDiag(FD->getBody()->getEndLoc(), "contract-post-end") << FD;
          ReportedEnd = true;
        }
        if (SafeCBoundsCensus) {
          unsigned SI = 0;
          for (const CFGBlock::AdjacentBlock &Adj : B->succs()) {
            const CFGBlock *Succ = Adj.getReachableBlock();
            unsigned Idx = SI++;
            if (Succ && Index.count(Succ))
              CensusStatesOf.Edge[{B, Idx}].push_back(
                  OutAlong(B, Idx, Succ, Cur));
          }
        }
      }
    }
  }

  auto IsBackEdge = [&](const CFGBlock *P, const CFGBlock *H) {
    return Index.count(P) && Index.count(H) && Index[P] >= Index[H];
  };
  auto RunPasses = [&](const CFGBlock *H) {
    LoopPasses LP;
    llvm::DenseSet<const CFGBlock *> Body{H};
    std::vector<const CFGBlock *> Stack;
    for (const CFGBlock *P : H->preds())
      if (P && IsBackEdge(P, H) && Body.insert(P).second)
        Stack.push_back(P);
    while (!Stack.empty()) {
      const CFGBlock *B = Stack.back();
      Stack.pop_back();
      for (const CFGBlock *P : B->preds())
        if (P && Index.count(P) && Body.insert(P).second)
          Stack.push_back(P);
    }
    llvm::SaveAndRestore<llvm::DenseSet<const CFGBlock *>> KeepSingle(
        SingleState, SingleState);
    State *Outer = St;
    llvm::scope_exit Restore([&] { St = Outer; });
    RefinementCounts HeadRefinements;
    llvm::DenseSet<const CFGBlock *> HeadWidened, HeadCapped;
    BlockStates Entry;
    for (const CFGBlock *P : H->preds()) {
      if (!P || IsBackEdge(P, H))
        continue;
      unsigned SI = 0;
      for (const CFGBlock::AdjacentBlock &Adj : P->succs()) {
        unsigned I = SI++;
        if (Adj.getReachableBlock() != H)
          continue;
        auto It = CensusStatesOf.Edge.find({P, I});
        if (It == CensusStatesOf.Edge.end())
          continue;
        for (State Out : It->second) {
          St = &Out;
          if (Out.Live)
            Arrive(Entry, H, Out, false, HeadRefinements, HeadWidened,
                   HeadCapped);
        }
      }
    }
    llvm::SmallVector<State, 1> Head = Entry.lookup(H);
    LP.Head.push_back(Head);
    for (unsigned K = 0; K < MaxPassesAtHead; ++K) {
      CensusRecord Rec;
      BlockStates PIn;
      PIn[H] = Head;
      RefinementCounts PRefinements;
      llvm::DenseMap<const CFGBlock *, unsigned> PVisits;
      std::set<unsigned> PWork{Index[H]};
      bool PassGaveUp = false;
      while (!PWork.empty()) {
        unsigned BI = *PWork.begin();
        PWork.erase(PWork.begin());
        const CFGBlock *B = RPO[BI];
        if (++PVisits[B] > 40) {
          PassGaveUp = true;
          break;
        }
        llvm::SmallVector<State, 1> Curs = PIn[B];
        for (State &Cur : Curs) {
          if (Rec.Widened.count(B))
            Cur.close();
          St = &Cur;
          if (Cur.Live)
            runBlock(B, /*Check=*/false);
          unsigned SI = 0;
          for (const CFGBlock::AdjacentBlock &Adj : B->succs()) {
            const CFGBlock *Succ = Adj.getReachableBlock();
            unsigned Idx = SI++;
            if (!Succ || Succ == H || !Body.count(Succ))
              continue;
            State Out = OutAlong(B, Idx, Succ, Cur);
            St = &Out;
            if (!Out.Live)
              continue;
            if (Arrive(PIn, Succ, Out, Index[Succ] <= BI, PRefinements,
                       Rec.Widened, Rec.Capped))
              PWork.insert(Index[Succ]);
          }
        }
      }
      if (PassGaveUp) {
        LP.GaveUp = true;
        return LP;
      }
      BlockStates Next = Entry;
      {
        llvm::SaveAndRestore<CensusRecord *> RecordPass(Recording, &Rec);
        for (const CFGBlock *B : RPO) {
          if (!Body.count(B))
            continue;
          llvm::SmallVector<State, 1> Curs = PIn.lookup(B);
          if (Curs.empty())
            Curs.emplace_back();
          for (State &Cur : Curs) {
            if (Rec.Widened.count(B))
              Cur.close();
            St = &Cur;
            runBlock(B, /*Check=*/false);
            unsigned SI = 0;
            for (const CFGBlock::AdjacentBlock &Adj : B->succs()) {
              const CFGBlock *Succ = Adj.getReachableBlock();
              unsigned Idx = SI++;
              if (!Succ || !Index.count(Succ))
                continue;
              State Out = OutAlong(B, Idx, Succ, Cur);
              Rec.Edge[{B, Idx}].push_back(Out);
              St = &Out;
              if (Succ == H && IsBackEdge(B, H) && Out.Live)
                Arrive(Next, H, Out, false, HeadRefinements, HeadWidened,
                       HeadCapped);
            }
          }
        }
      }
      LP.Pass.push_back(std::move(Rec));
      Head = Next.lookup(H);
      LP.Head.push_back(Head);
    }
    return LP;
  };
  if (SafeCBoundsCensus && !GaveUp) {
    CensusStatesOf.IsBackEdge = IsBackEdge;
    CensusStatesOf.PassesOf = RunPasses;
  }
  record();
  CensusStatesOf.PassesOf = nullptr;
  CensusStatesOf.IsBackEdge = nullptr;
}

void Analyzer::checkPostParams() {
  const auto *FD = cast<FunctionDecl>(D);
  llvm::SmallDenseSet<unsigned, 4> Done;
  const FnContracts &C = contracts(FD);
  for (const CLeaf &L : llvm::concat<const CLeaf>(
           C.PostTerminated, C.PostTerminatedIfNonZero)) {
    if (L.K != CLeaf::Param || L.Idx >= FD->getNumParams() ||
        !Done.insert(L.Idx).second)
      continue;
    const ParmVarDecl *P = FD->getParamDecl(L.Idx);
    auto It = Col.ParamWrites.find(P);
    if (It != Col.ParamWrites.end())
      S.SafeCDiag(It->second.first, "contract-post-param")
          << P << FD << (It->second.second ? 1 : 0);
  }
  for (const CCmp &Cmp : contracts(FD).Post)
    for (const CAtom &A : Cmp.Atoms)
      for (const CLeaf *L : {&A.X, &A.Y}) {
        if (L->K != CLeaf::Param || L->Idx >= FD->getNumParams() ||
            !Done.insert(L->Idx).second)
          continue;
        const ParmVarDecl *P = FD->getParamDecl(L->Idx);
        auto It = Col.ParamWrites.find(P);
        if (It != Col.ParamWrites.end())
          S.SafeCDiag(It->second.first, "contract-post-param")
              << P << FD << (It->second.second ? 1 : 0);
      }
}

void Analyzer::checkGlobal(const VarDecl *VD) {
  State Live;
  Live.Live = true;
  Live.Deps = &Deps;
  St = &Live;
  if (!VD->getInit()) {
    Failure F;
    if (!zeroOk(VD->getType(), F))
      checkSafeCInvariantZero(S, VD->getLocation(), VD->getType());
    return;
  }
  // Every initializer list in it, nested ones included.
  llvm::SmallVector<const Stmt *, 16> Work{VD->getInit()};
  while (!Work.empty()) {
    const Stmt *E = Work.pop_back_val();
    if (!E)
      continue;
    if (const auto *ILE = dyn_cast<InitListExpr>(E);
        ILE && safeCInvariantIn(Ctx, ILE->getType())) {
      Failure F;
      if (!proveInvInit(ILE, F))
        if (std::optional<SourceLocation> At =
                reportContract({ILE, OblKind::InvInit}, F))
          censusSkip(*At, "kind");
    }
    for (const Stmt *C : E->children())
      Work.push_back(C);
  }
}

std::optional<SourceLocation> Analyzer::report(const Obligation &O,
                                               const Failure &F) {
  const Expr *E = O.E;
  SourceLocation Loc = E->getExprLoc();
  auto Note = [&](StringRef Key) { return S.SafeCDiag(Loc, Key); };
  switch (O.Kind) {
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
      // The contract that would carry the check instead: a _Pre for a
      // parameter, an _Invariant for a field, a _Post for a call's result.
      auto IsParamName = [&](StringRef T) {
        return llvm::any_of(getParams(), [&](const ParmVarDecl *P) {
          return P->getIdentifier() && P->getName() == T;
        });
      };
      if (DRE && isa<ParmVarDecl>(DRE->getDecl())) {
        if (Num || IsParamName(N))
          Note("bounds-note-param-pre") << I << Check << Base << Cond;
        else
          Note("bounds-note-param") << I << Check << Base;
        return Loc;
      }
      if (const auto *ME = dyn_cast<MemberExpr>(Idx)) {
        const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
        std::string Obj = text(ME->getBase()->IgnoreImpCasts()) +
                          (ME->isArrow() ? "->" : ".");
        // The count as the struct names it: a constant or a sibling field.
        std::string M = Num                             ? N
                        : StringRef(N).starts_with(Obj) ? N.substr(Obj.size())
                                                        : std::string();
        if (FD && FD->getIdentifier() && !FD->getParent()->isUnion() &&
            !M.empty() && llvm::all_of(M, [](char C) {
              return llvm::isAlnum(C) || C == '_';
            })) {
          std::string Name = FD->getNameAsString();
          std::string Inv = F.LowerFails && F.UpperFails
                                ? "0 <= " + Name + " && " + Name + " < " + M
                            : F.LowerFails ? Name + " >= 0"
                                           : Name + " < " + M;
          QualType RT = ME->getBase()->getType();
          if (ME->isArrow())
            RT = RT->getPointeeType();
          Note("bounds-note-field") << Check << RT.getUnqualifiedType() << Inv;
          return Loc;
        }
      }
      // A call's result, directly or through the local it initialized.
      const CallExpr *Call = dyn_cast<CallExpr>(Idx);
      if (DRE)
        if (const auto *VD = dyn_cast<VarDecl>(DRE->getDecl());
            VD && VD->hasLocalStorage() && VD->getInit())
          Call = dyn_cast<CallExpr>(VD->getInit()->IgnoreParenImpCasts());
      if (Call && Call->getDirectCallee() &&
          !safec::isLibraryFunction(Ctx, Call->getDirectCallee())) {
        Note("bounds-note-result") << Check << Call->getDirectCallee();
        return Loc;
      }
      Note("bounds-note-check") << Check;
      return Loc;
    }
    S.SafeCDiag(Loc, "bounds-subscript-unknown")
        << text(ASE) << Base << (F.BoundsKnown ? 1 : 0);
    Note(F.BoundsKnown ? "bounds-note-offset" : "bounds-note-unknown");
    return Loc;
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
    return Loc;
  }
  case OblKind::ToIndexable:
  case OblKind::IndexableArith:
    S.SafeCDiag(Loc, "bounds-indexable") << text(E);
    return Loc;
  case OblKind::BoundsCheck: {
    const Stmt *Guard = triggerOf(E);
    if (const auto *CE = dyn_cast<CallExpr>(Guard)) {
      const FunctionDecl *FD = CE->getDirectCallee();
      Loc = CE->getExprLoc();
      S.SafeCDiag(Loc, "bounds-call")
          << (safec::isLibraryFunction(Ctx, FD) ? 1 : 0)
          << (FD ? FD->getName() : StringRef("this function"));
      Note("bounds-note-call");
      return Loc;
    }
    if (const auto *GE = dyn_cast<Expr>(Guard))
      Loc = GE->getExprLoc();
    S.SafeCDiag(Loc, "bounds-count-assign");
    Note("bounds-note-count-assign");
    return Loc;
  }
  case OblKind::Ctype: {
    const auto *CE = cast<CallExpr>(E);
    std::string Arg = text(CE->getArg(0)->IgnoreImpCasts());
    S.SafeCDiag(Loc, "bounds-ctype") << CE->getDirectCallee()->getName();
    Note("bounds-note-ctype") << Arg;
    return Loc;
  }
  case OblKind::FlexCount:
    if (const auto *GE = dyn_cast<Expr>(triggerOf(E)))
      Loc = GE->getExprLoc();
    S.SafeCDiag(Loc, "bounds-flex");
    return Loc;
  case OblKind::TermStep:
    S.SafeCDiag(Loc, "bounds-term-step") << text(E);
    return Loc;
  case OblKind::TermAssign:
    S.SafeCDiag(Loc, "bounds-term-assign") << text(E);
    return Loc;
  case OblKind::TermFromIndexable:
    S.SafeCDiag(Loc, "bounds-term-from");
    return Loc;
  case OblKind::Pre:
  case OblKind::Post:
  case OblKind::InvWrite:
  case OblKind::InvInit:
  case OblKind::LoopInv:
    return reportContract(O, F);
  }
}

/// A condition as written, with each leaf spelled by Leaf (an argument, the
/// returned value, a field of an object), the outer comparison negated if
/// asked: the check to write.
std::string
Analyzer::renderCond(const Expr *E, ContractOwner Owner, SafeCContractKind K,
                     llvm::function_ref<std::string(const CLeaf &)> Leaf,
                     bool Negate) {
  CondReader R(Ctx, K, Owner);
  std::function<std::string(const Expr *, bool)> Go = [&](const Expr *E,
                                                          bool Top) {
    if (const auto *PE = dyn_cast<ParenExpr>(E))
      return "(" + Go(PE->getSubExpr(), false) + ")";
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
        isa<ArraySubscriptExpr>(E))
      if (auto L = R.leaf(E)) {
        std::string T = Leaf(*L);
        std::string Plain = T;
        for (size_t P; (P = Plain.find("->")) != std::string::npos;)
          Plain.erase(P, 2);
        if (Plain.find_first_of(" +-*/%<>=!&|^?:,") != std::string::npos)
          return "(" + T + ")";
        return T;
      }
    return text(E);
  };
  return Go(E, true);
}

/// The condition of an 'if' that rules out what a comparison needs. Without
/// arithmetic it is the comparison negated; with it, the atom that failed in
/// a form whose arithmetic cannot wrap ('off + 4 <= n' gives
/// 'n < 4 || off > n - 4').
std::string
Analyzer::checkFor(const CCmp &Cmp, unsigned Atom, ContractOwner Owner,
                   SafeCContractKind K,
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
    return renderCond(Cmp.Src, Owner, K, Leaf, /*Negate=*/true);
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
  // X - Y <= C fails: X - Y > C. (X - Y != C fails: X - Y == C.)
  if (A.Y.K == CLeaf::None)
    return Side(A.X) + (A.NE ? " == " : " > ") + C;
  if (A.X.K == CLeaf::None)
    return Side(A.Y) + (A.NE ? " == " : " < ") + MinusC;
  std::string X = Side(A.X), Y = Side(A.Y);
  if (A.NE)
    return X + " == " + Y + (A.C ? (A.C > 0 ? " + " + C : " - " + MinusC) : "");
  if (A.C == 0)
    return X + " > " + Y;
  if (A.C < 0)
    return Y + " < " + MinusC + " || " + X + " > " + Y + " - " + MinusC;
  return X + " > " + Y + " + " + C;
}

std::optional<SourceLocation> Analyzer::reportContract(const Obligation &O,
                                                       const Failure &F) {
  const Expr *E = O.E;
  unsigned I = F.Cmp >= 0 ? unsigned(F.Cmp) : 0;
  auto Field = [&](const MemberExpr *ME, const FieldDecl *FD) {
    return text(ME->getBase()->IgnoreImpCasts()) +
           (ME->isArrow() ? "->" : ".") + FD->getNameAsString();
  };
  if (F.Terminated >= 0 && O.Kind == OblKind::Pre) {
    const auto *CE = cast<CallExpr>(E);
    ContractOwner Callee = calleeContractDecl(CE);
    const CLeaf &L = contracts(Callee).PreTerminated[F.Terminated];
    std::string Cond = "_Terminated(" +
                       (L.Idx < CE->getNumArgs()
                            ? text(CE->getArg(L.Idx)->IgnoreImpCasts())
                            : std::string("?")) +
                       ")";
    if (const ValueDecl *Named = calleeNamed(CE))
      S.SafeCDiag(CE->getExprLoc(), "contract-pre") << Cond << Named;
    else
      S.SafeCDiag(CE->getExprLoc(), "contract-pre-unnamed") << Cond;
    return CE->getExprLoc();
  }
  if (F.Terminated >= 0 && O.Kind == OblKind::Post) {
    const auto *Fn = cast<FunctionDecl>(D);
    const FnContracts &C = contracts(Fn);
    const CLeaf &L =
        unsigned(F.Terminated) < C.PostTerminated.size()
            ? C.PostTerminated[F.Terminated]
            : C.PostTerminatedIfNonZero[F.Terminated - C.PostTerminated.size()];
    S.SafeCDiag(cast<ReturnStmt>(O.At)->getReturnLoc(), "contract-post")
        << ("_Terminated(" +
            (L.K == CLeaf::Result ? text(E->IgnoreImpCasts())
                                  : Fn->getParamDecl(L.Idx)->getNameAsString()) +
            ")")
        << Fn;
    return cast<ReturnStmt>(O.At)->getReturnLoc();
  }
  switch (O.Kind) {
  case OblKind::LoopInv: {
    if (F.Operand) {
      S.SafeCDiag(F.Operand->getExprLoc(), "contract-loop-operand")
          << text(F.Operand);
      return F.Operand->getExprLoc();
    }
    CCond C = loopCond(E);
    if (I >= C.size() || !C[I].Src)
      return std::nullopt;
    S.SafeCDiag(C[I].Src->getExprLoc(), "contract-loop") << text(C[I].Src);
    return C[I].Src->getExprLoc();
  }
  case OblKind::Pre: {
    const auto *CE = cast<CallExpr>(E);
    ContractOwner Callee = calleeContractDecl(CE);
    const CCond &C = contracts(Callee).Pre;
    if (I >= C.size() || !C[I].Src)
      return std::nullopt;
    auto Leaf = [&](const CLeaf &L) -> std::string {
      if (L.K == CLeaf::Param && L.Idx < CE->getNumArgs())
        return text(CE->getArg(L.Idx)->IgnoreImpCasts());
      return "?";
    };
    ContractOwner Owner = Callee;
    if (const auto *FD = dyn_cast_if_present<FunctionDecl>(
            dyn_cast_if_present<const Decl *>(Callee)))
      Owner = FD->getType()->getAs<FunctionProtoType>();
    std::string Cond =
        renderCond(C[I].Src, Owner, SafeCContractKind::Pre, Leaf, false);
    if (const ValueDecl *Named = calleeNamed(CE))
      S.SafeCDiag(CE->getExprLoc(), "contract-pre") << Cond << Named;
    else
      S.SafeCDiag(CE->getExprLoc(), "contract-pre-unnamed") << Cond;
    SourceLocation PreAt = C[I].Src->getExprLoc();
    if (const auto *FD = dyn_cast_if_present<FunctionDecl>(
            dyn_cast_if_present<const Decl *>(Callee)))
      if (const auto *FPT = FD->getType()->getAs<FunctionProtoType>())
        PreAt = writtenAt<SafeCPreAttr>(
            Ctx.getSourceManager(), FD,
            FPT->getExtraAttributeInfo().SafeCPre, C[I].Src);
    S.SafeCDiag(PreAt, "contract-note-pre");
    S.SafeCDiag(CE->getExprLoc(), "contract-note-pre-check")
        << ("if (" +
            checkFor(C[I], F.Atom, Owner, SafeCContractKind::Pre, Leaf) +
            ") return -1;");
    return CE->getExprLoc();
  }
  case OblKind::Post: {
    const auto *FD = cast<FunctionDecl>(D);
    const CCond &C = contracts(FD).Post;
    if (I >= C.size() || !C[I].Src)
      return std::nullopt;
    auto Leaf = [&](const CLeaf &L) -> std::string {
      if (L.K == CLeaf::Result)
        return text(E->IgnoreImpCasts());
      if (L.K == CLeaf::Param && L.Idx < FD->getNumParams())
        return FD->getParamDecl(L.Idx)->getNameAsString();
      return "?";
    };
    ContractOwner Owner = FD->getType()->getAs<FunctionProtoType>();
    S.SafeCDiag(cast<ReturnStmt>(O.At)->getReturnLoc(), "contract-post")
        << renderCond(C[I].Src, Owner, SafeCContractKind::Post, Leaf, false)
        << FD;
    SourceLocation PostAt = C[I].Src->getExprLoc();
    if (const auto *FPT = FD->getType()->getAs<FunctionProtoType>())
      PostAt = writtenAt<SafeCPostAttr>(Ctx.getSourceManager(), FD,
                                        FPT->getExtraAttributeInfo().SafeCPost,
                                        C[I].Src);
    S.SafeCDiag(PostAt, "contract-note-post");
    S.SafeCDiag(E->getExprLoc(), "contract-note-post-check")
        << renderCond(C[I].Src, Owner, SafeCContractKind::Post, Leaf, true);
    return cast<ReturnStmt>(O.At)->getReturnLoc();
  }
  case OblKind::InvWrite: {
    InvWriteInfo W = invWriteOf(E);
    const RecordDecl *RD = W.FD->getParent();
    const CCond &C = invariant(RD);
    if (I >= C.size() || !C[I].Src)
      return std::nullopt;
    std::string Self = W.Element ? text(W.Element) : Field(W.ME, W.FD), New;
    if (isa<CallExpr>(E)) {
      // _Take: the counts become 0; the other fields the condition names
      // must allow that before it.
      auto Leaf = [&](const CLeaf &L) -> std::string {
        if (L.K != CLeaf::Field)
          return "?";
        return llvm::is_contained(W.Counts, L.FD) ? "0" : Field(W.ME, L.FD);
      };
      std::string Set;
      for (const CAtom &A : C[I].Atoms)
        for (const CLeaf *L : {&A.X, &A.Y})
          if (L->K == CLeaf::Field && !llvm::is_contained(W.Counts, L->FD)) {
            std::string One = Field(W.ME, L->FD) + " = 0";
            if (Set.find(One) == std::string::npos)
              Set += (Set.empty() ? "" : "; ") + One;
          }
      QualType RT = W.ME->getBase()->getType();
      if (W.ME->isArrow())
        RT = RT->getPointeeType();
      S.SafeCDiag(E->getExprLoc(), "invariant-write")
          << renderCond(C[I].Src, RD->getDefinition(),
                        SafeCContractKind::Invariant, Leaf, false)
          << Self << RT.getUnqualifiedType();
      S.SafeCDiag(C[I].Src->getExprLoc(), "invariant-note");
      S.SafeCDiag(E->getExprLoc(), "invariant-note-take")
          << Field(W.ME, W.Self) << Self
          << (Set.empty() ? std::string("the other fields") : "'" + Set + ";'");
      return E->getExprLoc();
    }
    if (const auto *BO = dyn_cast<BinaryOperator>(E)) {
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
        << renderCond(C[I].Src, Def, SafeCContractKind::Invariant, Leaf, false)
        << Self << RT.getUnqualifiedType();
    S.SafeCDiag(C[I].Src->getExprLoc(), "invariant-note");
    S.SafeCDiag(E->getExprLoc(), "invariant-note-check")
        << ("if (" +
            checkFor(C[I], F.Atom, Def, SafeCContractKind::Invariant, Leaf) +
            ") return -1;");
    return E->getExprLoc();
  }
  case OblKind::InvInit: {
    const auto *ILE = cast<InitListExpr>(E);
    // A part the list leaves zero.
    if (F.ZeroRecord) {
      checkSafeCInvariantZero(S, ILE->getBeginLoc(),
                              Ctx.getCanonicalTagType(F.ZeroRecord));
      return std::nullopt;
    }
    const RecordDecl *RD = ILE->getType()->getAsRecordDecl();
    const CCond &C = RD ? invariant(RD) : CCond();
    if (I >= C.size() || !C[I].Src) {
      S.SafeCDiag(ILE->getBeginLoc(), "invariant-init-unknown")
          << ILE->getType().getUnqualifiedType();
      return std::nullopt;
    }
    auto Fs = initFields(RD);
    auto Leaf = [&](const CLeaf &L) -> std::string {
      if (L.K == CLeaf::Each)
        return F.Element ? text(F.Element->IgnoreImpCasts()) : "0";
      if (L.K != CLeaf::Field)
        return "?";
      unsigned J = llvm::find(Fs, L.FD) - Fs.begin();
      if (J >= ILE->getNumInits() ||
          isa<ImplicitValueInitExpr>(ILE->getInit(J)))
        return "0";
      return text(ILE->getInit(J)->IgnoreImpCasts());
    };
    S.SafeCDiag(ILE->getBeginLoc(), "invariant-init")
        << renderCond(C[I].Src, RD->getDefinition(),
                      SafeCContractKind::Invariant, Leaf, false)
        << ILE->getType().getUnqualifiedType();
    S.SafeCDiag(C[I].Src->getExprLoc(), "invariant-note");
    return ILE->getBeginLoc();
  }
  default:
    return std::nullopt;
  }
}

std::vector<safec::core::Verdict> Analyzer::verdicts() const {
  std::vector<safec::core::Verdict> Out;
  for (unsigned I = 0; I < Col.Obls.size(); ++I) {
    const Obligation &O = Col.Obls[I];
    bool Proven = isContract(O.Kind) ? CVerdict.lookup(I) : Verdict.lookup(O.E);
    Out.push_back({O.Kind, O.E, Proven});
  }
  return Out;
}

void Analyzer::record() {
  const SourceManager &SM = Ctx.getSourceManager();
  llvm::DenseSet<const Expr *> Done;
  for (unsigned I = 0; I < Col.Obls.size(); ++I) {
    const Obligation &O = Col.Obls[I];
    if (isContract(O.Kind)) {
      auto It = CVerdict.find(I);
      if ((It == CVerdict.end() || !It->second) &&
          !SM.isInSystemHeader(O.E->getExprLoc()))
        if (std::optional<SourceLocation> At =
                reportContract(O, CFailures.lookup(I)))
          censusSkip(*At, "kind");
      continue;
    }
    if (!Done.insert(O.E).second)
      continue;
    auto It = Verdict.find(O.E);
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
    std::optional<SourceLocation> At = report(O, Failures.lookup(O.E));
    if (SafeCBoundsCensus && At && !G)
      censusSkip(*At, "node");
    else if (SafeCBoundsCensus && At)
      census(O, Failures.lookup(O.E), *At);
  }
}

void Analyzer::census(const Obligation &O, const Failure &F,
                      SourceLocation ErrorAt) {
  const Expr *IndexE = nullptr, *PtrE = nullptr;
  SourceLocation Loc = O.E->getExprLoc();
  switch (O.Kind) {
  case OblKind::Subscript: {
    const auto *ASE = cast<ArraySubscriptExpr>(O.E);
    IndexE = ASE->getIdx();
    PtrE = ASE->getBase();
    break;
  }
  case OblKind::Deref:
    PtrE = IndexE = cast<UnaryOperator>(O.E)->getSubExpr();
    break;
  case OblKind::Member:
    PtrE = IndexE = cast<MemberExpr>(O.E)->getBase();
    break;
  case OblKind::ToSingle:
    PtrE = IndexE = cast<CastExpr>(O.E)->getSubExpr();
    Loc = PtrE->getExprLoc();
    break;
  case OblKind::BoundsCheck: {
    auto SizeCheck = [](const Expr *E, auto &Self) -> const BinaryOperator * {
      const auto *BO = dyn_cast<BinaryOperator>(E->IgnoreParenImpCasts());
      if (!BO)
        return nullptr;
      if (BO->isLogicalOp()) {
        if (const BinaryOperator *L = Self(BO->getLHS(), Self))
          return L;
        return Self(BO->getRHS(), Self);
      }
      const auto *Room =
          dyn_cast<BinaryOperator>(BO->getRHS()->IgnoreParenImpCasts());
      if (!BO->isComparisonOp() || !Room || Room->getOpcode() != BO_Sub)
        return nullptr;
      const auto *Upper =
          dyn_cast<GetBoundExpr>(Room->getLHS()->IgnoreParenCasts());
      return Upper && Upper->getBoundKind() == GetBoundExpr::BK_Upper
                 ? BO
                 : nullptr;
    };
    const BinaryOperator *Cmp =
        SizeCheck(cast<BoundsCheckExpr>(O.E)->getCond(), SizeCheck);
    if (!Cmp)
      return censusSkip(ErrorAt, "form");
    IndexE = Cmp->getLHS();
    PtrE = Cmp->getRHS();
    if (const auto *GE = dyn_cast<Expr>(triggerOf(O.E)))
      Loc = GE->getExprLoc();
    break;
  }
  default:
    return censusSkip(ErrorAt, "kind");
  }
  if (O.Kind != OblKind::BoundsCheck && !F.BoundsKnown)
    return censusSkip(ErrorAt, "bounds");
  const Stmt *Trigger = O.At                             ? O.At
                        : O.Kind == OblKind::BoundsCheck ? triggerOf(O.E)
                                                         : O.E;

  if (!CG) {
    CG.emplace();
    CensusGraph &C = *CG;
    auto Intern = [&](const std::string &K) {
      auto [It, New] = C.Locs.try_emplace(K, C.Locs.size());
      if (New)
        C.DefsOfLoc.emplace_back();
      return It->second;
    };
    std::vector<llvm::SmallVector<std::pair<unsigned, CensusGraph::DefKind>, 2>>
        Made;
    llvm::DenseMap<const Stmt *, unsigned> StatementIds;
    for (const CFGBlock *B : *AC->getAnalysis<PostOrderCFGView>()) {
      C.Rpo[B] = C.Rpo.size();
      unsigned Pos = 0;
      for (const CFGElement &El : *B) {
        auto CS = El.getAs<CFGStmt>();
        if (!CS)
          continue;
        const Stmt *St0 = CS->getStmt();
        unsigned N = C.Nodes.size();
        C.Nodes.push_back(St0);
        C.BlockOf.push_back(B);
        C.PosOf.push_back(Pos++);
        C.NodeOf.try_emplace(St0, N);
        C.InBlock[B].push_back(N);
        llvm::SmallVector<std::string, 4> Keys;
        bool Untracked = false;
        censusReads(St0, Keys, Untracked);
        C.Reads.emplace_back();
        for (const std::string &K : Keys)
          C.Reads.back().push_back(Intern(K));
        C.Untracked.push_back(Untracked);
        const Stmt *Whole = St0;
        while (const Stmt *Up = AC->getParentMap().getParent(Whole)) {
          if (!isa<Expr, DeclStmt, ReturnStmt>(Up))
            break;
          Whole = Up;
        }
        C.StatementOf.push_back(
            StatementIds.try_emplace(Whole, StatementIds.size()).first->second);
        llvm::SmallVector<std::string, 2> Counts;
        censusCounts(St0, Counts);
        for (const std::string &K : Counts)
          Intern(K);
        Made.emplace_back();
        auto Write = [&](const Expr *L) {
          if (auto K = censusLoc(L))
            Made.back().push_back({Intern(*K), CensusGraph::DefKind::Write});
        };
        if (const auto *DS = dyn_cast<DeclStmt>(St0)) {
          for (const Decl *Dc : DS->decls())
            if (const auto *VD = dyn_cast<VarDecl>(Dc);
                VD && VD->getInit() && isLocal(VD) &&
                (VD->getType()->isIntegralOrEnumerationType() ||
                 VD->getType()->isPointerType()))
              Made.back().push_back({Intern(llvm::utohexstr(uintptr_t(VD))),
                                     CensusGraph::DefKind::Write});
        } else if (const auto *BO = dyn_cast<BinaryOperator>(St0);
                   BO && BO->isAssignmentOp()) {
          Write(BO->getLHS());
        } else if (const auto *UO = dyn_cast<UnaryOperator>(St0);
                   UO && UO->isIncrementDecrementOp()) {
          Write(UO->getSubExpr());
        }
      }
    }
    C.Statements = StatementIds.size();
    llvm::DenseMap<std::pair<unsigned, unsigned>, bool> KillByCall;
    for (const CensusKill &K : CensusKills) {
      auto It = C.NodeOf.find(K.At);
      if (It == C.NodeOf.end())
        continue;
      bool &ByCall = KillByCall[{It->second, Intern(K.Key)}];
      ByCall = ByCall || K.Cause == KillCause::CallOrStore;
    }
    for (auto &[NL, ByCall] : KillByCall)
      Made[NL.first].push_back(
          {NL.second, ByCall ? CensusGraph::DefKind::Kill
                             : CensusGraph::DefKind::OtherKill});
    for (unsigned L = 0; L < C.Locs.size(); ++L) {
      C.DefsOfLoc[L].push_back(C.Defs.size());
      C.Defs.push_back({-1, L, CensusGraph::DefKind::Entry});
    }
    C.DefsAt.resize(C.Nodes.size());
    for (unsigned N = 0; N < C.Nodes.size(); ++N)
      for (auto [L, K] : Made[N]) {
        C.DefsAt[N].push_back(C.Defs.size());
        C.DefsOfLoc[L].push_back(C.Defs.size());
        C.Defs.push_back({int(N), L, K});
      }
    unsigned ND = C.Defs.size();
    auto Through = [&](const CFGBlock *B, llvm::BitVector V) {
      for (unsigned N : C.InBlock.lookup(B)) {
        for (unsigned D : C.DefsAt[N])
          for (unsigned Other : C.DefsOfLoc[C.Defs[D].Loc])
            V.reset(Other);
        for (unsigned D : C.DefsAt[N])
          V.set(D);
      }
      return V;
    };
    const CFGBlock *Entry = &G->getEntry();
    llvm::BitVector AtEntry(ND);
    for (unsigned L = 0; L < C.Locs.size(); ++L)
      AtEntry.set(C.DefsOfLoc[L].front());
    for (auto &[B, R] : C.Rpo)
      C.In[B] = llvm::BitVector(ND);
    C.In[Entry] = AtEntry;
    std::vector<const CFGBlock *> Order(C.Rpo.size());
    for (auto &[B, R] : C.Rpo)
      Order[R] = B;
    for (bool Changed = true; Changed;) {
      Changed = false;
      for (const CFGBlock *B : Order) {
        llvm::BitVector In = B == Entry ? AtEntry : llvm::BitVector(ND);
        for (const CFGBlock *P : B->preds())
          if (P && C.In.count(P))
            In |= Through(P, C.In[P]);
        if (In != C.In[B]) {
          C.In[B] = In;
          Changed = true;
        }
      }
    }
    C.CD = std::make_unique<ControlDependencyCalculator>(G);
  }
  CensusGraph &C = *CG;
  auto SiteIt = C.NodeOf.find(Trigger);
  if (SiteIt == C.NodeOf.end())
    return censusSkip(ErrorAt, "node");
  unsigned Site = SiteIt->second;

  auto Reaching = [&](unsigned N, unsigned L) {
    llvm::SmallVector<unsigned, 4> Out;
    const CFGBlock *B = C.BlockOf[N];
    auto InIt = C.In.find(B);
    if (InIt == C.In.end())
      return Out;
    for (unsigned D : C.DefsOfLoc[L])
      if (InIt->second.test(D))
        Out.push_back(D);
    for (unsigned M : C.InBlock.lookup(B)) {
      if (C.PosOf[M] >= C.PosOf[N])
        break;
      llvm::SmallVector<unsigned, 2> Here;
      for (unsigned D : C.DefsAt[M])
        if (C.Defs[D].Loc == L)
          Here.push_back(D);
      if (!Here.empty())
        Out.assign(Here.begin(), Here.end());
    }
    return Out;
  };
  auto LocsOf = [&](const Stmt *S) {
    llvm::SmallVector<std::string, 4> Keys;
    bool Untracked = false;
    censusReads(S, Keys, Untracked);
    llvm::SmallVector<unsigned, 4> Out;
    for (const std::string &K : Keys)
      if (auto It = C.Locs.find(K); It != C.Locs.end())
        Out.push_back(It->second);
    return Out;
  };
  auto CountLocsOf = [&](const Stmt *S) {
    llvm::SmallVector<std::string, 2> Keys;
    censusCounts(S, Keys);
    llvm::SmallVector<unsigned, 4> Out;
    for (const std::string &K : Keys)
      if (auto It = C.Locs.find(K); It != C.Locs.end())
        Out.push_back(It->second);
    return Out;
  };

  llvm::SmallVector<unsigned, 4> SiteBound = CountLocsOf(PtrE);
  auto Side = [&](llvm::ArrayRef<std::pair<unsigned, unsigned>> Seeds,
                  llvm::SmallVectorImpl<std::pair<unsigned, unsigned>>
                      *Counts) {
    llvm::DenseSet<unsigned> Locs;
    llvm::DenseSet<std::pair<unsigned, unsigned>> Seen;
    llvm::SmallVector<std::pair<unsigned, unsigned>, 16> Work(Seeds.begin(),
                                                             Seeds.end());
    while (!Work.empty()) {
      auto [N, L] = Work.pop_back_val();
      if (!Seen.insert({N, L}).second)
        continue;
      Locs.insert(L);
      for (unsigned D : Reaching(N, L)) {
        int M = C.Defs[D].Node;
        if (M < 0)
          continue;
        for (unsigned L2 : C.Reads[M])
          Work.push_back({unsigned(M), L2});
        if (Counts)
          for (unsigned L2 : CountLocsOf(C.Nodes[M]))
            Counts->push_back({unsigned(M), L2});
      }
    }
    return Locs;
  };
  llvm::SmallVector<std::pair<unsigned, unsigned>, 8> IdxSeeds, BndSeeds;
  for (unsigned L : LocsOf(IndexE))
    IdxSeeds.push_back({Site, L});
  for (unsigned L : SiteBound)
    BndSeeds.push_back({Site, L});
  llvm::DenseSet<unsigned> Idx = Side(IdxSeeds, nullptr);
  llvm::SmallVector<std::pair<unsigned, unsigned>, 8> PtrSeeds;
  for (unsigned L : LocsOf(PtrE))
    PtrSeeds.push_back({Site, L});
  Side(PtrSeeds, &BndSeeds);
  llvm::DenseSet<unsigned> Bnd = Side(BndSeeds, nullptr);

  std::vector<CensusGraph::Edge> Edges;
  llvm::DenseSet<unsigned> Slice;
  llvm::SmallVector<unsigned, 32> Work{Site};
  while (!Work.empty()) {
    unsigned N = Work.pop_back_val();
    if (!Slice.insert(N).second)
      continue;
    llvm::SmallVector<unsigned, 4> Reads(C.Reads[N].begin(),
                                         C.Reads[N].end());
    if (N == Site)
      Reads.append(SiteBound.begin(), SiteBound.end());
    for (unsigned L : Reads)
      for (unsigned D : Reaching(N, L))
        if (int M = C.Defs[D].Node; M >= 0) {
          Edges.push_back({N, unsigned(M), int(D)});
          Work.push_back(M);
        }
    for (CFGBlock *P : C.CD->getControlDependencies(
             const_cast<CFGBlock *>(C.BlockOf[N]))) {
      auto It = C.InBlock.find(P);
      if (It == C.InBlock.end() || It->second.empty())
        continue;
      Edges.push_back({N, It->second.back(), -1});
      Work.push_back(It->second.back());
    }
  }

  auto Between = [&](unsigned From, unsigned To) {
    auto Walk = [&](unsigned Start, bool Forward) {
      llvm::DenseSet<unsigned> Out;
      llvm::DenseSet<const CFGBlock *> Done;
      llvm::SmallVector<std::pair<const CFGBlock *, bool>, 16> Blocks;
      auto Scan = [&](const CFGBlock *B, bool Whole) {
        llvm::SmallVector<unsigned, 8> Seq = C.InBlock.lookup(B);
        if (!Forward)
          std::reverse(Seq.begin(), Seq.end());
        bool On = Whole;
        for (unsigned N : Seq) {
          if (!On) {
            On = N == Start;
            continue;
          }
          if (N == From)
            return false;
          Out.insert(N);
        }
        return true;
      };
      auto Next = [&](const CFGBlock *B) {
        if (Forward) {
          for (const CFGBlock *S : B->succs())
            if (S)
              Blocks.push_back({S, true});
        } else {
          for (const CFGBlock *P : B->preds())
            if (P)
              Blocks.push_back({P, true});
        }
      };
      if (Scan(C.BlockOf[Start], false))
        Next(C.BlockOf[Start]);
      while (!Blocks.empty()) {
        auto [B, Whole] = Blocks.pop_back_val();
        if (!Done.insert(B).second)
          continue;
        if (Scan(B, true))
          Next(B);
      }
      return Out;
    };
    llvm::DenseSet<unsigned> Fwd = Walk(From, true), Bwd = Walk(To, false),
                             Out;
    for (unsigned N : Fwd)
      if (Bwd.count(N))
        Out.insert(N);
    return Out;
  };
  auto LoopCarried = [&](unsigned Def, unsigned Use) {
    unsigned RD = C.Rpo.lookup(C.BlockOf[Def]),
             RU = C.Rpo.lookup(C.BlockOf[Use]);
    return RD > RU || (RD == RU && C.PosOf[Def] >= C.PosOf[Use]);
  };

  std::optional<int64_t> IdxConst, CountConst;
  if (O.Kind == OblKind::Subscript) {
    if (auto V = IndexE->getIntegerConstantExpr(Ctx))
      IdxConst = V->tryExtValue();
    int64_t Es = sizeOf(O.E->getType());
    if (int64_t N; F.P.CountElem == Es &&
                   !llvm::StringRef(F.P.CountText).getAsInteger(10, N))
      CountConst = N;
  }
  auto Counted = [&](const BinaryOperator *Cmp) {
    auto Side = [&](const Expr *E, const llvm::DenseSet<unsigned> &S) {
      for (unsigned L : LocsOf(E))
        if (S.count(L))
          return true;
      return false;
    };
    auto Const = [&](const Expr *E) -> std::optional<int64_t> {
      if (auto V = E->getIntegerConstantExpr(Ctx))
        return V->tryExtValue();
      return std::nullopt;
    };
    BinaryOperatorKind Op = Cmp->getOpcode();
    const Expr *A = Cmp->getLHS(), *B = Cmp->getRHS();
    for (int Swap = 0; Swap < 2; ++Swap) {
      if (Swap) {
        std::swap(A, B);
        Op = BinaryOperator::reverseComparisonOp(Op);
      }
      bool AIdx = Side(A, Idx);
      if (F.UpperFails || O.Kind == OblKind::BoundsCheck) {
        if (AIdx && Side(B, Bnd))
          return true;
        if (auto K = IdxConst; K && Side(B, Bnd))
          if (auto Cv = Const(A))
            if ((Op == BO_LT && *Cv >= *K) || (Op == BO_LE && *Cv > *K) ||
                (Op == BO_EQ && *Cv > *K))
              return true;
        if (auto N = CountConst; N && AIdx)
          if (auto Cv = Const(B))
            if ((Op == BO_LT && *Cv <= *N) || (Op == BO_LE && *Cv < *N) ||
                (Op == BO_EQ && *Cv < *N && *Cv >= 0))
              return true;
      }
      if (F.LowerFails && AIdx)
        if (auto Cv = Const(B))
          if ((Op == BO_GE && *Cv >= 0) || (Op == BO_GT && *Cv >= -1) ||
              (Op == BO_EQ && *Cv >= 0))
            return true;
    }
    return false;
  };
  auto Comparisons = [&](const Stmt *S, auto &Self,
                         llvm::SmallVectorImpl<const BinaryOperator *> &Out)
      -> void {
    if (!S || isa<UnaryExprOrTypeTraitExpr, OffsetOfExpr, BlockExpr>(S))
      return;
    if (const auto *AE = dyn_cast<AssumptionExpr>(S))
      return Self(AE->getWrappedExpr(), Self, Out);
    if (const auto *BCE = dyn_cast<BoundsCheckExpr>(S))
      return Self(BCE->getGuardedExpr(), Self, Out);
    if (const auto *PBCE = dyn_cast<PredefinedBoundsCheckExpr>(S))
      return Self(PBCE->getGuardedExpr(), Self, Out);
    if (const auto *PPE = dyn_cast<BoundsSafetyPointerPromotionExpr>(S))
      return Self(PPE->getPointer(), Self, Out);
    if (const auto *BO = dyn_cast<BinaryOperator>(S);
        BO && BO->isComparisonOp())
      Out.push_back(BO);
    for (const Stmt *Ch : S->children())
      Self(Ch, Self, Out);
  };

  bool Lost = false, Kill = false, Join = false, Loop = false, Op = false,
       Untracked = false;
  for (unsigned Cmp : Slice) {
    if (Cmp == Site)
      continue;
    llvm::SmallVector<const BinaryOperator *, 2> Cs;
    Comparisons(C.Nodes[Cmp], Comparisons, Cs);
    if (llvm::none_of(Cs, Counted))
      continue;
    llvm::DenseSet<unsigned> Mid = Between(Cmp, Site);
    llvm::SmallVector<unsigned, 4> CmpLocs = LocsOf(C.Nodes[Cmp]);
    bool Rewritten = false;
    for (unsigned L : CmpLocs)
      if (Idx.count(L))
        for (unsigned D : C.DefsOfLoc[L])
          if (C.Defs[D].Node >= 0 && Mid.count(C.Defs[D].Node) &&
              C.Defs[D].K != CensusGraph::DefKind::Kill)
            Rewritten = true;
    if (Rewritten)
      continue;
    Lost = true;
    llvm::DenseSet<unsigned> Reach{Cmp};
    for (bool Changed = true; Changed;) {
      Changed = false;
      for (const CensusGraph::Edge &E : Edges)
        if (Reach.count(E.To) && Reach.insert(E.From).second)
          Changed = true;
    }
    for (const CensusGraph::Edge &E : Edges) {
      if (E.Def < 0 || !Reach.count(E.From) || !Reach.count(E.To))
        continue;
      const CensusGraph::Def &D = C.Defs[E.Def];
      if (Reaching(E.From, D.Loc).size() >= 2)
        Join = true;
      if (LoopCarried(E.To, E.From))
        Loop = true;
      if (D.K == CensusGraph::DefKind::Write && censusOp(C.Nodes[E.To]))
        Op = true;
      if (D.K == CensusGraph::DefKind::Kill)
        Kill = true;
    }
    if (C.Untracked[Site])
      Untracked = true;
    for (const CensusGraph::Edge &E : Edges)
      if (E.Def >= 0 && Reach.count(E.From) && Reach.count(E.To) &&
          C.Untracked[E.To])
        Untracked = true;
    for (const CensusGraph::Edge &E : Edges) {
      if (E.Def < 0)
        continue;
      const CensusGraph::Def &D = C.Defs[E.Def];
      if (!llvm::is_contained(CmpLocs, D.Loc) || !Mid.count(D.Node))
        continue;
      if (D.K == CensusGraph::DefKind::Kill)
        Kill = true;
      if (D.K == CensusGraph::DefKind::Write && censusOp(C.Nodes[D.Node]))
        Op = true;
    }
  }
  std::string Kinds;
  for (auto [On, Name] : {std::pair{Kill, " kill"}, std::pair{Join, " join"},
                          std::pair{Loop, " loop"}, std::pair{Op, " op"},
                          std::pair{Untracked, " untracked"}})
    if (On)
      Kinds += Name;
  llvm::DenseSet<unsigned> SliceStatements;
  for (unsigned N : Slice)
    SliceStatements.insert(C.StatementOf[N]);

  const SourceManager &SM = Ctx.getSourceManager();
  using LineCol = std::pair<unsigned, unsigned>;
  auto LineColOf = [&](SourceLocation L) {
    L = SM.getFileLoc(L);
    return LineCol(SM.getExpansionLineNumber(L),
                   SM.getExpansionColumnNumber(L));
  };
  std::set<LineCol> Calls, CallKills, Steps, Plains, Caps, Carried,
      Unbounded, Merges;
  bool Never = false, Mismatch = false;
  if (!CensusStatesOf.GaveUp) {
    State *Outer = St;
    const llvm::SmallVector<State, 1> NoStates;
    auto Holds = [&](const llvm::SmallVector<State, 1> &States,
                     llvm::ArrayRef<const Stmt *> Writes) {
      bool AnyLive = false;
      for (const State &From : States) {
        if (!From.Live)
          continue;
        AnyLive = true;
        State Copy = From;
        St = &Copy;
        ExactIncs.clear();
        HeldIncs.clear();
        for (const Stmt *W : Writes) {
          if (!Copy.Live)
            break;
          InUnsafeCode = S.isInSafeCUnsafeRegion(W->getBeginLoc());
          stepNode(W);
        }
        Failure Unused;
        bool Proven = prove(O, Unused);
        dropTemps();
        if (!Proven)
          return false;
      }
      return AnyLive;
    };
    auto DefOfKind = [&](unsigned N, CensusGraph::DefKind K) {
      return llvm::any_of(C.DefsAt[N],
                          [&](unsigned D) { return C.Defs[D].K == K; });
    };
    struct Visit {
      const CFGBlock *B;
      unsigned End;
      std::vector<const Stmt *> Writes;
      llvm::DenseSet<unsigned> Read;
    };
    auto FirstAt = [&](const CFGBlock *B) {
      const llvm::SmallVector<unsigned, 8> Ns = C.InBlock.lookup(B);
      return LineColOf(!Ns.empty() ? C.Nodes[Ns.front()]->getBeginLoc()
                       : B->getTerminatorStmt()
                           ? B->getTerminatorStmt()->getBeginLoc()
                           : Loc);
    };
    struct Pass {
      const CFGBlock *Head;
      const llvm::SmallVector<State, 1> *HeadStates;
    };
    std::function<void(const CensusRecord &, std::vector<Visit>,
                       llvm::DenseSet<const CFGBlock *>, std::optional<Pass>)>
        Walk = [&](const CensusRecord &Rec, std::vector<Visit> Work,
                   llvm::DenseSet<const CFGBlock *> Seen,
                   std::optional<Pass> InPass) {
      auto StatesBefore =
          [&](unsigned N) -> const llvm::SmallVector<State, 1> & {
        auto It = Rec.Before.find(C.Nodes[N]);
        return It == Rec.Before.end() ? NoStates : It->second;
      };
      while (!Work.empty()) {
        Visit V = std::move(Work.back());
        Work.pop_back();
        const llvm::SmallVector<unsigned, 8> Ns = C.InBlock.lookup(V.B);
        bool Ended = false;
        for (unsigned K = V.End; K-- > 0;) {
          unsigned N = Ns[K];
          const Stmt *Node = C.Nodes[N];
          const auto *E = dyn_cast<Expr>(Node);
          const Expr *Written = E ? writtenLValue(E) : nullptr;
          bool LocalWrite =
              isa<DeclStmt>(Node) || (Written && localDecl(Written));
          bool Carried = llvm::any_of(C.DefsAt[N], [&](unsigned D) {
            return C.Defs[D].K == CensusGraph::DefKind::Write &&
                   (LocalWrite || V.Read.count(C.Defs[D].Loc));
          });
          bool Kill = DefOfKind(N, CensusGraph::DefKind::Kill);
          if (Carried && !(Kill && Holds(StatesBefore(N), V.Writes))) {
            V.Writes.insert(V.Writes.begin(), Node);
            V.Read.insert(C.Reads[N].begin(), C.Reads[N].end());
            for (unsigned L : CountLocsOf(Node))
              V.Read.insert(L);
            continue;
          }
          if (Carried || (Rec.Changes.count(Node) &&
                          Holds(StatesBefore(N), V.Writes))) {
            bool Store = DefOfKind(N, CensusGraph::DefKind::Write) &&
                         !LocalWrite;
            bool KillRead = llvm::any_of(C.DefsAt[N], [&](unsigned D) {
              return C.Defs[D].K == CensusGraph::DefKind::Kill &&
                     V.Read.count(C.Defs[D].Loc);
            });
            (isa<CallExpr>(Node) || Kill || Store
                 ? KillRead ? CallKills : Calls
                 : Steps)
                .insert(LineColOf(Node->getBeginLoc()));
            Ended = true;
            break;
          }
        }
        if (Ended)
          continue;
        if (InPass && V.B == InPass->Head) {
          if (!Holds(*InPass->HeadStates, V.Writes))
            Carried.insert(FirstAt(V.B));
          continue;
        }
        bool AnyLive = false, AnyHolds = false;
        llvm::SmallVector<const CFGBlock *, 2> Into;
        for (const CFGBlock *P : V.B->preds()) {
          if (!P)
            continue;
          unsigned Idx = 0;
          for (const CFGBlock::AdjacentBlock &Adj : P->succs()) {
            unsigned I = Idx++;
            if (Adj.getReachableBlock() != V.B)
              continue;
            auto It = Rec.Edge.find({P, I});
            if (It == Rec.Edge.end() ||
                llvm::none_of(It->second,
                              [](const State &E) { return E.Live; }))
              continue;
            AnyLive = true;
            if (Holds(It->second, V.Writes))
              AnyHolds = true;
            else if (!llvm::is_contained(Into, P))
              Into.push_back(P);
          }
        }
        if (!AnyLive) {
          Never = true;
          continue;
        }
        bool WidenedHere = Rec.Widened.count(V.B);
        if (WidenedHere && AnyHolds && !InPass && CensusStatesOf.PassesOf) {
          LoopPasses LP = CensusStatesOf.PassesOf(V.B);
          if (LP.Head.empty() || !Holds(LP.Head.front(), V.Writes)) {
            WidenedHere = false;
          } else {
            unsigned K = 0;
            while (K < LP.Pass.size() && Holds(LP.Head[K + 1], V.Writes))
              ++K;
            if (K < LP.Pass.size()) {
              const CensusRecord &PR = LP.Pass[K];
              std::vector<Visit> PWork;
              llvm::DenseSet<const CFGBlock *> PSeen;
              for (const CFGBlock *P : V.B->preds()) {
                if (!P || !CensusStatesOf.IsBackEdge(P, V.B))
                  continue;
                unsigned Idx = 0;
                for (const CFGBlock::AdjacentBlock &Adj : P->succs()) {
                  unsigned I = Idx++;
                  if (Adj.getReachableBlock() != V.B)
                    continue;
                  auto It = PR.Edge.find({P, I});
                  if (It == PR.Edge.end() ||
                      llvm::none_of(It->second,
                                    [](const State &E) { return E.Live; }) ||
                      Holds(It->second, V.Writes))
                    continue;
                  if (PSeen.insert(P).second)
                    PWork.push_back({P, unsigned(C.InBlock.lookup(P).size()),
                                     V.Writes, V.Read});
                }
              }
              if (PWork.empty())
                Plains.insert(FirstAt(V.B));
              else
                Walk(PR, std::move(PWork), std::move(PSeen),
                     Pass{V.B, &LP.Head[K]});
            } else {
              (LP.GaveUp ? Merges : Unbounded).insert(FirstAt(V.B));
            }
            continue;
          }
        }
        if (Into.empty() || (AnyHolds && WidenedHere))
          (WidenedHere          ? Merges
           : Rec.Capped.count(V.B) ? Caps
                                   : Plains)
              .insert(FirstAt(V.B));
        for (const CFGBlock *P : Into)
          if (Seen.insert(P).second)
            Work.push_back(
                {P, unsigned(C.InBlock.lookup(P).size()), V.Writes, V.Read});
      }
    };
    if (Holds([&]() -> const llvm::SmallVector<State, 1> & {
          auto It = CensusStatesOf.Before.find(C.Nodes[Site]);
          return It == CensusStatesOf.Before.end() ? NoStates : It->second;
        }(), {})) {
      Mismatch = true;
    } else {
      const CFGBlock *SiteBlock = C.BlockOf[Site];
      llvm::DenseSet<unsigned> SiteRead(C.Reads[Site].begin(),
                                        C.Reads[Site].end());
      SiteRead.insert(SiteBound.begin(), SiteBound.end());
      Walk(CensusStatesOf, {{SiteBlock, C.PosOf[Site], {}, SiteRead}},
           {SiteBlock}, std::nullopt);
    }
    St = Outer;
  }
  std::string Roots;
  if (Never) {
    enum RootKind { Param, Global, Element, Field, Call, Constant, RootKinds };
    bool HasKind[RootKinds] = {};
    llvm::DenseSet<const ParmVarDecl *> ParamSet;
    if (const auto *FD = dyn_cast<FunctionDecl>(D))
      ParamSet.insert(FD->param_begin(), FD->param_end());
    std::vector<std::optional<VarId>> VarOfLoc(C.Locs.size());
    std::vector<std::optional<RootKind>> EntryKind(C.Locs.size());
    llvm::StringMap<VarId> LocalVars;
    for (auto &[VD, V] : IntVars)
      LocalVars[llvm::utohexstr(uintptr_t(VD))] = V;
    llvm::StringMap<const ParmVarDecl *> ParamOfKey;
    for (const ParmVarDecl *PD : ParamSet)
      ParamOfKey[llvm::utohexstr(uintptr_t(PD))] = PD;
    for (const auto &E : C.Locs) {
      StringRef K = E.getKey();
      if (auto It = Paths.find(K); It != Paths.end()) {
        VarOfLoc[E.getValue()] = It->second;
        EntryKind[E.getValue()] = Field;
      } else if (K.starts_with("*")) {
        EntryKind[E.getValue()] = Element;
      } else {
        if (auto It = LocalVars.find(K); It != LocalVars.end())
          VarOfLoc[E.getValue()] = It->second;
        if (ParamOfKey.count(K))
          EntryKind[E.getValue()] = Param;
      }
    }
    auto ReadsOf = [&](unsigned N) {
      llvm::SmallVector<unsigned, 4> Rs(C.Reads[N].begin(), C.Reads[N].end());
      if (N == Site)
        Rs.append(SiteBound.begin(), SiteBound.end());
      return Rs;
    };
    std::function<void(const Stmt *, bool &, llvm::SmallVectorImpl<RootKind> &)>
        ValueRoots = [&](const Stmt *S, bool &Any,
                         llvm::SmallVectorImpl<RootKind> &Out) {
          if (!S || isa<UnaryExprOrTypeTraitExpr, OffsetOfExpr, BlockExpr>(S))
            return;
          const Expr *Read = nullptr;
          if (const auto *ICE = dyn_cast<ImplicitCastExpr>(S);
              ICE && ICE->getCastKind() == CK_LValueToRValue)
            Read = ICE->getSubExpr();
          else if (const auto *CAO = dyn_cast<CompoundAssignOperator>(S))
            Read = CAO->getLHS();
          else if (const auto *UO = dyn_cast<UnaryOperator>(S);
                   UO && UO->isIncrementDecrementOp())
            Read = UO->getSubExpr();
          if (Read) {
            Any = true;
            if (!censusLoc(Read) &&
                Read->getType()->isIntegralOrEnumerationType()) {
              const Expr *R = Read->IgnoreParenImpCasts();
              if (const auto *DRE = dyn_cast<DeclRefExpr>(R)) {
                if (const auto *VD = dyn_cast<VarDecl>(DRE->getDecl());
                    VD && VD->hasGlobalStorage())
                  Out.push_back(Global);
              } else if (isa<ArraySubscriptExpr>(R) ||
                         (isa<UnaryOperator>(R) &&
                          cast<UnaryOperator>(R)->getOpcode() == UO_Deref)) {
                Out.push_back(Element);
              } else if (isa<MemberExpr>(R)) {
                Out.push_back(Field);
              }
            }
          }
          if (isa<CallExpr>(S)) {
            Any = true;
            if (AC->getParentMap().isConsumedExpr(cast<Expr>(S)))
              Out.push_back(Call);
          }
          if (const auto *OVE = dyn_cast<OpaqueValueExpr>(S))
            ValueRoots(OVE->getSourceExpr(), Any, Out);
          for (const Stmt *Ch : S->children())
            ValueRoots(Ch, Any, Out);
        };
    llvm::DenseMap<unsigned, llvm::SmallVector<unsigned, 4>> UsesOf;
    llvm::SmallVector<unsigned, 4> RootDefs;
    for (unsigned N : Slice) {
      for (unsigned L : ReadsOf(N))
        for (unsigned Df : Reaching(N, L)) {
          UsesOf[Df].push_back(N);
          CensusGraph::DefKind K = C.Defs[Df].K;
          if (K == CensusGraph::DefKind::Entry) {
            if (auto RK = EntryKind[L]) {
              HasKind[*RK] = true;
              if (!llvm::is_contained(RootDefs, Df))
                RootDefs.push_back(Df);
            }
          } else if (K != CensusGraph::DefKind::Write) {
            HasKind[Field] = true;
          }
        }
      bool Any = false;
      llvm::SmallVector<RootKind, 4> Found;
      ValueRoots(C.Nodes[N], Any, Found);
      bool Writes = llvm::any_of(C.DefsAt[N], [&](unsigned Df) {
        return C.Defs[Df].K == CensusGraph::DefKind::Write;
      });
      if (Writes && !Any)
        Found.push_back(Constant);
      for (RootKind RK : Found)
        HasKind[RK] = true;
      if (!Found.empty())
        for (unsigned Df : C.DefsAt[N])
          if (C.Defs[Df].K == CensusGraph::DefKind::Write)
            RootDefs.push_back(Df);
    }
    static const char *const RootNames[RootKinds] = {
        "param", "global", "element", "field", "call", "constant"};
    for (unsigned RK = 0; RK < RootKinds; ++RK)
      if (HasKind[RK])
        Roots += (Roots.empty() ? " roots " : " ") + std::string(RootNames[RK]);

    llvm::DenseSet<VarId> IdxVars, BndVars;
    for (unsigned L : Idx)
      if (VarOfLoc[L])
        IdxVars.insert(*VarOfLoc[L]);
    for (unsigned L : Bnd)
      if (VarOfLoc[L])
        BndVars.insert(*VarOfLoc[L]);
    auto Bounds = [&](const llvm::SmallVector<State, 1> &States, VarId X,
                      unsigned L, bool Upper) {
      bool OnIdx = Idx.count(L), OnBnd = Bnd.count(L);
      bool Up = OnIdx ? Upper : !OnBnd;
      bool Down = OnIdx ? !Upper : !OnBnd || Upper;
      auto Other = [&](VarId Y, bool ForUp) {
        if (Y == Zero)
          return true;
        if (!Upper)
          return false;
        return ForUp ? OnIdx && BndVars.count(Y) && !IdxVars.count(Y)
                     : !OnIdx && OnBnd && IdxVars.count(Y) && !BndVars.count(Y);
      };
      bool AnyLive = false;
      for (const State &S : States) {
        if (!S.Live)
          continue;
        AnyLive = true;
        auto Least = [&](VarId Y) -> std::optional<int64_t> {
          if (Y == Zero)
            return 0;
          std::optional<int64_t> Lo = typeRange(Vars[Y].Ty).first;
          if (std::optional<int64_t> B = S.get(Zero, Y))
            Lo = Lo ? std::max(*Lo, -*B) : -*B;
          return Lo;
        };
        auto Most = [&](VarId Y) -> std::optional<int64_t> {
          if (Y == Zero)
            return 0;
          std::optional<int64_t> Hi = typeRange(Vars[Y].Ty).second;
          if (std::optional<int64_t> B = S.get(Y, Zero))
            Hi = Hi ? std::min(*Hi, *B) : *B;
          return Hi;
        };
        bool Tight = false;
        for (auto [Key, Cst] : S.D) {
          VarId A = State::fst(Key), B = State::snd(Key);
          if (A == B)
            continue;
          std::optional<int64_t> From, To;
          if (A == X && Up && Other(B, true)) {
            From = typeRange(Vars[X].Ty).second;
            To = Least(B);
          } else if (B == X && Down && Other(A, false)) {
            From = Most(A);
            To = typeRange(Vars[X].Ty).first;
          } else {
            continue;
          }
          if (!From || !To || Cst < *From - *To) {
            Tight = true;
            break;
          }
        }
        if (!Tight)
          return false;
      }
      return AnyLive;
    };
    auto StatesBefore = [&](unsigned N) {
      auto It = CensusStatesOf.Before.find(C.Nodes[N]);
      return It == CensusStatesOf.Before.end() ? llvm::SmallVector<State, 1>()
                                               : It->second;
    };
    auto EdgeStates = [&](const CFGBlock *B) {
      llvm::SmallVector<State, 1> Out;
      for (unsigned I = 0; I < B->succ_size(); ++I)
        if (auto It = CensusStatesOf.Edge.find({B, I});
            It != CensusStatesOf.Edge.end())
          Out.append(It->second.begin(), It->second.end());
      return Out;
    };
    auto StatesAfter = [&](unsigned N) {
      const llvm::SmallVector<unsigned, 8> Ns = C.InBlock.lookup(C.BlockOf[N]);
      unsigned P = C.PosOf[N];
      return P + 1 < Ns.size() ? StatesBefore(Ns[P + 1])
                               : EdgeStates(C.BlockOf[N]);
    };
    auto ClassOf = [&](unsigned M) {
      const Stmt *V = C.Nodes[M];
      if (const auto *DS = dyn_cast<DeclStmt>(V)) {
        for (const Decl *Dc : DS->decls())
          if (const auto *VD = dyn_cast<VarDecl>(Dc); VD && VD->getInit())
            V = VD->getInit();
      } else if (const auto *BO = dyn_cast<BinaryOperator>(V);
                 BO && BO->getOpcode() == BO_Assign) {
        V = BO->getRHS();
      }
      if (const auto *E = dyn_cast<Expr>(V))
        V = E->IgnoreParenImpCasts();
      return std::string(V->getStmtClassName());
    };
    auto Order = [&](unsigned M) {
      return std::make_pair(C.Rpo.lookup(C.BlockOf[M]), C.PosOf[M]);
    };
    std::set<std::tuple<unsigned, unsigned, std::string>> Gone;
    llvm::SmallVector<bool, 2> Directions;
    if (F.UpperFails || !F.LowerFails)
      Directions.push_back(true);
    if (F.LowerFails)
      Directions.push_back(false);
    for (bool Upper : Directions) {
      for (unsigned Root : RootDefs) {
        const CensusGraph::Def &RD = C.Defs[Root];
        std::optional<VarId> RX = VarOfLoc[RD.Loc];
        if (!RX)
          continue;
        llvm::SmallVector<State, 1> AtRoot =
            RD.Node < 0 ? EdgeStates(&G->getEntry()) : StatesAfter(RD.Node);
        if (!Bounds(AtRoot, *RX, RD.Loc, Upper))
          continue;
        std::set<std::tuple<std::pair<unsigned, unsigned>, unsigned, unsigned>>
            Work;
        llvm::DenseSet<unsigned> SeenDefs{Root};
        for (unsigned M : UsesOf.lookup(Root))
          Work.insert({Order(M), M, Root});
        while (!Work.empty()) {
          auto [Ord, M, Df] = *Work.begin();
          Work.erase(Work.begin());
          unsigned XL = C.Defs[Df].Loc;
          VarId X = *VarOfLoc[XL];
          LineCol At = LineColOf(C.Nodes[M]->getBeginLoc());
          if (!Bounds(StatesBefore(M), X, XL, Upper)) {
            Gone.insert({At.first, At.second, "before"});
            break;
          }
          bool LostAtM = false;
          for (unsigned W : C.DefsAt[M]) {
            if (C.Defs[W].K != CensusGraph::DefKind::Write)
              continue;
            std::optional<VarId> WX = VarOfLoc[C.Defs[W].Loc];
            if (!WX)
              continue;
            if (!Bounds(StatesAfter(M), *WX, C.Defs[W].Loc, Upper)) {
              Gone.insert({At.first, At.second, ClassOf(M)});
              LostAtM = true;
              break;
            }
            if (SeenDefs.insert(W).second)
              for (unsigned U : UsesOf.lookup(W))
                Work.insert({Order(U), U, W});
          }
          if (LostAtM)
            break;
        }
      }
    }
    for (auto &[L, Col, Class] : Gone)
      Roots += " gone@" + std::to_string(L) + ":" + std::to_string(Col) + ":" +
               Class;
  }
  std::string Drop = " drop";
  auto AddAll = [&](const char *Kind, const std::set<LineCol> &At) {
    for (auto [L, Col] : At)
      Drop += " " + std::string(Kind) + "@" + std::to_string(L) + ":" +
              std::to_string(Col);
  };
  AddAll("call", Calls);
  AddAll("call+kill", CallKills);
  AddAll("step", Steps);
  AddAll("plain", Plains);
  AddAll("cap", Caps);
  AddAll("carried", Carried);
  AddAll("unbounded", Unbounded);
  AddAll("merge", Merges);
  if (Never)
    Drop += " never";
  if (CensusStatesOf.GaveUp)
    Drop += " gaveup";
  if (Mismatch)
    Drop += " mismatch";
  if (Drop == " drop")
    Drop += " none";
  llvm::errs() << "safe-c-census: "
               << Ctx.getSourceManager()
                      .getFileLoc(Loc)
                      .printToString(Ctx.getSourceManager())
               << " slice " << SliceStatements.size() << "/" << C.Statements
               << Drop << Roots
               << (!Lost             ? std::string()
                   : Kinds.empty() ? std::string(" lost other")
                                   : " lost" + Kinds)
               << "\n";
}

} // namespace

std::vector<safec::core::Verdict>
clang::checkSafeCStaticBounds(Sema &S, const Decl *D, AnalysisDeclContext &AC) {
  if (!D->getBody())
    return {};
  // Without a CFG nothing is proven: every obligation is reported.
  Analyzer A(S, D, AC.getCFG(), &AC);
  A.run();
  return A.verdicts();
}

//===--- Contracts outside function bodies
//------------------------------------===//

static std::string srcText(Sema &S, const Expr *E) {
  const SourceManager &SM = S.getSourceManager();
  SourceRange R = E->getSourceRange();
  if (R.isValid()) {
    // Inside a macro argument (a contract in _Pre(...)) the argument's own
    // text, not the whole expansion.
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
    case CErr::Shape:
      S.SafeCDiag(Bad->getExprLoc(), "contract-shape") << Which;
      break;
    case CErr::Type:
      S.SafeCDiag(Bad->getExprLoc(), "contract-type") << srcText(S, Bad);
      break;
    case CErr::BitField:
    case CErr::Volatile:
    case CErr::Flexible:
      S.SafeCDiag(Bad->getExprLoc(), "contract-field")
          << srcText(S, Bad)
          << (R.Err == CErr::Volatile   ? 1
              : R.Err == CErr::Flexible ? 2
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
    case CErr::Big:
      S.SafeCDiag(Bad->getExprLoc(), "contract-big") << srcText(S, Bad);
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
    // Only Safe C code calls a function, and only directly: main is called
    // by the system.
    if (K == SafeCContractKind::Pre && FD->isMain()) {
      S.SafeCDiag(Cond->getExprLoc(), "contract-main");
      return false;
    }
  }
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
  // A union starts as its first member, zero.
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

SafeCLibcWrites clang::safeCLibcWrites(const ASTContext &Ctx,
                                       const FunctionDecl *FD) {
  if (!FD || !FD->getIdentifier() || !FD->isExternC() ||
      !safec::isWrittenByLibrary(Ctx, FD))
    return SafeCLibcWrites::Unknown;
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
    return SafeCLibcWrites::Nothing;
  if (llvm::is_contained(
          {"fwrite", "fread", "fclose", "fflush", "fputs", "fputc", "putc"}, N))
    return SafeCLibcWrites::Args;
  if (llvm::is_contained({"memcpy", "memmove", "memset", "snprintf", "strtol",
                          "strtoul", "strtoll", "strtoull", "strtod", "strtof",
                          "strtold"},
                         N))
    return SafeCLibcWrites::Args;
  return SafeCLibcWrites::Unknown;
}

std::optional<SafeCLibraryPost>
clang::safeCLibraryPost(const ASTContext &Ctx, const FunctionDecl *FD) {
  if (!FD->getIdentifier() || !FD->isExternC() ||
      !FD->getReturnType()->isIntegerType())
    return std::nullopt;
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

bool clang::safeCIsInvariantEachField(const ASTContext &Ctx,
                                      const FieldDecl *FD) {
  return invariantUses(invariantOf(Ctx, FD->getParent()), CLeaf::Each, FD);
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

bool clang::safeCMayHold(const ASTContext &Ctx, QualType T,
                         const RecordDecl *RD) {
  T = T.getCanonicalType();
  if (T->isVoidType() || T->isIncompleteType())
    return true;
  if (const auto *AT = Ctx.getAsArrayType(T))
    return safeCMayHold(Ctx, AT->getElementType(), RD);
  const RecordDecl *R = T->getAsRecordDecl();
  if (!R)
    return false;
  if (R->getCanonicalDecl() == RD->getCanonicalDecl())
    return true;
  R = R->getDefinition();
  return !R || llvm::any_of(R->fields(), [&](const FieldDecl *F) {
    return safeCMayHold(Ctx, F->getType(), RD);
  });
}

bool clang::safeCIsInvariantField(const ASTContext &Ctx, const FieldDecl *FD) {
  return llvm::any_of(invariantOf(Ctx, FD->getParent()), [&](const CCmp &C) {
    return llvm::any_of(
        C.Atoms, [&](const CAtom &A) { return A.X.FD == FD || A.Y.FD == FD; });
  });
}

void clang::noteSafeCInvariantBytes(Sema &S, SourceLocation Loc, QualType T) {
  if (const RecordDecl *RD = safeCInvariantIn(S.getASTContext(), T))
    S.SafeCDiag(Loc, "invariant-note-bytes")
        << S.getASTContext().getCanonicalTagType(RD);
}

void clang::checkSafeCInvariantGlobal(Sema &S, const VarDecl *VD,
                                      bool EndOfTU) {
  if (!VD->hasGlobalStorage() ||
      S.getSourceManager().isInSystemHeader(VD->getLocation()) ||
      !safeCInvariantIn(S.getASTContext(), VD->getType()))
    return;
  if (VD->isFileVarDecl() && !VD->getInit()) {
    // Zero, unless some declaration of it has an initializer.
    if (!EndOfTU || VD != VD->getCanonicalDecl() || VD->getAnyInitializer() ||
        VD->hasDefinition() == VarDecl::DeclarationOnly)
      return;
  } else if (EndOfTU) {
    return;
  }
  Analyzer(S, VD, nullptr, nullptr).checkGlobal(VD);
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
        WalkBound(llvm::make_range(MS->opaquevalues_begin(),
                                   MS->opaquevalues_end()));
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
