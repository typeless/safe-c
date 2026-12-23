//===- SafeCOwnershipRules.h - Safe C's checks on declarations --*- C++ -*-===//
//
// The AST side of SafeCOwnership.cpp: what a type's marks mean, the library
// contract kinds, and FileRules, the checks on a whole file's declarations.
// Nothing here knows about CIR or the dataflow; FunctionCheck uses it through
// FileRules. Private to SafeCOwnership.cpp.
//
//===----------------------------------------------------------------------===//

#ifndef CLANG_LIB_CIR_FRONTENDACTION_SAFECOWNERSHIPRULES_H
#define CLANG_LIB_CIR_FRONTENDACTION_SAFECOWNERSHIPRULES_H

#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/SafeCTypes.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Sema/SafeCRules.h"
#include "clang/Sema/Sema.h"
#include "llvm/ADT/MapVector.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/ADT/StringSwitch.h"
#include <map>

namespace clang::safec_ownership {

inline StringRef pointerKind(QualType T) { return safec::pointerKind(T); }
inline bool isOwned(QualType T) { return pointerKind(T) == "owned"; }

/// '_In_pool' on a pointer: it points into the pool that what holds it (a
/// struct, for a field) is in.
inline bool inPool(QualType T) { return pointerKind(T) == "in_pool"; }

/// An '_In_pool' field. The end pointer of '__ended_by' has its type rebuilt
/// by the bounds checks without the mark (a types file's restatement keeps
/// only that type); it is in the block its start pointer is in, so it is
/// '_In_pool' when the start pointer is.
inline bool inPool(const FieldDecl *F, bool End = true) {
  if (!F)
    return false;
  if (inPool(F->getType()) ||
      (F->getTypeSourceInfo() && inPool(F->getTypeSourceInfo()->getType())))
    return true;
  const auto *DR = End ? F->getType()->getAs<DynamicRangePointerType>() : nullptr;
  const Expr *Start = DR ? DR->getStartPointer() : nullptr;
  if (!Start)
    return false;
  Start = Start->IgnoreParenImpCasts();
  const ValueDecl *D = nullptr;
  if (const auto *M = dyn_cast<MemberExpr>(Start))
    D = M->getMemberDecl();
  else if (const auto *R = dyn_cast<DeclRefExpr>(Start))
    D = R->getDecl();
  return inPool(dyn_cast_or_null<FieldDecl>(D), false);
}

/// The name an '_In_pool_of(p)' mark on T gives ("p"), or nothing.
inline std::optional<StringRef> inPoolOfName(QualType T) {
  if (T.isNull() || pointerKind(T) != "in_pool_of")
    return std::nullopt;
  // (The mark's own sugar, walked as pointerKind walks it.)
  for (const Type *Cur = T.getTypePtr(); Cur;) {
    if (const auto *AT = dyn_cast<AttributedType>(Cur)) {
      if (const auto *A = dyn_cast_or_null<AnnotateTypeAttr>(AT->getAttr());
          A && A->getAnnotation() == "safec_in_pool_of") {
        if (A->args_size() != 1)
          return std::nullopt;
        const auto *S =
            dyn_cast<StringLiteral>((*A->args_begin())->IgnoreParenImpCasts());
        if (!S)
          return std::nullopt;
        return S->getString();
      }
      Cur = AT->getModifiedType().getTypePtr();
      continue;
    }
    QualType Next = Cur->getLocallyUnqualifiedSingleStepDesugaredType();
    Cur = Next.getTypePtr() == Cur ? nullptr : Next.getTypePtr();
  }
  return std::nullopt;
}

/// The sibling field an '_In_pool_of(p)' field names ('p', an owning pool
/// handle), or null: '*F' is in the pool that field owns.
inline const FieldDecl *inPoolOf(const FieldDecl *F) {
  if (!F)
    return nullptr;
  for (QualType T : {F->getType(), F->getTypeSourceInfo()
                                       ? F->getTypeSourceInfo()->getType()
                                       : QualType()}) {
    std::optional<StringRef> N = inPoolOfName(T);
    if (!N)
      continue;
    for (const FieldDecl *P : F->getParent()->fields())
      if (P->getName() == *N)
        return P;
    return nullptr;
  }
  return nullptr;
}

/// '_In_pool_of(p)' on a parameter or the result of FD (T is its type): the
/// index of parameter 'p', whose pool the pointer is in. -1: no such mark;
/// -2: the mark names no parameter.
inline int poolParamOf(const FunctionDecl *FD, QualType T) {
  std::optional<StringRef> N = inPoolOfName(T);
  if (!N)
    return pointerKind(T) == "in_pool_of" ? -2 : -1;
  for (const ParmVarDecl *P : FD->parameters())
    if (!P->getName().empty() && P->getName() == *N)
      return P->getFunctionScopeIndex();
  return -2;
}
/// Parameter I of FD (-1: the result) is '_In_pool_of(p)': p's index, as
/// poolParamOf. Each declaration names its own parameters.
inline int poolParamOf(const FunctionDecl *FD, int I) {
  if (I < 0)
    return poolParamOf(FD, FD->getReturnType());
  // An earlier declaration can have fewer parameters: the compiler's own of a
  // library function whose name the program gives to another one ('index').
  if (unsigned(I) >= FD->getNumParams())
    return -1;
  const ParmVarDecl *P = FD->getParamDecl(I);
  int K = poolParamOf(FD, P->getType());
  if (K == -1 && P->getTypeSourceInfo())
    K = poolParamOf(FD, P->getTypeSourceInfo()->getType());
  return K;
}
/// The parameter that the chain of '_In_pool_of' tags from parameter I (-1:
/// the result) ends at, one with no such tag: the pool handle, or the first
/// block ('struct file *f, struct buf *_In_pool_of(f) b' ends at 'f'). -1: I
/// has no tag; -2: a tag names no parameter; -3: the tags form a cycle.
inline int poolRootOf(const FunctionDecl *FD, int I) {
  int K = poolParamOf(FD, I);
  for (unsigned N = 0; K >= 0 && N <= FD->getNumParams(); ++N) {
    int Next = poolParamOf(FD, K);
    if (Next == -1)
      return K;
    K = Next;
  }
  return K < 0 ? K : -3;
}
/// Parameter K, named by an '_In_pool_of(k)' tag, is a block rather than the
/// pool handle: it is itself '_In_pool_of', or points to a struct with
/// '_In_pool' fields (PoolStruct), which lives only in a pool's memory.
template <typename PoolStructFn>
inline bool poolBlockParam(const FunctionDecl *FD, int K, PoolStructFn PoolStruct) {
  if (K < 0 || unsigned(K) >= FD->getNumParams())
    return false;
  QualType T = FD->getParamDecl(K)->getType();
  return poolParamOf(FD, K) != -1 ||
         (T->isPointerType() && PoolStruct(T->getPointeeType()));
}
/// Parameter I of FD is the pool that another parameter or the result is
/// '_In_pool_of'.
inline bool namedPool(const FunctionDecl *FD, unsigned I) {
  if (poolParamOf(FD, -1) == int(I))
    return true;
  for (unsigned J = 0; J < FD->getNumParams(); ++J)
    if (poolParamOf(FD, int(J)) == int(I))
      return true;
  return false;
}
/// '_In_pool_of' fields that name F.
inline SmallVector<const FieldDecl *, 2> poolDependents(const FieldDecl *F) {
  SmallVector<const FieldDecl *, 2> Out;
  if (F)
    for (const FieldDecl *S : F->getParent()->fields())
      if (inPoolOf(S) == F)
        Out.push_back(S);
  return Out;
}

/// Every level of a pointer to pointers is an owner.
inline bool ownedAtEveryLevel(QualType T) {
  while (const ArrayType *AT = T->getAsArrayTypeUnsafe())
    T = AT->getElementType();
  for (; T->isPointerType(); T = T->getPointeeType())
    if (!T->getPointeeType()->isFunctionType() && !isOwned(T))
      return false;
  return true;
}

//===----------------------------------------------------------------------===//
// Library contracts, by what a call does with pointers. A function whose
// prototype has no pointer needs none. Left out on purpose: strtok, va_list,
// and whatever keeps a pointer (putenv, setvbuf, pthread_create). A system
// header can give its own: see attrContract.
//===----------------------------------------------------------------------===//

using safec::Lib;
using safec::libName;
using safec::libraryContract;

//===----------------------------------------------------------------------===//
// Checks on declarations, for a whole file
//===----------------------------------------------------------------------===//

class FileRules {
public:
  ASTContext &Ctx;
  Sema &S;
  std::string ResourceDir; // safec.h and the compiler's other headers
  FileRules(Sema &S, StringRef ResourceDir)
      : Ctx(S.Context), S(S), ResourceDir(ResourceDir) {}

  /// Some declaration of F has '__attribute__((annotate(Name)))'.
  static bool annotated(const FunctionDecl *F, StringRef Name) {
    return F && llvm::any_of(F->redecls(), [&](const FunctionDecl *D) {
             return llvm::any_of(D->specific_attrs<AnnotateAttr>(),
                                 [&](const AnnotateAttr *A) {
                                   return A->getAnnotation() == Name;
                                 });
           });
  }
  /// A library function's contract from its declaration: GCC's
  /// 'malloc(dealloc, index)' (glibc's headers use it) and Clang's
  /// 'ownership_returns/takes/holds'. Owner sets who may free the result;
  /// Frees sets the argument freed and its family.
  /// '_Until_next_call': the result points into storage the library may
  /// change at its next call, as getenv's does (the compiler's own table says
  /// so for the C library; this says it for any other).
  static bool untilNextCall(const FunctionDecl *F) {
    return annotated(F, "safec_until_next_call");
  }
  /// '_In_pool' on the result, as a mark on the returned pointer's type (the
  /// macro) or on the function (phase 1's spelling, still read).
  static bool inPoolResult(const FunctionDecl *F) {
    return annotated(F, "safec_in_pool") ||
           (F && llvm::any_of(F->redecls(), [](const FunctionDecl *D) {
              return inPool(D->getReturnType());
            }));
  }
  /// '_In_pool' with GCC's 'malloc' (no deallocator): a pool allocator. Its
  /// result is a fresh block of the pool its first borrowed parameter is the
  /// handle of, and the call frees and moves no earlier block. The body is
  /// trusted: nothing checks that promise.
  static bool poolAllocator(const FunctionDecl *F) {
    return inPoolResult(F) &&
           llvm::any_of(F->redecls(), [](const FunctionDecl *D) {
             return llvm::any_of(D->specific_attrs<RestrictAttr>(),
                                 [](const RestrictAttr *A) {
                                   return !A->getDeallocator();
                                 });
           });
  }
  Lib attrContract(const FunctionDecl *F, unsigned &Arg,
                   SmallVectorImpl<std::string> &Closers, std::string &Family) {
    // Clang's ownership attributes name a family; "malloc" is free's.
    auto Fam = [](StringRef M) {
      return M == "malloc" ? std::string("free") : M.str();
    };
    if (untilNextCall(F))
      return Lib::UntilNextCall;
    bool Takes = false;
    for (const FunctionDecl *D : F->redecls()) {
      for (const auto *A : D->specific_attrs<RestrictAttr>())
        if (const FunctionDecl *Dealloc = deallocator(A))
          if (!llvm::is_contained(Closers, Dealloc->getName()))
            Closers.push_back(Dealloc->getName().str());
      for (const auto *A : D->specific_attrs<OwnershipAttr>()) {
        std::string M = Fam(A->getModule()->getName());
        if (A->getOwnKind() == OwnershipAttr::Returns) {
          if (!llvm::is_contained(Closers, M))
            Closers.push_back(M);
        } else if (A->args_size()) {
          Takes = true;
          Arg = A->args_begin()->getASTIndex();
          Family = M;
        }
      }
    }
    if (!Closers.empty())
      return Lib::Owner;
    if (Takes)
      return Lib::Frees;
    if (auto It = deallocs().find(F->getCanonicalDecl());
        It != deallocs().end()) {
      Arg = It->second;
      Family = F->getName().str();
      return Lib::Frees;
    }
    return Lib::None;
  }
  static const FunctionDecl *deallocator(const RestrictAttr *A) {
    const auto *E = dyn_cast_or_null<DeclRefExpr>(A->getDeallocator());
    return E ? dyn_cast<FunctionDecl>(E->getDecl()) : nullptr;
  }
  /// Every function some declaration in the file names as a deallocator, and
  /// the parameter it frees.
  const llvm::DenseMap<const FunctionDecl *, unsigned> &deallocs() {
    if (!Deallocs) {
      Deallocs.emplace();
      for (const Decl *D : Ctx.getTranslationUnitDecl()->decls())
        if (const auto *FD = dyn_cast<FunctionDecl>(D))
          for (const auto *A : FD->specific_attrs<RestrictAttr>())
            if (const FunctionDecl *Dealloc = deallocator(A))
              (*Deallocs)[Dealloc->getCanonicalDecl()] =
                  A->getDeallocatorPtrArgIndex().getASTIndex();
    }
    return *Deallocs;
  }
  std::optional<llvm::DenseMap<const FunctionDecl *, unsigned>> Deallocs;

  /// '__unsafe' functions some other check relied on being '__unsafe' (a
  /// signal handler that calls more than 'write' and '_exit').
  llvm::SmallPtrSet<const FunctionDecl *, 4> ReliesOnUnsafe;
  /// While set, errors are counted here instead of reported: the trial run
  /// that decides whether an '__unsafe' function needed ownership turned off.
  unsigned *Counting = nullptr;

  /// Marked '__unsafe' ([[clang::suppress("safe-c")]]) on the function.
  static bool unsafeFunction(const FunctionDecl *FD) {
    return llvm::any_of(FD->redecls(), [](const FunctionDecl *R) {
      return llvm::any_of(
          R->specific_attrs<SuppressAttr>(), [](const SuppressAttr *A) {
            return llvm::is_contained(A->diagnosticIdentifiers(), "safe-c");
          });
    });
  }
  /// An attribute Sema allows only on an '__unsafe' function. Such a
  /// function's '__unsafe' may be there for the attribute alone, so it keeps
  /// its ownership checks (an audited hot loop, a lock's own acquire, code
  /// that runs before the startup checks, a kernel's '__init' functions).
  static bool needsUnsafeForAttribute(const FunctionDecl *FD) {
    return llvm::any_of(FD->redecls(), [](const FunctionDecl *R) {
      return R->hasAttr<NoSanitizeAttr>() ||
             R->hasAttr<NoThreadSafetyAnalysisAttr>() ||
             R->hasAttr<ConstructorAttr>() || R->hasAttr<DestructorAttr>() ||
             R->hasAttr<SectionAttr>() || R->hasAttr<AssumeAlignedAttr>() ||
             R->hasAttr<NoStackProtectorAttr>();
    });
  }
  /// The ownership checks skip the body: the function is '__unsafe' and its
  /// callers are held to its signature.
  static bool trusted(const FunctionDecl *FD) {
    return unsafeFunction(FD) && !needsUnsafeForAttribute(FD);
  }
  /// What only an '__unsafe' function's signature can promise, whatever its
  /// body: arguments to '...' are neither freed nor kept, an '_Empties'
  /// owner out parameter is left null, and a pool allocator's block is new.
  /// ('target' needs the mark too, and is for vector code, which no ownership
  /// rule covers: its body isn't checked.)
  static bool signatureNeedsUnsafe(const FunctionDecl *FD) {
    return FD->isVariadic() || poolAllocator(FD) ||
           FD->hasAttr<TargetAttr>() ||
           llvm::any_of(FD->parameters(), [](const ParmVarDecl *P) {
             return ownerOut(P->getType()) &&
                    pointerKind(P->getType()) == "empties";
           });
  }
  bool mine(const Decl *D) const {
    SourceManager &SM = Ctx.getSourceManager();
    if (D->getLocation().isInvalid() || SM.isInSystemHeader(D->getLocation()))
      return false;
    return ResourceDir.empty() ||
           !SM.getFilename(SM.getExpansionLoc(D->getLocation()))
                .starts_with(ResourceDir);
  }
  /// Is F's body in this file, outside the system headers? The file's own
  /// 'abort' is then a function like any other, though a library has one too.
  bool definedHere(const FunctionDecl *F) const {
    const FunctionDecl *Def = F ? F->getDefinition() : nullptr;
    return Def && mine(Def);
  }
  bool hasOwners(QualType T) const {
    T = Ctx.getBaseElementType(T).getCanonicalType();
    if (T->isPointerType() || T->isBlockPointerType())
      return true;
    if (const auto *AT = T->getAs<AtomicType>())
      return hasOwners(AT->getValueType());
    const RecordDecl *RD = T->getAsRecordDecl();
    RD = RD ? RD->getDefinition() : nullptr;
    // A library's struct holds the library's pointers.
    return RD && mine(RD) &&
           llvm::any_of(RD->fields(), [&](const FieldDecl *F) {
             return hasOwners(F->getType());
           });
  }
  /// Changing it could free something: it holds an owner or a borrow. (Not
  /// '_Static', '_Unchecked' or function pointers, which nothing frees.)
  bool canFree(QualType T) const {
    // (The marks are sugar on the type: read them before it is made canonical.)
    while (const auto *AT = Ctx.getAsArrayType(T))
      T = AT->getElementType();
    if (T->isFunctionPointerType())
      return false;
    if (T->isPointerType() || T->isBlockPointerType()) {
      // (An '_In_pool' field points into the pool its struct is in, which
      // a store to the struct does not free.)
      StringRef K = pointerKind(T);
      return K != "static" && K != "unchecked" && K != "in_pool";
    }
    T = T.getCanonicalType();
    if (const auto *AT = T->getAs<AtomicType>())
      return canFree(AT->getValueType());
    const RecordDecl *RD = T->getAsRecordDecl();
    RD = RD ? RD->getDefinition() : nullptr;
    // (A types file's pool struct is described field by field.)
    if (RD && !mine(RD) && !(restated(RD) && poolStruct(T)))
      return true;
    // (inPool(F), not the field's type: '__ended_by' rebuilds the type
    // without the mark, so only the field knows it is '_In_pool'.)
    return RD && llvm::any_of(RD->fields(), [&](const FieldDecl *F) {
             return !inPool(F) && canFree(F->getType());
           });
  }
  /// What a '_Static' pointer may not point to: a T that holds an owner or a
  /// borrow of the program's. (hasOwners alone counts function pointers, which
  /// nothing frees; canFree alone counts every library struct, and FFmpeg's
  /// 'const AVCodec *' is the library's own static table.)
  bool staticOwns(QualType T) const { return hasOwners(T) && canFree(T); }
  /// A call that may change a T may free what was borrowed out of it. Not
  /// hasOwners alone: that counts a library's struct as holding none of the
  /// program's owners (it is not the program's to free), but the library may
  /// free what the struct holds when it is changed, and the program may have
  /// borrowed from it (a session kept in a connection's pool, ended by closing
  /// the connection). A struct with no pointer in it (pthread_mutex_t) holds
  /// nothing to free.
  bool changeFrees(QualType T) const {
    return hasOwners(T) || (canFree(T) && holdsPointer(T));
  }
  /// Any data pointer in T, through every struct, the library's too. A struct
  /// with no definition here may hold one.
  bool holdsPointer(QualType T, unsigned Depth = 0) const {
    T = Ctx.getBaseElementType(T).getCanonicalType();
    if (const auto *AT = T->getAs<AtomicType>())
      return holdsPointer(AT->getValueType(), Depth);
    if (T->isPointerType() || T->isBlockPointerType())
      return !T->isFunctionPointerType();
    const RecordDecl *RD = T->getAsRecordDecl();
    if (!RD)
      return false;
    RD = RD->getDefinition();
    return !RD || Depth >= 8 || llvm::any_of(RD->fields(), [&](const FieldDecl *F) {
             return holdsPointer(F->getType(), Depth + 1);
           });
  }
  /// A struct with an '_In_pool' field, or one embedding such a struct: it
  /// lives only in a pool's memory, where its '_In_pool' fields point.
  bool poolStruct(QualType T) const {
    T = Ctx.getBaseElementType(T);
    const RecordDecl *RD = T->getAsRecordDecl();
    RD = RD ? RD->getDefinition() : nullptr;
    return RD && llvm::any_of(RD->fields(), [&](const FieldDecl *F) {
             QualType FT = F->getType();
             return inPool(F) ||
                    (!Ctx.getBaseElementType(FT)->isPointerType() &&
                     poolStruct(FT));
           });
  }
  void error(SourceLocation L, SafeCRule Rule, const Twine &Msg) {
    if (Counting) {
      ++*Counting;
      return;
    }
    DiagnosticsEngine &D = Ctx.getDiagnostics();
    D.Report(L, D.getCustomDiagID(DiagnosticsEngine::Error, "%0 [%1]"))
        << Msg.str() << safeCCode(Rule);
  }
  void note(SourceLocation L, const Twine &Msg) {
    if (Counting)
      return;
    DiagnosticsEngine &D = Ctx.getDiagnostics();
    D.Report(L, D.getCustomDiagID(DiagnosticsEngine::Note, "%0")) << Msg.str();
  }

  /// A '_View' struct holds borrows, each as if it were a variable of its own:
  /// it lives in locals and parameters.
  const RecordDecl *view(QualType T) const {
    const RecordDecl *RD = T->getAsRecordDecl();
    RD = RD ? RD->getDefinition() : nullptr;
    if (RD && (mine(RD) || restated(RD)))
      for (const auto *A : RD->specific_attrs<AnnotateAttr>())
        if (A->getAnnotation() == "safec_view")
          return RD;
    return nullptr;
  }
  /// A library struct a types file restated with its fields annotated
  /// (mergeSafeCTypesRecord): described as fully as the program's own.
  static bool restated(const Decl *RD) {
    return RD && llvm::any_of(RD->specific_attrs<AnnotateAttr>(),
                              [](const AnnotateAttr *A) {
                                return A->getAnnotation() == "safec_types";
                              });
  }
  static unsigned pointersIn(const RecordDecl *RD) {
    return llvm::count_if(RD->fields(), [](const FieldDecl *F) {
      return F->getType()->isPointerType() &&
             !F->getType()->isFunctionPointerType();
    });
  }
  /// A view reached through a pointer, or in an array.
  bool indirectView(QualType T) const {
    bool Through = false;
    for (;; Through = true) {
      if (T->isPointerType())
        T = T->getPointeeType();
      else if (const ArrayType *AT = T->getAsArrayTypeUnsafe())
        T = AT->getElementType();
      else
        return Through && view(T);
    }
  }
  /// Changing a view with one pointer is 'x = f(x)': the pointer it leaves with
  /// is inside the one it came with.
  bool changesView(QualType T) const {
    return T->isPointerType() && !T->getPointeeType().isConstQualified() &&
           view(T->getPointeeType());
  }
  bool constViewPointer(QualType T) const {
    return T->isPointerType() && T->getPointeeType().isConstQualified() &&
           view(T->getPointeeType());
  }

  /// Constant at every level, so its pointers are the ones it was initialized
  /// with, and those are addresses of globals and literals.
  bool isTable(QualType T) const {
    QualType E = Ctx.getBaseElementType(T);
    if (!E.isConstQualified())
      return false;
    if (E->isFunctionPointerType())
      return marks(pointedProto(E)).has_value();
    if (E->isPointerType())
      return !E->getPointeeType()->isPointerType() && !isOwned(E) &&
             (!hasOwners(E->getPointeeType()) || isTable(E->getPointeeType()));
    const RecordDecl *RD = E->getAsRecordDecl();
    RD = RD ? RD->getDefinition() : nullptr;
    return RD && mine(RD) && !RD->isUnion() &&
           llvm::all_of(RD->fields(), [&](const FieldDecl *F) {
             QualType FT = F->getType();
             return !hasOwners(FT) || pointerKind(FT) == "static" ||
                    (FT->isFunctionPointerType() && marks(pointedProto(FT)));
           });
  }
  /// '__unsafe' on the declaration of a variable.
  static bool unsafeVariable(const VarDecl *V) {
    return llvm::any_of(V->redecls(), [](const VarDecl *D) {
      return llvm::any_of(D->attrs(), safec::isUnsafeAttr);
    });
  }

  /// What a function type promises about its pointers; nothing if it has no
  /// rule.
  std::optional<SmallVector<std::string, 4>>
  marks(const FunctionProtoType *P) const {
    if (!P || P->isVariadic())
      return std::nullopt;
    SmallVector<std::string, 4> Out;
    auto Add = [&](QualType T, bool Param) {
      if (indirectView(T))
        return false;
      // Read as a named function's is: the call passes the address of an
      // '_Unchecked' variable.
      if (Param && pointsToUnchecked(T)) {
        Out.push_back("to unchecked");
        return true;
      }
      if (T->isPointerType() ? T->getPointeeType()->isPointerType() ||
                                   T->isFunctionPointerType()
                             : hasOwners(T))
        return false;
      Out.push_back(safec::pointerMark(T));
      return true;
    };
    for (QualType T : P->getParamTypes())
      if (!Add(T, /*Param=*/true))
        return std::nullopt;
    if (!Add(P->getReturnType(), /*Param=*/false))
      return std::nullopt;
    return Out;
  }
  /// The address of an '_Unchecked' pointer, where any pointer may be put.
  static bool pointsToUnchecked(QualType T) {
    return T->isPointerType() && T->getPointeeType()->isPointerType() &&
           !T->getPointeeType()->getPointeeType()->isPointerType() &&
           pointerKind(T->getPointeeType()) == "unchecked";
  }
  /// `char *_Static const *`: pointers that live as long as the program, which
  /// nothing changes through this. Main's arguments can be passed as one.
  static bool pointsToStatic(QualType T) {
    return T->isPointerType() && T->getPointeeType()->isPointerType() &&
           T->getPointeeType().isConstQualified() &&
           T->getPointeeType()->getPointeeType()->isAnyCharacterType() &&
           pointerKind(T->getPointeeType()) == "static";
  }
  /// `T *_Owned _Nullable *p`, an owner out parameter: '*p' is an owner of the
  /// caller's, as 'h->v' is for 'struct { T *_Owned _Nullable v; } *h'
  /// (safe-c-lean/OUTARGS.md, rules 14 and 15).
  static bool ownerOut(QualType T) {
    return T->isPointerType() && T->getPointeeType()->isPointerType() &&
           !T->getPointeeType()->getPointeeType()->isPointerType() &&
           !T->getPointeeType()->getPointeeType()->isFunctionType() &&
           !T->getPointeeType().isConstQualified() && isOwned(T->getPointeeType());
  }
  /// For '_Send': the first pointer reachable in T (through fields, nested
  /// structs and arrays) that is neither '_Owned' nor '_Static', or null. Such
  /// a pointer is a borrow of the sending thread's memory.
  const FieldDecl *borrowIn(QualType T, unsigned Depth = 0) const {
    T = Ctx.getBaseElementType(T).getCanonicalType();
    const RecordDecl *RD = T->getAsRecordDecl();
    if (!RD || !RD->getDefinition())
      return nullptr;
    // Too deep to look through: say so rather than pass it (a pointer ten
    // structs down got past, review 2026-11-29).
    if (Depth > 8)
      return RD->getDefinition()->field_empty()
                 ? nullptr
                 : *RD->getDefinition()->field_begin();
    for (const FieldDecl *F : RD->getDefinition()->fields()) {
      QualType FT = Ctx.getBaseElementType(F->getType());
      if (FT->isFunctionPointerType())
        continue;
      if (FT->isPointerType()) {
        StringRef K = pointerKind(FT);
        if (K != "owned" && K != "static")
          return F;
        if (K == "owned")
          if (const FieldDecl *In = borrowIn(FT->getPointeeType(), Depth + 1))
            return In;
        continue;
      }
      if (const FieldDecl *In = borrowIn(FT, Depth + 1))
        return In;
    }
    return nullptr;
  }
  static bool sends(const ParmVarDecl *P) {
    for (const auto *A : P->specific_attrs<AnnotateAttr>())
      if (A->getAnnotation() == "safec_send")
        return true;
    return false;
  }
  static const FunctionProtoType *pointedProto(QualType T) {
    return T->isFunctionPointerType()
               ? T->getPointeeType()->getAs<FunctionProtoType>()
               : nullptr;
  }

  /// A struct whose pointers are all functions or '_Static' can be shared: a
  /// store to one is checked wherever it is.
  bool isShareable(QualType T) const {
    T = Ctx.getBaseElementType(T);
    if (T->isPointerType())
      return false;
    const RecordDecl *RD = T->getAsRecordDecl();
    RD = RD ? RD->getDefinition() : nullptr;
    return RD && mine(RD) && !RD->isUnion() &&
           llvm::all_of(RD->fields(), [&](const FieldDecl *F) {
             QualType FT = F->getType(), E = Ctx.getBaseElementType(FT);
             return !hasOwners(FT) || isShareable(FT) ||
                    (E->isFunctionPointerType() && marks(pointedProto(E))) ||
                    (pointerKind(FT) == "unchecked" && E->isPointerType() &&
                     !E->getPointeeType()->isPointerType()) ||
                    (pointerKind(FT) == "static" && E->isPointerType() &&
                     !hasOwners(E->getPointeeType()));
           });
  }
  /// An initializer runs in no function body: the functions it names.
  void initializer(const Expr *Init, bool Unsafe) {
    struct Names : RecursiveASTVisitor<Names> {
      FileRules &R;
      bool Unsafe;
      llvm::SmallPtrSet<const Expr *, 4> Called;
      Names(FileRules &R, bool Unsafe) : R(R), Unsafe(Unsafe) {}
      bool VisitCallExpr(CallExpr *C) {
        Called.insert(C->getCallee()->IgnoreParenImpCasts());
        return true;
      }
      // A compound literal in a global's initializer is a global with no
      // name, which any thread can change (review 2026-11-29: a 'const'
      // table pointing at '(long[1]){0}').
      bool VisitCompoundLiteralExpr(CompoundLiteralExpr *E) {
        if (!Unsafe && E->isFileScope() &&
            !R.Ctx.getBaseElementType(E->getType()).isConstQualified())
          R.error(E->getBeginLoc(), SafeCRule::SharedMutable,
                  "a compound literal outside a function is a global any thread "
                  "can change; make its type 'const', or name it as a global "
                  "that is '_Thread_local', '_Atomic' or '_Guarded_by(lock)'");
        return true;
      }
      bool VisitDeclRefExpr(DeclRefExpr *E) {
        if (Called.contains(E))
          return true;
        const auto *F = dyn_cast<FunctionDecl>(E->getDecl());
        if (F && !R.definedHere(F) && (!R.mine(F) || F->getBuiltinID()))
          R.error(E->getExprLoc(), SafeCRule::UncheckedCall,
                  "a library's prototype says nothing of what it "
                  "frees; write a small function that calls it");
        return true;
      }
    } W(*this, Unsafe);
    if (Init)
      W.TraverseStmt(const_cast<Expr *>(Init));
  }

  /// Numbers at every depth: numbers, arrays of them, and structs of them.
  /// A struct like this nested in a pool struct adds only number slots to its
  /// blocks (safe-c-lean POOLS.md, H4 on C types). Unions stay refused.
  bool numbersOnly(QualType T, unsigned Depth = 0) const {
    T = Ctx.getBaseElementType(T).getCanonicalType();
    if (T->isIntegralOrEnumerationType() || T->isRealFloatingType())
      return true;
    const RecordDecl *RD = T->getAsRecordDecl();
    RD = RD ? RD->getDefinition() : nullptr;
    return RD && !RD->isUnion() && Depth < 8 && !RD->field_empty() &&
           llvm::all_of(RD->fields(), [&](const FieldDecl *F) {
             return numbersOnly(F->getType(), Depth + 1);
           });
  }
  /// A struct every pattern of bytes is a value of: numbers at every depth,
  /// with no 'bool', enum or '_BitInt' (patterns that are not values) and
  /// alignment 1 (bytes have none). Seeing bytes as one reads no pointer and
  /// frees nothing (safe-c-lean POOLS.md, casts).
  bool bytesStruct(QualType T, unsigned Depth = 0) const {
    T = Ctx.getBaseElementType(T).getCanonicalType().getUnqualifiedType();
    if (T->isBooleanType() || T->isEnumeralType() || T->isBitIntType())
      return false;
    if (T->isIntegerType() || T->isRealFloatingType())
      return true;
    const RecordDecl *RD = T->getAsRecordDecl();
    RD = RD ? RD->getDefinition() : nullptr;
    return RD && !RD->isUnion() && Depth < 8 && !RD->field_empty() &&
           Ctx.getTypeAlignInChars(T).isOne() &&
           llvm::all_of(RD->fields(), [&](const FieldDecl *F) {
             return bytesStruct(F->getType(), Depth + 1);
           });
  }
  /// A pointer to bytes ('void', 'char', 'unsigned char') converted to a
  /// pointer to a 'bytesStruct', or back.
  bool bytesView(QualType From, QualType To) const {
    auto Pointee = [&](QualType P) {
      P = P.getCanonicalType();
      return P->isArrayType() ? Ctx.getBaseElementType(P)
             : P->isPointerType() ? P->getPointeeType()
                                  : QualType();
    };
    QualType F = Pointee(From), T = Pointee(To);
    if (F.isNull() || T.isNull() || !To->isPointerType() || isOwned(To))
      return false;
    auto Bytes = [](QualType Q) {
      Q = Q.getCanonicalType();
      return Q->isVoidType() || Q->isCharType();
    };
    auto View = [&](QualType Q) { return Q->isRecordType() && bytesStruct(Q); };
    return (Bytes(F) && View(T)) || (View(F) && Bytes(T));
  }
  /// H4: a pool struct holds only numbers, arrays of numbers, '_In_pool'
  /// pointers, '_Static' pointers, structs of numbers and pool structs.
  /// Nothing reachable from a block can then be freed but by ending the pool,
  /// which only its owner does: so a borrowed pool handle may be passed next
  /// to its own blocks. Anything else is refused (fail closed). H5: a count
  /// of a pointer here is 'const', so a block reached two ways never has its
  /// bounds changed under the other.
  bool poolField(const FieldDecl *F) {
    QualType T = F->getType(), E = Ctx.getBaseElementType(T);
    auto Refuse = [&](StringRef What) {
      error(F->getLocation(), SafeCRule::PoolContents,
            "field '" + F->getNameAsString() + "' is " + What +
                ", but a struct "
                "with '_In_pool' fields may hold only numbers, '_In_pool' and "
                "'_Static' pointers, structs of numbers and structs like it, so "
                "that nothing in its pool can be freed except by destroying the pool");
      return false;
    };
    if (inPool(F)) {
      if (const auto *CA = T->getAs<CountAttributedType>())
        for (const TypeCoupledDeclRefInfo &D : CA->dependent_decls())
          if (const ValueDecl *C = D.getDecl();
              C && !C->getType().isConstQualified()) {
            error(F->getLocation(), SafeCRule::CountChanged,
                  "declare '" + C->getNameAsString() + "' 'const': it is the count of '" +
                      F->getNameAsString() +
                      "' in a pool struct, and two pointers "
                      "to one block could otherwise change its bounds under each other");
            return false;
          }
      return true;
    }
    // A '_Static' field is stored to only with literals and the addresses of
    // globals (the store check, 'inStaticField'), so it never points into a
    // pool that can end before the struct's does (Pool.lean, sstore).
    if (T->isPointerType() && pointerKind(T) == "static" &&
        !hasOwners(T->getPointeeType()))
      return true;
    if (pointerKind(T) == "in_pool_of")
      return Refuse("an '_In_pool_of' pointer, whose pool is owned elsewhere");
    if (E->isAnyPointerType() || E->isBlockPointerType() ||
        E->isMemberPointerType())
      return Refuse(isOwned(E) ? "an '_Owned' pointer" : "a pointer that is not '_In_pool'");
    if (E->isAtomicType())
      return Refuse("'_Atomic'");
    if (const RecordDecl *RD = E->getAsRecordDecl()) {
      if (numbersOnly(E))
        return true;
      // (A union with an '_In_pool' member is refused at that member.)
      if (RD->isUnion() && poolStruct(E))
        return true;
      if (RD->isUnion() || !poolStruct(E))
        return Refuse(RD->isUnion() ? "a union" : "a struct with no '_In_pool' field");
      return true;
    }
    if (E->isIntegralOrEnumerationType() || E->isRealFloatingType())
      return true;
    return Refuse("of a type a pool struct may not hold");
  }
  /// (With one member there is nothing to confuse it with.)
  static bool inUnion(const FieldDecl *F) {
    const RecordDecl *RD = F->getParent();
    return RD->isUnion() &&
           std::distance(RD->field_begin(), RD->field_end()) > 1;
  }
  void field(const FieldDecl *F) {
    QualType T = F->getType(), E = Ctx.getBaseElementType(T);
    // The lock checker finds a field's declaration through its struct's name;
    // a struct with none would let guarded fields go unchecked.
    if ((F->hasAttr<GuardedByAttr>() || F->hasAttr<PtGuardedByAttr>()) &&
        F->getParent()->getDeclName().isEmpty())
      error(F->getLocation(), SafeCRule::Guarded,
            "a guarded field in a struct with no name has no rule "
            "yet; name the struct");
    if (poolStruct(Ctx.getCanonicalTagType(F->getParent())) && !poolField(F))
      return;
    if (view(E) || indirectView(T))
      return error(F->getLocation(), SafeCRule::ViewUse,
                   "a '_View' lives only in locals and parameters; "
                   "keep its fields here as owners or indexes");
    if (view(Ctx.getCanonicalTagType(F->getParent()))) {
      bool Plain = T->isFunctionPointerType()
                       ? marks(pointedProto(T)).has_value()
                       : T->isPointerType() && pointerKind(T).empty() &&
                             !T->getPointeeType()->isPointerType();
      if (hasOwners(T) && !Plain)
        error(F->getLocation(), SafeCRule::ViewUse,
              "a '_View' holds borrows and numbers; a pointer here "
              "has no annotation and does not point to a pointer");
      return;
    }
    if (!E->isPointerType()) {
      if (inUnion(F) && hasOwners(E))
        error(F->getLocation(), SafeCRule::UnionDeclaration,
              "a union holding owners has no checked access; "
              "use one field per member");
      return;
    }
    if (pointerKind(T) == "in_pool_of") {
      // Null whenever the pool is not there: '_Take' of the owner, or a
      // reset, is followed by nulling it (SafeCOwnership.cpp, load and call).
      const FieldDecl *P = inPoolOf(F);
      auto N = T->getNullability();
      if (!P || !P->getType()->isPointerType() || !isOwned(P->getType()) ||
          inUnion(P))
        error(F->getLocation(), SafeCRule::PoolLifetime,
              "'_In_pool_of(p)' names a field of the same struct that owns "
              "the pool: 'T *_Owned _Nullable p'");
      else if (inUnion(F) || E->isFunctionPointerType() ||
               E->getPointeeType()->isPointerType())
        error(F->getLocation(), SafeCRule::PoolContents,
              "an '_In_pool_of' field points to data in a pool: not a "
              "function, a pointer or a member of a union");
      else if (!N || *N != NullabilityKind::Nullable)
        error(F->getLocation(), SafeCRule::MayBeNull,
              "an '_In_pool_of' field is null while its pool is gone; "
              "declare it '_Nullable'");
      return;
    }
    if (inPool(F)) {
      // Kept as a borrow: every store into it is of a block of the pool the
      // struct is in (SafeCOwnership.cpp, store).
      if (inUnion(F) || E->isFunctionPointerType() ||
          E->getPointeeType()->isPointerType())
        error(F->getLocation(), SafeCRule::PoolContents,
              "an '_In_pool' field points to data in its struct's pool: not "
              "a function, a pointer or a member of a union");
      return;
    }
    if (E->isFunctionPointerType() && !inUnion(F)) {
      if (!marks(pointedProto(E)))
        error(F->getLocation(), SafeCRule::FunctionType,
              "this function pointer's type has no rule: its "
              "parameters may not be pointers to pointers, "
              "function pointers, '...' or structs that own "
              "memory");
    } else if (inUnion(F))
      error(F->getLocation(), SafeCRule::UnionDeclaration,
            "a union holding pointers has no checked access; "
            "use one field per member");
    else if (pointerKind(T) == "static" && !staticOwns(E->getPointeeType()))
      return;
    else if (pointerKind(T) == "unchecked" &&
             !E->getPointeeType()->isPointerType())
      return;
    else if (!ownedAtEveryLevel(T))
      error(F->getLocation(), SafeCRule::OutlivesReferent,
            "'" + F->getNameAsString() +
                "' stores a borrow, which nothing can end when its owner does; "
                "annotate the struct '_View' if it only lives in locals and "
                "parameters, declare the field '_Owned' if it frees what it "
                "points to, '_Static' if it points to a literal or a global, "
                "or keep an index");
  }
  void global(const VarDecl *V) {
    if (V->hasInit())
      initializer(V->getInit(), unsafeVariable(V));
    if (safec::sharedGlobal(V))
      error(V->getLocation(), SafeCRule::SharedMutable,
            "'" + V->getNameAsString() +
                "' can be changed by any thread, so two threads could race on "
                "it; declare it '_Thread_local' (one per thread, the same as "
                "now in a program with one thread), '_Atomic', "
                "'_Guarded_by(lock)', 'const' if it never changes, or annotate it "
                "'__unsafe' if one thread sets it before the others start");
    // (Code that uses an '__unsafe' one is '__unsafe' too: SafeCOwnership.cpp,
    // GetGlobalOp.)
    if (!hasOwners(V->getType()) || isTable(V->getType()) ||
        isShareable(V->getType()) || unsafeVariable(V))
      return;
    bool Pointers = Ctx.getBaseElementType(V->getType())->isPointerType();
    error(V->getLocation(), SafeCRule::NoOwnershipRule,
          "'" + V->getNameAsString() +
              "' is shared by the whole program and holds a "
              "pointer" +
              (Pointers ? "; if it never changes put 'const' "
                          "after the '*', otherwise keep it"
                        : "; keep it") +
              " in a struct that main owns and pass that");
  }
  struct NoRule {
    SourceLocation Loc;
    SafeCRule Rule;
    StringRef Text;
  };
  /// The parts of this declaration's signature that no ownership rule covers.
  SmallVector<NoRule, 2> noRuleIn(const FunctionDecl *FD) const {
    SmallVector<NoRule, 2> Out;
    QualType R = FD->getReturnType();
    if (R->isPointerType() && R->getPointeeType()->isPointerType())
      Out.push_back({FD->getLocation(), SafeCRule::NoOwnershipRule,
                     "returns a pointer to a pointer, which has no rule; "
                     "return the inner pointer"});
    for (const ParmVarDecl *P : FD->parameters()) {
      QualType T = P->getType();
      if (T->isFunctionPointerType()) {
        if (!marks(pointedProto(T)))
          Out.push_back({P->getLocation(), SafeCRule::FunctionType,
                         "this function pointer's type has no rule: its "
                         "parameters may not be pointers to pointers, "
                         "function pointers, '...' or structs that own "
                         "memory"});
      } else if (T->isPointerType() && T->getPointeeType()->isPointerType() &&
                 !pointsToUnchecked(T) && !pointsToStatic(T) && !ownerOut(T) &&
                 !FD->isMain())
        Out.push_back({P->getLocation(), SafeCRule::NoOwnershipRule,
                       "a pointer to a pointer parameter has no rule; "
                       "pass the struct that holds the pointer"});
    }
    return Out;
  }
  /// An '__unsafe' function whose signature no rule covers, so no rule can
  /// check a call to it either.
  bool callNeedsUnsafe(const FunctionDecl *FD) const {
    return FD && mine(FD) && unsafeFunction(FD) &&
           llvm::all_of(FD->redecls(), [&](const FunctionDecl *D) {
             return !noRuleIn(D).empty();
           });
  }
  /// 'extern typeof(f) f;' (the kernel's EXPORT_SYMBOL), which promises what
  /// the declaration it names does, and has lost some of its marks.
  static bool restatesItself(const FunctionDecl *FD) {
    if (!FD->getPreviousDecl() || !FD->getTypeSourceInfo())
      return false;
    const auto *T = FD->getTypeSourceInfo()->getType()->getAs<TypeOfExprType>();
    const auto *E =
        T ? dyn_cast<DeclRefExpr>(T->getUnderlyingExpr()->IgnoreParens())
          : nullptr;
    return E && E->getDecl()->getCanonicalDecl() == FD->getCanonicalDecl();
  }
  void function(const FunctionDecl *FD) {
    if (restatesItself(FD))
      return;
    auto Bad = [&](SourceLocation L, SafeCRule Rule, const Twine &M) { error(L, Rule, M); };
    QualType R = FD->getReturnType();
    if (!unsafeFunction(FD))
      for (const NoRule &N : noRuleIn(FD))
        Bad(N.Loc, N.Rule, N.Text);
    // (A table of function pointers owns nothing.)
    if (R->isPointerType() && pointerKind(R) == "static" &&
        staticOwns(R->getPointeeType()))
      Bad(FD->getLocation(), SafeCRule::StaticOnly,
          "a '_Static' result points to nothing that owns memory");
    auto IsBorrow = [&](QualType T) {
      return view(T) || (T->isPointerType() && !T->isFunctionPointerType() &&
                         !isOwned(T) && pointerKind(T) != "unchecked" &&
                         pointerKind(T) != "static");
    };
    auto First = llvm::find_if(FD->parameters(), [&](const ParmVarDecl *P) {
      return IsBorrow(P->getType());
    });
    if (indirectView(R))
      Bad(FD->getLocation(), SafeCRule::ReturnedBorrow,
          "a pointer to a '_View' is not returned; return the "
          "'_View' itself");
    else if (const RecordDecl *V = view(R);
             V && (pointersIn(V) != 1 || First == FD->param_end()))
      Bad(FD->getLocation(), SafeCRule::ReturnedBorrow,
          "a '_View' is returned only if it has one pointer, which "
          "comes from the first parameter that is not '_Owned'");
    if (IsBorrow(R) && pointerKind(R) != "static" && First != FD->param_end()) {
      QualType T = (*First)->getType();
      const RecordDecl *V = view(T->isPointerType() ? T->getPointeeType() : T);
      if (V && pointersIn(V) != 1)
        Bad(FD->getLocation(), SafeCRule::ReturnedBorrow,
            "which pointer of the '_View' the result comes from "
            "cannot be told; pass that pointer");
    }
    if (!R->isPointerType() && hasOwners(R) && !view(R))
      Bad(FD->getLocation(), SafeCRule::CopiesOwner,
          "a struct that owns memory is returned by value, "
          "which copies its owners; fill one through a pointer");
    if (untilNextCall(FD) && FD->isThisDeclarationADefinition() && !trusted(FD))
      Bad(FD->getLocation(), SafeCRule::ReturnedBorrow,
          "'_Until_next_call' is for a library function whose body the "
          "compiler does not see; take it off a function with a body, whose "
          "result is '_Static', '_Owned' or a borrow of a parameter");
    if (inPoolResult(FD)) {
      if (!poolAllocator(FD))
        Bad(FD->getLocation(), SafeCRule::PoolLifetime,
            "an '_In_pool' result is a fresh block only from an allocator; "
            "declare the function '__attribute__((malloc))'");
      else if (!IsBorrow(R) || view(R))
        Bad(FD->getLocation(), SafeCRule::PoolLifetime,
            "an '_In_pool' result is a pointer that is not '_Owned', "
            "'_Static' or '_Unchecked': a borrow of the pool");
      else if (First == FD->param_end() || !(*First)->getType()->isPointerType())
        Bad(FD->getLocation(), SafeCRule::PoolLifetime,
            "an '_In_pool' allocator's first pointer parameter is the pool "
            "the block comes from");
      // '_In_pool_of(f)' with 'f' a pointer to such a struct reads 'f' as a
      // block (poolBlockParam), so a handle must never be one.
      else if (poolStruct((*First)->getType()->getPointeeType()))
        Bad((*First)->getLocation(), SafeCRule::PoolContents,
            "a pool handle is not a block of a pool, so its struct has no "
            "'_In_pool' fields; keep those in a struct allocated from the pool");
      // Its body could hand back a block it gave out before, and nothing
      // checks that it does not; only a trusted body makes the promise.
      else if (FD->isThisDeclarationADefinition() && !trusted(FD))
        Bad(FD->getLocation(), SafeCRule::PoolLifetime,
            "nothing checks that a pool allocator returns a new block; annotate "
            "it '__unsafe', or declare it without a body");
    } else if (annotated(FD, "safec_zeroed")) {
      Bad(FD->getLocation(), SafeCRule::PoolLifetime,
          "'_Zeroed' is said of an '_In_pool' allocator's result");
    }
    // '_In_pool_of(p)' on a parameter or the result: a pointer to data in the
    // pool of parameter 'p', a borrowed handle. A borrow never ends a block
    // (only the owner destroys or resets), so the caller's blocks live on.
    for (int I = -1; I < int(FD->getNumParams()); ++I) {
      QualType T = I < 0 ? R : FD->getParamDecl(I)->getType();
      SourceLocation L = I < 0 ? FD->getLocation() : FD->getParamDecl(I)->getLocation();
      int K = poolParamOf(FD, I);
      if (K == -1)
        continue;
      QualType PT = K >= 0 ? FD->getParamDecl(K)->getType() : QualType();
      // '_In_pool_of(t)' with 't' itself '_In_pool_of': a block of the pool
      // 't' is in. The chain must end at a parameter with no tag.
      bool Chain = K >= 0 && K != I && poolParamOf(FD, K) != -1;
      if (K < 0 || K == I)
        Bad(L, SafeCRule::PoolLifetime,
            "'_In_pool_of(p)' must name another parameter of this function, "
            "the pool the pointer lives in, as in 'struct pool *p, struct "
            "node *_In_pool_of(p) n'");
      else if (Chain && poolRootOf(FD, I) == -3)
        Bad(L, SafeCRule::PoolLifetime,
            "these '_In_pool_of' tags name each other in a cycle, so no "
            "parameter says which pool they are in; end the chain at the "
            "pool handle or at a block with no tag, as in 'struct file *f, "
            "struct buf *_In_pool_of(f) b'");
      else if (!Chain && (!PT->isPointerType() || PT->isFunctionPointerType() ||
                          !pointerKind(PT).empty() || PT->getPointeeType()->isPointerType()))
        Bad(L, SafeCRule::PoolLifetime,
            "'_In_pool_of(p)' needs 'p' to be a plain borrowed pool pointer, "
            "not '_Owned', '_Resets_pool', '_Static' or '_Unchecked', so the "
            "function cannot free the pool its blocks live in");
      else if (!T->isPointerType() || T->isFunctionPointerType() ||
               T->getPointeeType()->isPointerType() || view(T->getPointeeType()))
        Bad(L, SafeCRule::PoolLifetime,
            "'_In_pool_of(p)' goes on a pointer to a block of the pool, as in "
            "'struct node *_In_pool_of(p) n'");
    }
    // Callers read any declaration, and the body is checked by its own.
    if (const FunctionDecl *Prev = FD->getPreviousDecl())
      for (int I = -1; I < int(FD->getNumParams()); ++I)
        if (poolParamOf(FD, I) != poolParamOf(Prev, I)) {
          Bad(FD->getLocation(), SafeCRule::PoolLifetime,
              "this declaration of '" + FD->getNameAsString() +
                  "' disagrees with an earlier one about "
                  "'_In_pool_of'; every declaration must tag "
                  "the same parameters with the same pool");
          break;
        }
    for (const ParmVarDecl *P : FD->parameters()) {
      QualType T = P->getType();
      if (sends(P)) {
        if (!T->isPointerType() || !isOwned(T))
          Bad(P->getLocation(), SafeCRule::SentBorrow,
              "a '_Send' parameter is an '_Owned' pointer: "
              "what it points to moves to the other thread");
        else if (const FieldDecl *F = borrowIn(T->getPointeeType()))
          Bad(P->getLocation(), SafeCRule::SentBorrow,
              "a '_Send' value goes to another thread, so everything it points "
              "to must be its own; field '" +
                  F->getNameAsString() +
                  "' is a borrow, which this thread could free while the other "
                  "uses it; make it '_Owned' (or '_Static' for constant data)");
      }
      // The checker does not yet prove a body leaves '*p' null, so only a
      // declaration (a library's contract) or an '__unsafe' function says it.
      if (ownerOut(T) && pointerKind(T) == "empties" && FD->hasBody() &&
          !trusted(FD))
        Bad(P->getLocation(), SafeCRule::OwnerOutArgument,
            "an '_Empties' owner out parameter is not checked in a "
            "function body; annotate the function '__unsafe', or free '*" +
                P->getName() + "' and set it to NULL in the caller");
      if (T->isFunctionPointerType() ||
          (T->isPointerType() && T->getPointeeType()->isPointerType()))
        continue; // noRuleIn
      if (T->isPointerType() && pointerKind(T) == "static" &&
               staticOwns(T->getPointeeType()))
        Bad(P->getLocation(), SafeCRule::StaticOnly,
            "a '_Static' parameter points to nothing that owns "
            "memory");
      else if (changesView(T)) {
        unsigned Changed =
            llvm::count_if(FD->parameters(), [&](const ParmVarDecl *Q) {
              return changesView(Q->getType());
            });
        // (With several pointers, only its numbers change.)
        if (pointersIn(view(T->getPointeeType())) == 1 &&
            (Changed > 1 ||
             (!isOwned(R) && (R->isPointerType() || hasOwners(R)))))
          Bad(P->getLocation(), SafeCRule::ViewUse,
              "a function that changes a '_View' changes one, and "
              "returns a number, an owner or nothing");
        else if (T->getNullability() == NullabilityKind::Nullable)
          Bad(P->getLocation(), SafeCRule::ViewUse,
              "a '_View' that is changed is always there; remove "
              "'_Nullable'");
      } else if (indirectView(T) && !constViewPointer(T))
        Bad(P->getLocation(), SafeCRule::ViewUse, "a '_View' is passed by value or as a pointer");
      else if (!T->isPointerType() && hasOwners(T) && !view(T))
        Bad(P->getLocation(), SafeCRule::CopiesOwner,
            "a struct that owns memory is passed by value, "
            "which copies its owners; pass a pointer");
    }
    // A contract for a library function: the program redeclares one its
    // system header leaves unannotated (and the compiler has no table entry
    // for) with the annotations it lacks. That declaration is then the one
    // calls are checked against, as for any function the program declares.
    if (const FunctionDecl *Prev = FD->getPreviousDecl(); Prev && addsContract(FD, Prev))
      return;
    if (const FunctionDecl *Prev = FD->getPreviousDecl())
      if (safec::pointerMark(Prev->getReturnType()) != safec::pointerMark(R))
        Bad(FD->getLocation(), SafeCRule::FunctionType,
            "an earlier declaration annotates the result differently");
    if (const FunctionDecl *Prev = FD->getPreviousDecl())
      for (unsigned I = 0; I < FD->getNumParams() && I < Prev->getNumParams();
           ++I)
        if (safec::pointerMark(FD->getParamDecl(I)->getType()) !=
            safec::pointerMark(Prev->getParamDecl(I)->getType()))
          Bad(FD->getParamDecl(I)->getLocation(), SafeCRule::FunctionType,
              "an earlier declaration annotates this parameter differently");
  }

  /// Whether the compiler's own table gives library function N a contract.
  bool (*BuiltInContract)(StringRef N) = nullptr;
  bool addsContract(const FunctionDecl *FD, const FunctionDecl *Prev) const {
    if (!mine(FD) || !Ctx.getSourceManager().isInSystemHeader(Prev->getLocation()) ||
        !restated(FD))
      return false;
    if (BuiltInContract && BuiltInContract(FD->getName()))
      return false;
    for (const FunctionDecl *D = Prev; D; D = D->getPreviousDecl()) {
      if (mine(D) || !pointerKind(D->getReturnType()).empty() ||
          D->hasAttr<OwnershipAttr>() || inPool(D->getReturnType()) ||
          annotated(D, "safec_in_pool"))
        return false;
      // A plain 'malloc' only says the block is fresh; it does not say who
      // frees it, so there is no contract here to contradict.
      if (llvm::any_of(D->specific_attrs<RestrictAttr>(),
                       [](const RestrictAttr *A) { return A->getDeallocator(); }))
        return false;
      for (const ParmVarDecl *P : D->parameters())
        if (!pointerKind(P->getType()).empty())
          return false;
    }
    return true;
  }

  /// T points to a struct a library's header defines or names.
  bool isLibraryRecord(QualType T) const {
    if (T.isNull())
      return false;
    T = Ctx.getBaseElementType(T);
    const RecordDecl *RD = T->isPointerType() ? T->getPointeeType()->getAsRecordDecl() : nullptr;
    return RD && !mine(RD);
  }

  /// The declaration that gives library function F its contract, if the
  /// program or a types file added one.
  const FunctionDecl *addedContract(const FunctionDecl *F) const {
    if (F)
      for (const FunctionDecl *D : F->redecls())
        if (const FunctionDecl *Prev = D->getPreviousDecl();
            Prev && addsContract(D, Prev))
          return D;
    return nullptr;
  }

  /// The variables of a body, each with the block it lives in.
  using LocalScopes = llvm::DenseMap<const VarDecl *, std::string>;

  /// The blocks of the body last walked that hold a statement expression.
  SmallVector<std::pair<const StmtExpr *, std::string>, 4> StmtExprs;

  /// Checks a body, and lists its variables with the blocks they live in.
  LocalScopes body(const FunctionDecl *FD) {
    struct Walk : RecursiveASTVisitor<Walk> {
      FileRules &R;
      LocalScopes Locals;
      std::string Scope = "/";
      unsigned Next = 0;
      unsigned Unsafe = 0; // '__unsafe { }' statements around this one
      explicit Walk(FileRules &R) : R(R) {}
      bool TraverseAttributedStmt(AttributedStmt *St) {
        bool In = llvm::any_of(St->getAttrs(), [](const Attr *A) {
          const auto *Sup = dyn_cast<SuppressAttr>(A);
          return Sup &&
                 llvm::is_contained(Sup->diagnosticIdentifiers(), "safe-c");
        });
        Unsafe += In;
        bool Ok = RecursiveASTVisitor::TraverseAttributedStmt(St);
        Unsafe -= In;
        return Ok;
      }
      bool TraverseStmt(Stmt *St) {
        if (const auto *SE = dyn_cast_or_null<StmtExpr>(St))
          R.StmtExprs.push_back({SE, Scope});
        if (!St || !isa<CompoundStmt, ForStmt, IfStmt, WhileStmt, SwitchStmt,
                        DoStmt, StmtExpr>(St))
          return RecursiveASTVisitor::TraverseStmt(St);
        size_t Size = Scope.size();
        Scope += std::to_string(++Next) + "/";
        bool Ok = RecursiveASTVisitor::TraverseStmt(St);
        Scope.resize(Size);
        return Ok;
      }
      bool VisitVarDecl(VarDecl *V) {
        if (isa<ParmVarDecl>(V))
          return true;
        Locals[V] = Scope;
        QualType T = V->getType(), E = R.Ctx.getBaseElementType(T);
        if (V->hasInit() &&
            (V->hasGlobalStorage() || T->isRecordType() || T->isArrayType()))
          R.initializer(V->getInit(), unsafeVariable(V));
        if (V->hasGlobalStorage() && (R.isTable(T) || R.isShareable(T)))
          return true;
        if (V->isStaticLocal() && R.hasOwners(T))
          R.error(V->getLocation(), SafeCRule::NoOwnershipRule,
                  "a static local holding a pointer has no rule; "
                  "pass it as a parameter");
        if (E->isFunctionPointerType() &&
            (T->isArrayType() || !R.marks(pointedProto(E))))
          R.error(V->getLocation(), SafeCRule::FunctionType,
                  "this function pointer's type has no rule; "
                  "call the function by name");
        if (R.indirectView(T))
          R.error(V->getLocation(), SafeCRule::ViewUse,
                  "a '_View' is not kept in an array or behind a "
                  "pointer; use the variable itself");
        if (V->hasAttr<CleanupAttr>())
          R.error(V->getLocation(), SafeCRule::NoOwnershipRule,
                  "'cleanup' has no ownership rule; free it "
                  "by name");
        bool Nested =
            E->isPointerType() &&
            (T->isArrayType() || E->getPointeeType()->isPointerType());
        // A local table of string literals is the common case (usability
        // round 2026-11-30): say the spelling that is accepted.
        if (Nested && !ownedAtEveryLevel(T))
          R.error(V->getLocation(), SafeCRule::OutlivesReferent,
                  T->isArrayType() ? "this array holds pointers that are not owners, which "
                                     "nothing can end when their owner does; a table that "
                                     "never changes (string literals, functions) is "
                                     "'static const char *const names[] = {...}'"
                                   : "this holds pointers that are not owners, which "
                                     "nothing can end when their owner does");
        return true;
      }
      bool VisitCompoundLiteralExpr(CompoundLiteralExpr *E) {
        R.initializer(E->getInitializer(), /*Unsafe=*/false);
        return true;
      }
      bool VisitCallExpr(CallExpr *C) {
        const FunctionDecl *F = C->getDirectCallee();
        if (F && (F->getBuiltinID() == Builtin::BI__builtin_unreachable ||
                  F->getBuiltinID() == Builtin::BI__builtin_assume))
          R.error(C->getExprLoc(), SafeCRule::TrustedPromise,
                  "this is believed, not checked; call 'abort()' "
                  "where the program must not get to");
        return true;
      }
      bool VisitCStyleCastExpr(CStyleCastExpr *C) {
        // Bounds checks contain casts the compiler made up, with no '(' of
        // their own.
        SourceLocation L =
            R.Ctx.getSourceManager().getSpellingLoc(C->getBeginLoc());
        bool Invalid = false;
        const char *P = R.Ctx.getSourceManager().getCharacterData(L, &Invalid);
        // '(char *)malloc(n)' says nothing new.
        const Expr *From = C->getSubExpr()->IgnoreParenImpCasts();
        if (From->getType()->isVoidPointerType() && isa<CallExpr>(From))
          return true;
        // A checked callback turning its 'void *user' back into its type.
        if (const auto *D = dyn_cast<DeclRefExpr>(From);
            D && safec::checkedCallbackUser(dyn_cast<ParmVarDecl>(D->getDecl())))
          return true;
        // Between numbers, nothing is owned (bounds and alignment are checked
        // elsewhere).
        QualType Bytes = From->getType()->isArrayType()
                             ? R.Ctx.getBaseElementType(From->getType())
                             : From->getType()->getPointeeType();
        if (!Bytes.isNull() && Bytes->isArithmeticType() &&
            C->getType()->isPointerType() &&
            (C->getType()->getPointeeType()->isArithmeticType() ||
             C->getType()->isVoidPointerType()))
          return true;
        // Bytes seen as a struct any bytes are a value of, or the reverse.
        // Ownership of the result is checked on ClangIR, and -fbounds-safety
        // checks there are 'sizeof' bytes where the cast is made.
        if (R.bytesView(From->getType(), C->getType()))
          return true;
        // A made-up cast covers exactly its operand, so when the operand is
        // parenthesized it also starts at a '('; a written cast starts before it.
        bool Written =
            !Invalid && *P == '(' &&
            R.Ctx.getSourceManager().getSpellingLoc(
                C->getSubExpr()->getBeginLoc()) != L;
        if (C->getType()->isPointerType() && Written &&
            !C->getSubExpr()->isNullPointerConstant(
                R.Ctx, Expr::NPC_ValueDependentIsNotNull)) {
          // The block vouches for the type. What the result points into is
          // still followed (FunctionCheck::cast).
          if (Unsafe) {
            R.S.noteSafeCUnsafeRegionUsed(C->getExprLoc());
            return true;
          }
          R.error(C->getExprLoc(), SafeCRule::PointerCast,
                  "a pointer cast has no ownership rule; declare "
                  "the pointer with the type it has, or cast in an "
                  "'__unsafe { }' block");
        }
        return true;
      }
    } W(*this);
    StmtExprs.clear();
    W.TraverseStmt(FD->getBody());
    return std::move(W.Locals);
  }
};

} // namespace clang::safec_ownership

#endif
