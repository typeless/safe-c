//===- SafeCOwnership.cpp - ownership rules of Safe C, checked on CIR -----===//
//
// The rules and their Lean model: safe-c-notes/core-subset.md and
// safe-c-lean/SafeC/Core*.lean. In short: an owner ('_Owned') is moved by use;
// any other pointer is a borrow with a parent, held only in locals and
// parameters; changing what something owns kills every other borrow with the
// same root except its own ancestors. An operation, call or declaration with no
// rule is an error.
//
// CIR is the subject because it has one 'store' where C has a dozen ways to
// write one. It is made without bounds checks, for this analysis only.
//
//===----------------------------------------------------------------------===//

#include "clang/CIR/FrontendAction/SafeCOwnership.h"
#include "SafeCOwnershipRules.h"
#include "mlir/IR/Dominance.h"
#include "mlir/Pass/PassManager.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/SafeCTypes.h"
#include "clang/CIR/CIRGenerator.h"
#include "clang/CIR/Dialect/IR/CIRDialect.h"
#include "clang/CIR/Dialect/Passes.h"
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Frontend/FrontendAction.h"
#include "clang/Frontend/MultiplexConsumer.h"
#include "clang/Sema/Sema.h"
#include "clang/Sema/SemaConsumer.h"
#include "llvm/ADT/MapVector.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/ADT/StringSwitch.h"
#include <map>

using namespace clang;

using namespace clang::safec_ownership;

namespace {

//===----------------------------------------------------------------------===//
// Library contracts (the Lib kinds are in SafeCOwnershipRules.h)
//===----------------------------------------------------------------------===//

// The function that frees what a library function in the table returns, for
// libraries whose headers do not say (Apple's do not).
StringRef tableCloser(StringRef N) {
  return llvm::StringSwitch<StringRef>(libName(N))
      .Cases({"malloc", "calloc", "realloc", "strdup", "strndup", "realpath"}, "free")
      .Cases({"fopen", "fdopen", "tmpfile"}, "fclose")
      .Case("popen", "pclose")
      .Case("opendir", "closedir")
      .Default("");
}

/// The name written in C: macOS renames some symbols ("\01_open$NOCANCEL"),
/// and glibc others by C standard ("__isoc99_sscanf", "__isoc23_strtol").
StringRef cName(StringRef N) {
  if (N.consume_front("\01"))
    N.consume_front("_");
  if (!N.consume_front("__isoc99_"))
    N.consume_front("__isoc23_");
  return N.split('$').first;
}

//===----------------------------------------------------------------------===//
// Abstract state
//===----------------------------------------------------------------------===//

using Value = mlir::Value;

// What made an owner, and the only functions that may free it.
struct Maker {
  std::string Name;
  SmallVector<std::string, 2> Closers;
};

struct Node {
  enum Kind { Own, Dead, Static, Borrow } K = Dead;
  const Maker *Made = nullptr; // Own: null when not known
  Value Parent;          // Borrow
  bool Capable = false;  // Borrow: may change what the object owns
  std::string Why;       // Dead: what ended it
  // Borrow: exactly this field of what Parent means now. Dropped whenever the
  // node is hung from something else ('n = n->next' makes a field of the old n a
  // part of what n came from, and no one field of that).
  int Field = -1;
  mlir::Type Record;
  bool Same = false; // Borrow: the very pointer Parent is now. Dropped likewise.
  // Own: known to be null on this path, so it holds nothing. Dead: on another
  // path it was not freed, which a return reports.
  bool Null = false, Leaky = false;
  // Own: an owner variable x after 'f(&x)'; Borrow: an owner out parameter p
  // after 'f(p)'. What x (or '*p') holds may be null, and the program has not
  // tested it since: the nullability analysis keeps what it knew before the
  // call (calls do not end its narrowing), so this is what stops '*x'.
  bool Untested = false;
  std::string UntestedBy; // the call, for the error only
  // For the notes on a "used after" error only. Not part of sameAs: they must
  // never change the fixpoint or a verdict. Like Why, they follow whichever
  // path's story a join kept.
  struct Story {
    mlir::LocationAttr SetAt; // where the borrow was made
    mlir::LocationAttr EndAt; // Dead: the operation that ended it
    Value From;               // Dead: the root it borrowed from when it ended
    std::string Note;         // Dead: what EndAt did, as a note there
    std::string After;        // Dead by a change: "the call", to take it again after
  } Tell;
  bool sameAs(const Node &O) const {
    return K == O.K && Parent == O.Parent && Field == O.Field &&
           Record == O.Record && Same == O.Same && Null == O.Null &&
           Leaky == O.Leaky && Made == O.Made;
  }
  void hang(Value From) {
    Parent = From;
    Field = -1;
    Record = {};
    Same = false;
  }
};

/// Which owning fields of a struct are known to hold nothing: of a struct
/// variable, or of what a pointer variable points to. A path is the member
/// indexes from the struct to the field, through structs it embeds.
struct Fields {
  using Path = SmallVector<unsigned, 4>;
  bool AllEmpty = false;
  SmallVector<std::pair<Path, bool>, 4> Over; // a path, and whether it is empty
  bool empty(ArrayRef<unsigned> P) const {
    for (const auto &O : Over)
      if (ArrayRef<unsigned>(O.first) == P)
        return O.second;
    return AllEmpty;
  }
  void set(ArrayRef<unsigned> P, bool E) {
    llvm::erase_if(Over, [&](const auto &O) { return ArrayRef<unsigned>(O.first) == P; });
    if (E != AllEmpty)
      Over.push_back({Path(P.begin(), P.end()), E});
  }
  bool operator==(const Fields &O) const {
    if (AllEmpty != O.AllEmpty || Over.size() != O.Over.size())
      return false;
    for (const auto &X : Over)
      if (O.empty(X.first) != X.second)
        return false;
    return true;
  }
  /// What both paths agree is empty.
  static Fields join(const Fields &A, const Fields &B) {
    Fields J;
    J.AllEmpty = A.AllEmpty && B.AllEmpty;
    for (const auto *F : {&A, &B})
      for (const auto &O : F->Over)
        J.set(O.first, A.empty(O.first) && B.empty(O.first));
    return J;
  }
};

struct State {
  llvm::MapVector<Value, Node> N;
  // Absent: the variable is not declared on this path. Fields() with nothing
  // empty: nothing known.
  llvm::DenseMap<Value, Fields> F;
  // The global locks held on this path (canonical declarations, in source
  // order so that equal sets compare equal). Every path into a block must
  // hold the same ones: the lock set is not joined, a difference is an error.
  SmallVector<const VarDecl *, 2> Held;
};

/// What an SSA value is, the same on every path.
struct Val {
  // Raw: an '_Unchecked' pointer, which is compared and copied but not followed.
  enum Kind { Pointer, Address, Local, Null, Owner, OwnerOf, Static, Function, Raw,
              View, ViewAt } K; // a '_View' struct by value, and
              // behind a parameter that may change it
  Value Of; // Pointer, Address: the node; Local, OwnerOf: the variable
  bool Zeroed = false, Typed = false; // Owner
  bool Table = false; // Static: inside a constant table of static pointers
  // Static: a '_Thread_local' variable's address. Valid in this thread, but
  // gone when it ends, so it is not '_Static' (found by review 2026-11-29: a
  // thread kept '&tls' of a thread that had ended).
  bool ThreadLocal = false;
  bool Took = false;  // Owner: moved out by '_Take'; dropped unused, it is let go
};

struct Rejected {
  mlir::Location Loc;
  std::string Message;
  SmallVector<mlir::Location, 2> Around = {};
  // Notes after the error; a null location means at the error.
  SmallVector<std::pair<mlir::LocationAttr, std::string>, 3> Notes = {};
};

SourceLocation sourceOf(ASTContext &Ctx, mlir::Location L,
                        const FunctionDecl *In);

//===----------------------------------------------------------------------===//
// One function
//===----------------------------------------------------------------------===//

class FunctionCheck {
  FileRules &R;
  cir::CIRGenerator &Gen;
  cir::FuncOp Fn;
  const FunctionDecl *FD;
  llvm::StringMap<SmallVector<FileRules::Local, 1>> Locals;
  llvm::StringMap<const RecordDecl *> &Records;
  // The '__unsafe { }' statements of the body, where an '_Unchecked' pointer
  // may be followed (ownership is still checked there).
  SmallVector<SourceRange, 2> UnsafeBlocks;

  llvm::DenseMap<Value, Val> Vals;
  struct Var {
    const VarDecl *VD = nullptr; // null for the return slot
    std::string Scope, Name;
    bool Pointer = false, Owned = false, Capable = true;
    const RecordDecl *View = nullptr;
    bool UncheckedResult = false;
    // A view the program has no name for: its blocks are checked where it is
    // copied to one that has.
    bool Temporary = false;
  };
  llvm::DenseMap<Value, Var> Vars;
  llvm::DenseMap<Value, std::string> Globals;
  llvm::DenseSet<Value> Temporaries;
  std::map<std::string, Maker> Makers; // what Node::Made points to, one per name so the state converges
  llvm::DenseMap<mlir::Block *, State> In;
  SmallVector<mlir::Block *, 16> Work;
  int FirstBorrow = -1;
  // The variable each pointer of a view is, named by the first access to it.
  std::map<std::pair<void *, const FieldDecl *>, Value> ViewFields;

  // Locks. Off in a function marked 'no_thread_safety_analysis' (only the
  // '__unsafe' lock and unlock of thread.h may be): its body is what
  // acquiring and releasing mean. ExitHeld: the locks held at every return.
  bool LocksOff = false;
  SmallVector<const VarDecl *, 2> ExitHeld;
  // '_Requires' locks the function does not give back: held for the whole
  // call, since its caller may have passed it pointers to their data.
  SmallVector<const VarDecl *, 2> KeptHeld;

  // The block being run.
  State *S = nullptr;
  mlir::Operation *Cur = nullptr;
  SmallVector<Value, 2> Used;


public:
  FunctionCheck(FileRules &R, cir::CIRGenerator &Gen, cir::FuncOp Fn,
                const FunctionDecl *FD,
                llvm::StringMap<const RecordDecl *> &Records)
      : R(R), Gen(Gen), Fn(Fn), FD(FD), Records(Records) {}
  std::optional<Rejected> run();

private:
  std::optional<Rejected> Failure;
  bool Failed() const { return Failure.has_value(); }
  void fail(const Twine &M) {
    if (Failure)
      return;
    Failure = Rejected{Cur ? Cur->getLoc() : Fn.getLoc(), M.str()};
    if (!Cur)
      return;
    // A member access is where its field is declared: look around it.
    for (Value V : Cur->getResults())
      for (mlir::Operation *U : V.getUsers())
        Failure->Around.push_back(U->getLoc());
    for (Value V : Cur->getOperands())
      if (mlir::Operation *D = V.getDefiningOp())
        Failure->Around.push_back(D->getLoc());
  }

  static mlir::Type pointee(mlir::Type T) {
    return mlir::cast<cir::PointerType>(T).getPointee();
  }
  static bool isPtr(mlir::Type T) { return mlir::isa<cir::PointerType>(T); }
  bool ownersIn(mlir::Type T) const {
    if (isPtr(T))
      return true;
    if (auto A = mlir::dyn_cast<cir::ArrayType>(T))
      return ownersIn(A.getElementType());
    if (auto RT = mlir::dyn_cast<cir::RecordType>(T)) {
      auto It = RT.getName() ? Records.find(RT.getName().getValue()) : Records.end();
      if (It == Records.end())
        return true;
      const RecordDecl *RD = It->second;
      return R.hasOwners(R.Ctx.getCanonicalTagType(RD));
    }
    return false;
  }
  /// A library struct a types file restated with its fields annotated
  /// (mergeSafeCTypesRecord).
  bool typesRecord(mlir::Type T) const {
    auto RT = mlir::dyn_cast<cir::RecordType>(T);
    if (!RT || !RT.getName())
      return false;
    auto It = Records.find(RT.getName().getValue());
    if (It == Records.end())
      return false;
    for (const auto *A : It->second->specific_attrs<AnnotateAttr>())
      if (A->getAnnotation() == "safec_types")
        return true;
    return false;
  }
  bool libraryRecord(mlir::Type T) const {
    auto RT = mlir::dyn_cast<cir::RecordType>(T);
    if (!RT || !RT.getName())
      return false;
    auto It = Records.find(RT.getName().getValue());
    return It != Records.end() && !R.mine(It->second);
  }

  std::string lineOf(mlir::Operation *Op) const {
    std::string Out;
    Op->getLoc()->walk([&](mlir::Location L) {
      if (auto F = mlir::dyn_cast<mlir::FileLineColLoc>(L)) {
        Out = " on line " + std::to_string(F.getLine());
        return mlir::WalkResult::interrupt();
      }
      return mlir::WalkResult::advance();
    });
    return Out;
  }
  std::string here() const { return lineOf(Cur); }
  /// Sema made this local an owner from its initializer (SemaDecl.cpp,
  /// isSafeCFreshOwner): say so, since the reader never wrote '_Owned'.
  std::string inferredOwner(Value V) const {
    auto It = Vars.find(V);
    const VarDecl *VD = It == Vars.end() ? nullptr : It->second.VD;
    if (!VD || !VD->getTypeSourceInfo() || !isOwned(VD->getType()) ||
        isOwned(VD->getTypeSourceInfo()->getType()))
      return "";
    return " (" + nameOf(V) + " is an owner because its initializer returns one)";
  }
  std::string nameOf(Value V) const {
    auto It = Vars.find(V);
    return It == Vars.end() || It->second.Name.empty() ? std::string("this pointer")
                                                        : "'" + It->second.Name + "'";
  }

  Node *node(Value V) {
    auto It = S->N.find(V);
    return It == S->N.end() ? nullptr : &It->second;
  }
  static const Node *node(const State &St, Value V) {
    auto It = St.N.find(V);
    return It == St.N.end() ? nullptr : &It->second;
  }
  static bool isAncestor(const State &St, Value A, Value Of) {
    for (unsigned I = 0; Of && I < 1000; ++I) {
      if (Of == A)
        return true;
      const Node *N = node(St, Of);
      Of = N ? N->Parent : Value();
    }
    return false;
  }
  static SmallVector<Value, 8> ancestors(const State &St, Value V) {
    SmallVector<Value, 8> Out;
    const Node *N = node(St, V);
    for (Value P = N ? N->Parent : Value(); P && Out.size() < 1000;) {
      Out.push_back(P);
      N = node(St, P);
      P = N ? N->Parent : Value();
    }
    return Out;
  }
  static Value rootOf(const State &St, Value V) {
    SmallVector<Value, 8> A = ancestors(St, V);
    return A.empty() ? V : A.back();
  }

  /// What the program calls the pointer V.
  std::string written(Value V, unsigned Depth = 0) {
    auto It = Vars.find(V);
    if (It != Vars.end() && !It->second.Name.empty())
      return It->second.Name;
    mlir::Operation *Op = V.getDefiningOp();
    if (!Op || Depth > 8)
      return "";
    if (auto L = mlir::dyn_cast<cir::LoadOp>(Op)) {
      if (auto M = L.getAddr().getDefiningOp<cir::GetMemberOp>();
          M && !Vars.count(L.getAddr())) {
        std::string B = written(M.getAddr(), Depth + 1);
        bool Dot = M.getAddr().getDefiningOp<cir::AllocaOp>();
        return B.empty() ? "" : B + (Dot ? "." : "->") + M.getName().str();
      }
      return written(L.getAddr(), Depth + 1);
    }
    if (mlir::isa<cir::CastOp, cir::PtrStrideOp>(Op))
      return written(Op->getOperand(0), Depth + 1);
    return "";
  }
  std::string ended(Value V, StringRef What, StringRef Why) {
    std::string Name = written(V);
    StringRef Is = llvm::StringSwitch<StringRef>(What)
                       .Case("use", "used")
                       .Case("write", "written through")
                       .Case("test", "tested")
                       .Case("copy", "copied")
                       .Case("change", "changed")
                       .Case("the result", "used")
                       .Default(What);
    bool Verb = false;
    for (StringRef W : {"freed", "closed", "moved", "stored", "passed", "returned", "copied"})
      Verb |= Why.starts_with(W);
    return (Name.empty() ? "this pointer" : "'" + Name + "'") + " is " + Is.str() +
           " after " + (Verb ? "it was " : "") + Why.str();
  }
  Node *live(Value V, const Twine &What) {
    Node *N = node(V);
    if (!N)
      fail(nameOf(V) + " may be unset here");
    else if (N->K == Node::Dead) {
      bool First = !Failure;
      fail(ended(V, What.str(), N->Why.empty() ? StringRef("it ended") : StringRef(N->Why)));
      if (First)
        explain(V, N->Tell);
    } else
      return N;
    return nullptr;
  }
  /// Notes for a use of the dead V: where it came from, what ended it, and
  /// what to write instead. A note whose place or names are not known is left
  /// out.
  void explain(Value V, const Node::Story &T) {
    std::string Name = written(V);
    Name = Name.empty() ? "this pointer" : "'" + Name + "'";
    std::string From = T.From ? rootName(T.From) : "";
    auto &Notes = Failure->Notes;
    if (T.SetAt)
      Notes.push_back({T.SetAt, From.empty() ? Name + " is set here"
                                             : Name + " points into what '" + From +
                                                   "' owns from here"});
    if (T.EndAt && !T.Note.empty())
      Notes.push_back({T.EndAt, T.After.empty() ? T.Note
                                                : T.Note + ", which can move or free what " +
                                                      Name + " points to"});
    if (T.EndAt && !T.After.empty() && !From.empty())
      Notes.push_back({mlir::LocationAttr(),
                       "get " + Name + " again from '" + From + "' after " + T.After});
  }
  /// Note: what the operation that ends V does, as a note there. After: set
  /// when it ends V by changing what V's root owns.
  void kill(Value V, const Twine &Why, StringRef Note = "", StringRef After = "",
            Value From = Value()) {
    Node *N = node(V);
    if (!N || N->K == Node::Static)
      return;
    Node::Story T;
    if (N->K == Node::Borrow) {
      T.SetAt = N->Tell.SetAt;
      T.From = From;
    }
    if (Cur)
      T.EndAt = Cur->getLoc();
    T.Note = Note.str();
    T.After = After.str();
    *N = Node();
    N->Why = Why.str();
    N->Tell = std::move(T);
  }
  template <class Pred>
  void killIf(Pred P, const Twine &Why, StringRef Note = "", StringRef After = "") {
    SmallVector<Value, 8> Out;
    for (auto &KV : S->N)
      if (KV.second.K == Node::Borrow && P(KV.first))
        Out.push_back(KV.first);
    // What hangs off one that ends ends too: cut off from its root, nothing
    // could end it later.
    llvm::DenseSet<Value> Ended(Out.begin(), Out.end());
    for (auto &KV : S->N)
      if (KV.second.K == Node::Borrow && !Ended.contains(KV.first))
        for (Value A : ancestors(*S, KV.first))
          if (Ended.contains(A)) {
            Out.push_back(KV.first);
            break;
          }
    // (Roots before any is killed: a killed node has no parent.)
    SmallVector<Value, 8> Roots;
    for (Value V : Out)
      Roots.push_back(rootOf(*S, V));
    for (auto [V, Root] : llvm::zip(Out, Roots))
      kill(V, Why, Note, After, Root);
  }
  /// X and V are in different fields of one struct, whose owners are separate
  /// trees: what V's owns may change without ending X.
  bool disjoint(Value X, Value V) const {
    auto Path = [&](Value Q) {
      SmallVector<Value, 8> Out = {Q};
      Out.append(ancestors(*S, Q));
      llvm::erase_if(Out, [&](Value P) {
        const Node *N = node(*S, P);
        return N && N->K == Node::Borrow && N->Same;
      });
      return Out;
    };
    SmallVector<Value, 8> A = Path(X), B = Path(V);
    for (unsigned I = 0; I < A.size(); ++I) {
      auto It = llvm::find(B, A[I]);
      if (It == B.end())
        continue;
      if (I == 0 || It == B.begin())
        return false;
      const Node *M = node(*S, A[I - 1]), *N = node(*S, *std::prev(It));
      return M && N && M->Field >= 0 && N->Field >= 0 && M->Field != N->Field &&
             M->Record == N->Record;
    }
    return false;
  }
  /// Res is the address of a field of the struct Of points to.
  void markField(Value Res, mlir::Operation *Op) {
    auto M = mlir::dyn_cast<cir::GetMemberOp>(Op);
    Node *N = node(Res);
    if (!M || !N || N->K != Node::Borrow)
      return;
    auto RT = mlir::dyn_cast<cir::RecordType>(pointee(M.getAddr().getType()));
    if (!RT || RT.isUnion())
      return;
    N->Field = M.getIndex();
    N->Record = RT;
  }
  const RecordDecl *recordOf(mlir::Type T) const {
    auto RT = mlir::dyn_cast<cir::RecordType>(T);
    auto It = RT && RT.getName() ? Records.find(RT.getName().getValue()) : Records.end();
    return It == Records.end() ? nullptr : It->second;
  }
  /// The owning pointer fields of a struct, by path, through the structs it
  /// embeds. (Not arrays of owners: their elements are not followed.)
  void leaves(const RecordDecl *RD, Fields::Path &At,
              SmallVectorImpl<Fields::Path> &Out) const {
    if (!RD || RD->isUnion() || !R.mine(RD) || At.size() > 8)
      return;
    unsigned I = 0;
    for (const FieldDecl *F : RD->fields()) {
      QualType T = F->getType();
      At.push_back(I++);
      if (T->isPointerType() && pointerKind(T) == "owned")
        Out.push_back(At);
      else if (const RecordDecl *In = T->getAsRecordDecl())
        leaves(In->getDefinition(), At, Out);
      At.pop_back();
    }
  }
  SmallVector<Fields::Path, 4> leaves(const RecordDecl *RD) const {
    SmallVector<Fields::Path, 4> Out;
    Fields::Path At;
    leaves(RD, At, Out);
    return Out;
  }
  /// 'n->next', 'b.text.bytes': what a path is called.
  std::string pathName(Value Root, ArrayRef<unsigned> P) const {
    std::string Out = nameOf(Root);
    if (Out.size() > 1 && Out.front() == '\'')
      Out = Out.substr(1, Out.size() - 2);
    auto VIt = Vars.find(Root);
    bool Ptr = VIt != Vars.end() && VIt->second.Pointer;
    if (P.empty() && Ptr) // '*p' of an owner out parameter
      return "'*" + Out + "'";
    const RecordDecl *RD = nullptr;
    if (VIt != Vars.end() && VIt->second.VD) {
      QualType T = VIt->second.VD->getType();
      RD = (Ptr ? T->getPointeeType() : T)->getAsRecordDecl();
    }
    bool First = true;
    for (unsigned I : P) {
      const FieldDecl *F = nullptr;
      if (RD)
        for (const FieldDecl *X : RD->fields())
          if (X->getFieldIndex() == I)
            F = X;
      Out += (First && Ptr) ? "->" : ".";
      Out += F ? F->getNameAsString() : std::to_string(I);
      RD = F ? F->getType()->getAsRecordDecl() : nullptr;
      First = false;
    }
    return "'" + Out + "'";
  }
  /// Which variable's fields an address is in, and the path to it: a struct
  /// variable, or what a pointer variable points to.
  std::optional<std::pair<Value, Fields::Path>> place(Value Addr) const {
    Fields::Path P;
    while (auto M = Addr.getDefiningOp<cir::GetMemberOp>()) {
      P.push_back(M.getIndex());
      Addr = M.getAddr();
    }
    std::reverse(P.begin(), P.end());
    if (Vars.count(Addr) && !Vars.lookup(Addr).Pointer)
      return std::make_pair(Addr, P);
    if (auto L = Addr.getDefiningOp<cir::LoadOp>())
      if (Vars.count(L.getAddr()) && Vars.lookup(L.getAddr()).Pointer)
        return std::make_pair(L.getAddr(), P);
    return std::nullopt;
  }
  /// The struct a place's fields belong to.
  const RecordDecl *placeRecord(Value Root, ArrayRef<unsigned> P) const {
    auto VIt = Vars.find(Root);
    if (VIt == Vars.end() || !VIt->second.VD)
      return nullptr;
    QualType T = VIt->second.VD->getType();
    const RecordDecl *RD = (VIt->second.Pointer ? T->getPointeeType() : T)->getAsRecordDecl();
    for (unsigned I : P) {
      const FieldDecl *F = nullptr;
      if (RD)
        for (const FieldDecl *X : RD->fields())
          if (X->getFieldIndex() == I)
            F = X;
      RD = F ? F->getType()->getAsRecordDecl() : nullptr;
    }
    return RD ? RD->getDefinition() : nullptr;
  }
  /// The first owning field under a place that may hold something, if any.
  std::optional<Fields::Path> fullField(Value Root, ArrayRef<unsigned> Prefix) const {
    const RecordDecl *RD = placeRecord(Root, Prefix);
    auto It = S->F.find(Root);
    for (Fields::Path L : leaves(RD)) {
      Fields::Path Full(Prefix.begin(), Prefix.end());
      Full.append(L.begin(), L.end());
      if (It == S->F.end() || !It->second.empty(Full))
        return Full;
    }
    return std::nullopt;
  }
  /// Every owning field under a place becomes empty, or unknown.
  void setFields(Value Root, ArrayRef<unsigned> Prefix, bool Empty) {
    if (Prefix.empty()) {
      if (Empty) {
        S->F[Root] = Fields();
        S->F[Root].AllEmpty = true;
      } else {
        S->F[Root] = Fields();
      }
      return;
    }
    Fields &Fs = S->F[Root];
    for (Fields::Path L : leaves(placeRecord(Root, Prefix))) {
      Fields::Path Full(Prefix.begin(), Prefix.end());
      Full.append(L.begin(), L.end());
      Fs.set(Full, Empty);
    }
  }
  /// The pointer variable or struct variable a value is the address of.
  std::optional<std::pair<Value, Fields::Path>> placeOf(Value V) const {
    for (unsigned I = 0; I < 8; ++I)
      if (auto C = V.getDefiningOp<cir::CastOp>(); C && C.getKind() == cir::CastKind::bitcast)
        V = C.getSrc();
    if (Vars.count(V) && !Vars.lookup(V).Pointer)
      return std::make_pair(V, Fields::Path());
    if (auto L = V.getDefiningOp<cir::LoadOp>())
      if (Vars.count(L.getAddr()) && Vars.lookup(L.getAddr()).Pointer)
        return std::make_pair(L.getAddr(), Fields::Path());
    return place(V);
  }
  /// An owner that may still hold memory here.
  bool holds(const Node &N) const {
    return (N.K == Node::Own && !N.Null) || (N.K == Node::Dead && N.Leaky);
  }
  /// What A, an owner, holds would be lost now.
  bool lost(Value A, const Twine &When) {
    const Node *N = node(A);
    if (!N || !holds(*N))
      return false;
    fail(nameOf(A) + (N->K == Node::Dead ? " may still own memory (it is not freed on every path) "
                                          : " still owns memory ") +
         When + "; free it first, or give it away" + inferredOwner(A));
    return true;
  }
  /// The owners a return would lose: variables, and results never kept.
  void leaks() {
    for (auto &KV : S->N) {
      if (!holds(KV.second))
        continue;
      auto VIt = Vars.find(KV.first);
      bool Var = VIt != Vars.end() && VIt->second.Owned && !VIt->second.Name.empty();
      Val *X = val(KV.first);
      // ('(void)_Take(p)' lets it go on purpose.)
      bool Result = !Var && X && X->K == Val::Owner && !(X->Took && KV.first.use_empty());
      if (Var && lost(KV.first, "when the function returns"))
        return;
      if (Result && holds(KV.second))
        return fail("this call's result owns memory that is never freed; keep it in an "
                    "'_Owned' variable and free it, or cast it to (void) only if it "
                    "is freed elsewhere");
    }
  }
  /// The pointer that a branch tests for null: (owner variable, true when the
  /// test is true means null).
  /// (The pointer's load, for a field: see fieldNullTest.)
  mutable cir::LoadOp TestedLoad;
  std::optional<std::pair<Value, bool>> nullTest(Value C) const {
    TestedLoad = cir::LoadOp();
    bool Flip = false;
    for (unsigned I = 0; I < 16; ++I) {
      mlir::Operation *Op = C.getDefiningOp();
      if (!Op)
        return std::nullopt;
      if (auto Cast = mlir::dyn_cast<cir::CastOp>(Op)) {
        auto K = Cast.getKind();
        if (K == cir::CastKind::int_to_bool || K == cir::CastKind::bool_to_int) {
          C = Cast.getSrc();
          continue;
        }
        if (K == cir::CastKind::ptr_to_bool) {
          auto L = Cast.getSrc().getDefiningOp<cir::LoadOp>();
          if (!L)
            return std::nullopt;
          TestedLoad = L;
          return std::make_pair(L.getAddr(), Flip);
        }
        return std::nullopt;
      }
      if (mlir::isa<cir::NotOp>(Op)) {
        Flip = !Flip;
        C = Op->getOperand(0);
        continue;
      }
      if (auto Cmp = mlir::dyn_cast<cir::CmpOp>(Op)) {
        if (Cmp.getKind() != cir::CmpOpKind::eq && Cmp.getKind() != cir::CmpOpKind::ne)
          return std::nullopt;
        auto IsNull = [](Value V) {
          for (unsigned K = 0; K < 4; ++K) {
            if (auto C = V.getDefiningOp<cir::ConstantOp>())
              return C.isNullPtr();
            auto Cast = V.getDefiningOp<cir::CastOp>();
            if (!Cast || Cast.getKind() != cir::CastKind::bitcast)
              return false;
            V = Cast.getSrc();
          }
          return false;
        };
        Value P = IsNull(Cmp.getRhs()) ? Cmp.getLhs() : IsNull(Cmp.getLhs()) ? Cmp.getRhs() : Value();
        auto L = P ? P.getDefiningOp<cir::LoadOp>() : cir::LoadOp();
        if (!L)
          return std::nullopt;
        TestedLoad = L;
        bool EqMeansNull = Cmp.getKind() == cir::CmpOpKind::eq;
        return std::make_pair(L.getAddr(), EqMeansNull != Flip);
      }
      return std::nullopt;
    }
    return std::nullopt;
  }
  void killDescendants(Value Of, const Twine &Why, StringRef Note = "") {
    killIf([&](Value V) { return V != Of && isAncestor(*S, Of, V); }, Why, Note);
  }
  /// What V's object owns changes: every other borrow with its root ends.
  /// Act and After name the operation for the notes: "'f'" and "the call".
  void mutate(Value V, const Twine &Why, StringRef Act, StringRef After) {
    Node *N = live(V, "change");
    if (!N)
      return;
    if (N->K == Node::Static)
      return fail("this points at static data, which owns nothing");
    if (N->K == Node::Borrow && !N->Capable)
      return fail("this pointer is 'const', so what its object owns cannot be "
                  "changed through it; take a pointer that is not 'const'");
    Value Root = rootOf(*S, V);
    SmallVector<Value, 8> Anc = ancestors(*S, V);
    killIf(
        [&](Value X) {
          // (A load of a pointer that goes on is that pointer.)
          const Node *N = node(*S, X);
          while (N && N->K == Node::Borrow && N->Same) {
            X = N->Parent;
            N = node(*S, X);
          }
          return X != V && !llvm::is_contained(Anc, X) && rootOf(*S, X) == Root &&
                 !disjoint(X, V);
        },
        Why, changeNote(V, Act), After);
  }
  /// V is about to mean something else: its borrows now hang off its parent.
  void reparent(Value V) {
    Node *N = node(V);
    Value P = N ? N->Parent : Value();
    for (auto &KV : S->N)
      if (KV.second.Parent == V) {
        if (P) {
          KV.second.hang(P);
        } else {
          KV.second = Node();
          KV.second.Why = "its source was reassigned";
        }
      }
  }
  void moveOwner(Value V, const Twine &Why) {
    Node *N = live(V, Why);
    if (!N)
      return;
    if (N->K != Node::Own)
      return fail("this is not an owner");
    std::string W = Why.str() + here();
    std::string Name = written(V), Note;
    if (!Name.empty()) {
      // "passed to 'realloc' (which may free it)": "here" before the aside.
      std::string WhyS = Why.str();
      StringRef Act = WhyS, Aside;
      if (size_t P = Act.find(" ("); P != StringRef::npos)
        std::tie(Act, Aside) = std::make_pair(Act.take_front(P), Act.drop_front(P));
      Note = "'" + Name + "' is " + Act.str() + " here" + Aside.str();
    }
    killDescendants(V, W, Note);
    S->N[V] = Node();
    S->N[V].Why = W;
    if (Cur && !Note.empty()) {
      S->N[V].Tell.EndAt = Cur->getLoc();
      S->N[V].Tell.Note = Note;
    }
  }
  /// written(), and a parameter by its name: a root is often the parameter
  /// itself, which written() leaves unnamed. (Notes only; error texts keep
  /// written().)
  std::string rootName(Value V) {
    std::string Out = written(V);
    if (auto A = mlir::dyn_cast<mlir::BlockArgument>(V);
        Out.empty() && A && A.getOwner() == &Fn.getBody().front() &&
        A.getArgNumber() < FD->getNumParams())
      Out = FD->getParamDecl(A.getArgNumber())->getName().str();
    return Out;
  }
  std::string changeNote(Value V, StringRef Act) {
    std::string Owner = written(V);
    if (Owner.empty())
      Owner = rootName(rootOf(*S, V));
    return Act.str() + " may change what " +
           (Owner.empty() ? std::string("its object") : "'" + Owner + "'") + " owns";
  }
  void setNode(Value V, Node N) {
    reparent(V);
    S->N[V] = std::move(N);
  }
  /// Nothing made from a dead pointer is live.
  Node borrow(Value Parent, bool Capable) {
    Node N;
    if (Parent) {
      const Node *P = node(Parent);
      if (!P || P->K == Node::Dead) {
        N.Why = P ? P->Why : "its source ended";
        if (P)
          N.Tell = P->Tell;
        return N;
      }
    }
    N.K = Node::Borrow;
    if (Cur)
      N.Tell.SetAt = Cur->getLoc();
    N.Parent = Parent;
    N.Capable = Capable;
    return N;
  }
  Node plain(Node::Kind K) {
    Node N;
    N.K = K;
    return N;
  }
  bool capable(const Node *N) const {
    return N && (N->K == Node::Own || N->Capable);
  }
  Val *val(Value V) {
    auto It = Vals.find(V);
    return It == Vals.end() ? nullptr : &It->second;
  }
  static Val mk(Val::Kind K, Value Of = {}) {
    Val V;
    V.K = K;
    V.Of = Of;
    return V;
  }

  /// The live node behind a pointer. Nothing for null and static data.
  std::optional<Value> base(Value V, const Twine &What) {
    Val *X = val(V);
    if (!X) {
      fail(What + ": this value has no ownership rule");
      return std::nullopt;
    }
    switch (X->K) {
    case Val::Pointer:
    case Val::Address:
    case Val::OwnerOf: {
      Value N = X->K == Val::OwnerOf ? V : X->Of;
      if (!live(N, What))
        return std::nullopt;
      return N;
    }
    case Val::Local:
      return X->Of;
    case Val::Raw:
      if (inUnsafe())
        return Value();
      fail("an '_Unchecked' pointer is followed only inside '__unsafe'");
      return std::nullopt;
    case Val::View:
    case Val::ViewAt:
      fail(What + ": a '_View' is used by its fields");
      return std::nullopt;
    case Val::Static:
    case Val::Function:
    case Val::Null:
      return Value();
    case Val::Owner:
      if (!node(V)) {
        fail(What + ": this owner has already moved");
        return std::nullopt;
      }
      if (!live(V, What))
        return std::nullopt;
      return V;
    }
    llvm_unreachable("covered");
  }
  bool isStaticBase(std::optional<Value> B) {
    return !*B || (node(*B) && node(*B)->K == Node::Static);
  }
  void takeOwner(Value V, const Twine &Why) {
    Val *X = val(V);
    if (!X)
      return fail("this value has no ownership rule");
    if (X->K == Val::Null)
      return;
    if (X->K == Val::Owner) {
      Node *N = node(V);
      if (!N || N->K != Node::Own)
        return fail(Why + ": it has already moved");
      return moveOwner(V, Why);
    }
    if (X->K == Val::OwnerOf) {
      Value Of = X->Of;
      if (live(V, Why))
        moveOwner(Of, Why);
      return;
    }
    // 'a ? a : b' joins two owners as borrows of them (usability round 2).
    if (Joined.contains(V))
      return fail(Why + ": an owner picked with '?:' is borrowed, not moved; "
                        "pick it in an 'if' and an 'else'");
    fail(Why + ": this is a borrow, not an owner; move a field out with "
               "'_Take(...)', or pass on an '_Owned' variable");
  }
  /// Values that join an owner variable's value from two paths ('?:').
  llvm::DenseSet<Value> Joined;

  /// A signal arrives in the middle of anything, 'malloc' included.
  void signalHandler(Value V) {
    auto It = Globals.find(V);
    const auto *F = It == Globals.end()
                        ? nullptr
                        : dyn_cast_or_null<FunctionDecl>(
                              Gen.getDeclForMangledName(It->second));
    const FunctionDecl *Def = F ? F->getDefinition() : nullptr;
    if (!Def)
      return fail("a signal handler is named, and defined in this file");
    struct Calls : RecursiveASTVisitor<Calls> {
      const CallExpr *Bad = nullptr;
      bool VisitCallExpr(CallExpr *C) {
        const FunctionDecl *D = C->getDirectCallee();
        StringRef N = D && D->getIdentifier() ? D->getName() : StringRef();
        if (N != "_exit" && N != "write")
          Bad = C;
        return true;
      }
    } W;
    W.TraverseStmt(Def->getBody());
    // An '__unsafe' handler is believed; its '__unsafe' was needed for this.
    if (W.Bad && R.trusted(Def))
      R.ReliesOnUnsafe.insert(Def);
    else if (W.Bad)
      fail("a signal may arrive in the middle of 'malloc' or 'printf', so a handler "
           "calls nothing but 'write' and '_exit'; set a 'volatile sig_atomic_t' and "
           "act on it later");
  }
  /// Is A a pointer of a view parameter that may not change it?
  bool fixedPart(Value A) {
    auto M = A.getDefiningOp<cir::GetMemberOp>();
    Val *X = M ? val(M.getAddr()) : nullptr;
    return M && ((X && X->K == Val::ViewAt && viewPointers(viewIn(X->Of)).size() != 1) ||
                 (Fn.getNumArguments() && llvm::is_contained(Fn.getArguments(), M.getAddr()) &&
                  viewPointers(viewIn(M.getAddr())).size() != 1));
  }
  /// The field an address is in, or is an element of.
  const FieldDecl *fieldOf(Value Addr) const {
    while (mlir::Operation *Op = Addr.getDefiningOp()) {
      if (auto M = mlir::dyn_cast<cir::GetMemberOp>(Op)) {
        auto RT = mlir::dyn_cast<cir::RecordType>(pointee(M.getAddr().getType()));
        auto It = RT && RT.getName() ? Records.find(RT.getName().getValue())
                                     : Records.end();
        if (It == Records.end() || M.getName().empty())
          return nullptr;
        for (const FieldDecl *F : It->second->fields())
          if (F->getName() == M.getName())
            return F;
        return nullptr;
      }
      auto C = mlir::dyn_cast<cir::CastOp>(Op);
      if (!(C && C.getKind() == cir::CastKind::array_to_ptrdecay) &&
          !mlir::isa<cir::PtrStrideOp, cir::GetElementOp>(Op))
        return nullptr;
      Addr = Op->getOperand(0);
    }
    return nullptr;
  }
  bool inStaticField(Value Addr) const {
    const FieldDecl *F = fieldOf(Addr);
    return F && pointerKind(F->getType()) == "static";
  }
  bool isStatic(Value V) {
    Val *X = val(V);
    if (!X || threadLocalValue(V))
      return false;
    if (X->K == Val::Null || (X->K == Val::Static && !X->ThreadLocal))
      return true;
    const Node *N = X->K == Val::Pointer ? node(X->Of) : nullptr;
    return N && N->K == Node::Static;
  }
  /// What an address is a part of: the operation that made it, under casts,
  /// field and element addresses (an alloca, a global, a call, ...).
  static Value addrRoot(Value V) {
    for (unsigned I = 0; V && I < 16; ++I) {
      mlir::Operation *D = V.getDefiningOp();
      if (!D)
        return V;
      if (auto C = mlir::dyn_cast<cir::CastOp>(D))
        V = C.getSrc();
      else if (auto M = mlir::dyn_cast<cir::GetMemberOp>(D))
        V = M.getAddr();
      else if (D->getName().getStringRef() == "cir.ptr_stride" ||
               D->getName().getStringRef() == "cir.get_element")
        V = D->getOperand(0);
      else
        return V;
    }
    return V;
  }
  /// D is a global, or a field or element of one, written by its name; or
  /// errno ('(*__error())'), which is each thread's own.
  static bool namedGlobal(Value D) {
    mlir::Operation *Op = addrRoot(D).getDefiningOp();
    if (Op && mlir::isa<cir::GetGlobalOp>(Op))
      return true;
    auto C = mlir::dyn_cast_or_null<cir::CallOp>(Op);
    return C && C.getCallee() && errnoFunction(cName(*C.getCallee()));
  }
  /// V is (a part of) a '_Thread_local' variable, or a value carrying the
  /// mark (errno's address).
  bool threadLocalValue(Value V) {
    if (Val *X = val(V); X && X->ThreadLocal)
      return true;
    Value R = addrRoot(V);
    if (Val *X = val(R); X && X->ThreadLocal)
      return true;
    auto G = R.getDefiningOp<cir::GetGlobalOp>();
    const VarDecl *VD = G ? globalDecl(G) : nullptr;
    return VD && VD->getTLSKind();
  }
  /// The type of the function pointer in a variable or a field.
  const FunctionProtoType *protoAt(Value Addr) const {
    auto It = Vars.find(Addr);
    if (It != Vars.end())
      return It->second.VD ? FileRules::pointedProto(It->second.VD->getType())
                           : nullptr;
    const FieldDecl *F = fieldOf(Addr);
    return F && R.mine(F) ? FileRules::pointedProto(
                                R.Ctx.getBaseElementType(F->getType()))
                          : nullptr;
  }
  const FunctionProtoType *calledThrough(Value V) const {
    auto L = V.getDefiningOp<cir::LoadOp>();
    return L ? protoAt(L.getAddr()) : nullptr;
  }
  static bool holdsFunction(mlir::Type T) {
    return isPtr(T) && mlir::isa<cir::FuncType>(pointee(T));
  }
  /// The parameter `char *_Static const *argv` that Addr is in: 'argv[i]'.
  const ParmVarDecl *staticTable(Value Addr) const {
    while (auto P = Addr.getDefiningOp<cir::PtrStrideOp>())
      Addr = P.getBase();
    auto L = Addr.getDefiningOp<cir::LoadOp>();
    auto P = L ? Vars.find(L.getAddr()) : Vars.end();
    const auto *D = P == Vars.end() ? nullptr
                                    : dyn_cast_or_null<ParmVarDecl>(P->second.VD);
    return D && (FileRules::pointsToStatic(D->getType()) || FD->isMain()) ? D
                                                                         : nullptr;
  }
  bool markedUnchecked(Value Addr) const {
    auto It = Vars.find(Addr);
    if (It != Vars.end())
      return It->second.UncheckedResult ||
             (It->second.VD && pointerKind(It->second.VD->getType()) == "unchecked");
    // '*end', where end is a parameter 'T *_Unchecked *end'.
    if (auto L = Addr.getDefiningOp<cir::LoadOp>()) {
      auto P = Vars.find(L.getAddr());
      if (P != Vars.end() && isa_and_nonnull<ParmVarDecl>(P->second.VD))
        return FileRules::pointsToUnchecked(P->second.VD->getType());
    }
    const FieldDecl *F = fieldOf(Addr);
    return F && pointerKind(F->getType()) == "unchecked";
  }
  /// The op being run is in an '__unsafe' region: the function is '__unsafe'
  /// or the op lies in one of its '__unsafe { }' statements. CIR keeps no link
  /// back to the AST, so this goes by the op's source location. A block found
  /// here is needed, which Sema could not see.
  bool inUnsafe() {
    if (FileRules::unsafeFunction(FD))
      return true;
    if (!Cur || UnsafeBlocks.empty())
      return false;
    // A member access is where its field is declared: look around it, as
    // fail() does.
    SourceLocation L = sourceOf(R.Ctx, Cur->getLoc(), FD);
    for (Value V : Cur->getResults())
      for (mlir::Operation *U : V.getUsers())
        if (L.isInvalid())
          L = sourceOf(R.Ctx, U->getLoc(), FD);
    for (Value V : Cur->getOperands())
      if (mlir::Operation *D = V.getDefiningOp(); D && L.isInvalid())
        L = sourceOf(R.Ctx, D->getLoc(), FD);
    if (L.isInvalid())
      return false;
    SourceManager &SM = R.Ctx.getSourceManager();
    L = SM.getExpansionLoc(L);
    bool In = llvm::any_of(UnsafeBlocks, [&](SourceRange B) {
      return SM.isPointWithin(L, SM.getExpansionLoc(B.getBegin()),
                              SM.getExpansionLoc(B.getEnd()));
    });
    if (In)
      R.S.noteSafeCUnsafeRegionUsed(L);
    return In;
  }
  /// Any pointer may become '_Unchecked' but an owner, which would be lost.
  void toUnchecked(Value V) {
    Val *X = val(V);
    if (!X)
      return fail("a pointer value with no ownership rule");
    if (X->K == Val::Raw)
      return;
    if (X->K == Val::Owner)
      return fail("this owner would be lost; keep it in an '_Owned' variable");
    if (X->K == Val::Function || (X->K == Val::Local && Vars.lookup(X->Of).Pointer))
      return fail("this has no rule as an '_Unchecked' pointer");
    base(V, "copied");
  }
  bool ours(const FunctionDecl *F) const {
    return F && R.mine(F) && !F->getBuiltinID();
  }
  /// The variable of an owner out parameter 'p' (FileRules::ownerOut).
  bool ownerOutVar(Value A) const {
    auto It = Vars.find(A);
    const auto *P = It == Vars.end() ? nullptr : dyn_cast_or_null<ParmVarDecl>(It->second.VD);
    return P && FileRules::ownerOut(P->getType());
  }
  /// V is the value of an owner out parameter: 'p', not '*p'. '*p' is then an
  /// owner place, as 'h->v' is for a pointer to a struct.
  bool ownerOutValue(Value V) const {
    auto L = V.getDefiningOp<cir::LoadOp>();
    return L && ownerOutVar(L.getAddr());
  }
  /// A pointer that may be null and is not tested is only tested, compared or
  /// freed.
  static bool untestedUseOk(Value V, unsigned Depth = 0) {
    for (mlir::Operation *U : V.getUsers()) {
      if (auto C = mlir::dyn_cast<cir::CastOp>(U)) {
        if (C.getKind() == cir::CastKind::ptr_to_bool)
          continue;
        if (C.getKind() == cir::CastKind::bitcast && Depth < 8 &&
            untestedUseOk(C.getResult(), Depth + 1))
          continue;
        return false;
      }
      if (mlir::isa<cir::CmpOp>(U))
        continue;
      if (auto Call = mlir::dyn_cast<cir::CallOp>(U);
          Call && !Call.isIndirect() && cName(*Call.getCallee()) == "free")
        continue;
      return false;
    }
    return true;
  }
  /// What Slot holds (x, or '*p' for an owner out parameter p) is read into
  /// Res; after an owner out call it may be null until tested.
  void untested(Value Slot, Value Res, StringRef What) {
    const Node *N = node(Slot);
    if (N && N->Untested && !untestedUseOk(Res))
      fail(What + " may be null after the call to " + N->UntestedBy +
           ", which may free it; test it ('if (" + What.drop_front().drop_back().str() +
           ")') before using it");
  }
  /// The argument for owner out parameter I of a call to Name: '&x' for an
  /// '_Owned' variable x, or the caller's own owner out parameter passed on
  /// (OUTARGS.md rule 15, and the conditions it builds into the syntax).
  static bool mayBeNull(QualType T) {
    // (Safe C's pointers are non-null unless marked.)
    auto K = T->getNullability();
    return K && *K != NullabilityKind::NonNull;
  }
  void ownerOutArgument(Value A, QualType PT, StringRef Name) {
    Val *V = val(A);
    if (V && V->K == Val::Local) {
      const Var &X = Vars.lookup(V->Of);
      if (!X.Pointer || !X.VD)
        return fail("an owner out argument of '" + Name + "' is '&x' for an '_Owned' "
                    "pointer variable x");
      // A callee that takes a non-null owner reads it.
      if (const Node *N = node(V->Of);
          X.Owned && N && N->Untested && !mayBeNull(PT->getPointeeType()))
        return fail(nameOf(V->Of) + " may be null after the call to " + N->UntestedBy +
                    ", and '" + Name + "' takes a non-null owner; test it ('if (" +
                    X.Name + ")') first");
      if (X.Owned)
        return;
      return fail(nameOf(V->Of) + " is a borrow, so '" + Name + "' could free what it "
                  "points to through its owner out parameter; pass the address of the "
                  "'_Owned' variable that owns it");
    }
    if (ownerOutValue(A)) {
      const Var &P = Vars.lookup(A.getDefiningOp<cir::LoadOp>().getAddr());
      bool Mine = mayBeNull(P.VD->getType()->getPointeeType()),
           Theirs = mayBeNull(PT->getPointeeType());
      if (!Mine && Theirs)
        return fail("'" + P.Name + "' leaves its caller a non-null owner, and '" + Name +
                    "' may leave null in it; pass it only to an owner out parameter "
                    "without '_Nullable'");
      // (The nullability analysis does not check what 'p' points to here.)
      if (Mine && !Theirs)
        return fail("'*" + P.Name + "' may be null, and '" + Name + "' takes a non-null "
                    "owner; pass it only to an owner out parameter that is '_Nullable' "
                    "too");
      return;
    }
    if (A.getDefiningOp<cir::GetMemberOp>())
      return fail("the address of a field is passed as an owner out argument of '" +
                  Name + "', which has no rule; pass the struct that holds it");
    if (V && V->K == Val::Static)
      return fail("the address of a global is passed as an owner out argument of '" +
                  Name + "'; keep the owner in a local variable, or in a struct that "
                  "main owns");
    fail("an owner out argument of '" + Name + "' is '&x' for an '_Owned' variable x, "
         "or an owner out parameter passed on; write it that way");
  }
  /// Is V a function that promises exactly what Formal does? A library's
  /// prototype promises nothing, so its functions are not passed.
  void functionArgument(Value V, const FunctionProtoType *Formal) {
    auto Want = R.marks(Formal);
    if (!Want)
      return fail("this function pointer's type has no ownership rule");
    const FunctionProtoType *Got = calledThrough(V);
    if (!Got) {
      auto It = Globals.find(V);
      mlir::Operation *Op = V.getDefiningOp();
      while (It == Globals.end() && Op && mlir::isa<cir::CastOp>(Op)) {
        It = Globals.find(Op->getOperand(0));
        Op = Op->getOperand(0).getDefiningOp();
      }
      const auto *F = It == Globals.end()
                          ? nullptr
                          : dyn_cast_or_null<FunctionDecl>(
                                Gen.getDeclForMangledName(It->second));
      if (!ours(F) || libraryContract(It->second) != Lib::None)
        return fail("only a function of this program may be passed, by name or from "
                    "a parameter; write a small function that calls this one");
      Got = F->getType()->getAs<FunctionProtoType>();
    }
    if (!Got || !R.Ctx.hasSameType(QualType(Got, 0), QualType(Formal, 0)))
      return fail("this function's type differs from the parameter's");
    auto Has = R.marks(Got);
    if (!Has || *Has != *Want)
      fail("this function's parameters or result are marked differently from the "
           "function pointer's; write the same marks in both");
  }
  /// A constant's pointers are null, or the addresses of functions, globals and
  /// literals, where any of those may be.
  bool constantOk(mlir::Attribute A, mlir::Type T) const {
    bool Null = true, Known = true;
    A.walk([&](mlir::Attribute X) {
      if (auto P = mlir::dyn_cast<cir::ConstPtrAttr>(X))
        Known &= P.isNullValue();
      else if (mlir::isa<cir::GlobalViewAttr>(X))
        Null = false;
    });
    if (!Known || Null || viewOf(T))
      return Known;
    while (auto AT = mlir::dyn_cast<cir::ArrayType>(T))
      T = AT.getElementType();
    auto RT = mlir::dyn_cast<cir::RecordType>(T);
    auto It = RT && RT.getName() ? Records.find(RT.getName().getValue())
                                 : Records.end();
    return It != Records.end() &&
           R.isShareable(R.Ctx.getCanonicalTagType(It->second));
  }
  void assignBorrow(Value A, Value P, bool Cap);

  const RecordDecl *viewOf(mlir::Type T) const {
    auto RT = mlir::dyn_cast<cir::RecordType>(T);
    auto It = RT && RT.getName() ? Records.find(RT.getName().getValue())
                                 : Records.end();
    return It == Records.end()
               ? nullptr
               : R.view(R.Ctx.getCanonicalTagType(It->second));
  }
  /// The variable that F of the view in slot V is; none if it was never named,
  /// so never set.
  Value viewField(Value V, const FieldDecl *F) const {
    auto It = ViewFields.find({V.getAsOpaquePointer(), F});
    return It == ViewFields.end() ? Value() : It->second;
  }
  static SmallVector<const FieldDecl *, 2> viewPointers(const RecordDecl *RD) {
    SmallVector<const FieldDecl *, 2> Out;
    for (const FieldDecl *F : RD->fields())
      if (F->getType()->isPointerType() && !F->getType()->isFunctionPointerType())
        Out.push_back(F);
    return Out;
  }
  /// The slot a view was just read from.
  Value viewSlot(Value V) {
    auto L = V.getDefiningOp<cir::LoadOp>();
    if (!L || !Cur || L->getBlock() != Cur->getBlock())
      return Value();
    for (mlir::Operation *Q = L->getNextNode(); Q && Q != Cur; Q = Q->getNextNode())
      if (!mlir::isa<cir::LoadOp, cir::ConstantOp, cir::CastOp, cir::GetMemberOp,
                     cir::GetGlobalOp>(Q))
        return Value();
    Val *X = val(L.getAddr());
    return X && X->K == Val::Local && Vars[X->Of].View ? X->Of : Value();
  }
  const RecordDecl *viewIn(Value V) {
    if (const RecordDecl *RD = Vars.lookup(V).View)
      return RD;
    return isPtr(V.getType()) ? viewOf(pointee(V.getType())) : nullptr;
  }
  /// Every pointer of the view in slot V, live.
  bool viewParts(Value V, const Twine &What, SmallVectorImpl<Value> &Out) {
    for (const FieldDecl *F : viewPointers(viewIn(V))) {
      Value K = viewField(V, F);
      if (!K || !node(K)) {
        fail("'" + Vars.lookup(V).Name + "." + F->getNameAsString() + "' may be unset here");
        return false;
      }
      if (!live(K, What))
        return false;
      Out.push_back(K);
    }
    return true;
  }
  void assignPart(Value A, Value From) {
    Node *N = live(From, "copied");
    if (!N)
      return;
    if (N->K == Node::Static) {
      reparent(A);
      S->N[A] = plain(Node::Static);
      return;
    }
    assignBorrow(A, From, capable(N) && Vars[A].Capable);
  }
  /// The view in slot V gets a whole new value.
  void assignView(Value V, Value From) {
    const RecordDecl *RD = Vars[V].View;
    Val *X = val(From);
    if (auto C = From.getDefiningOp<cir::ConstantOp>()) {
      for (const FieldDecl *F : viewPointers(RD))
        if (Value K = viewField(V, F)) {
          reparent(K);
          S->N[K] = plain(Node::Static);
        }
      return;
    }
    if (!X || X->K != Val::View)
      return fail("a '_View' is set from another, or field by field");
    Value Slot = viewSlot(From);
    if (!Slot && !node(From))
      return fail("copy this '_View' into a variable first");
    if (!Slot && !live(From, "copied"))
      return;
    for (const FieldDecl *F : viewPointers(RD)) {
      Value K = viewField(V, F), P = Slot ? viewField(Slot, F) : From;
      if (Slot && (!P || !node(P)))
        return fail("'" + Vars[Slot].Name + "." + F->getNameAsString() +
                    "' may be unset here");
      assignPart(K, P);
      if (Failed())
        return;
    }
  }

  //===--------------------------------------------------------------------===//
  // Locks (rules.md section 7; safe-c-lean/SafeC/Thread.lean, 'held' and
  // 'globOk'): guarded data is touched only with its lock held. This does not
  // rely on Clang's thread-safety analysis, which is not designed to be sound.
  //===--------------------------------------------------------------------===//

  /// A call to a function written without a prototype ('void f() { }', C17)
  /// casts its address to '(...)' and then to the call's type. That is no
  /// conversion when the function's own definition has exactly the call's
  /// type; any other arity or argument type still fails.
  cir::FuncOp noProtoFunction(Value Src, mlir::Type To) const {
    while (auto C = Src.getDefiningOp<cir::CastOp>()) {
      if (C.getKind() != cir::CastKind::bitcast)
        return {};
      Src = C.getSrc();
    }
    auto G = Src.getDefiningOp<cir::GetGlobalOp>();
    if (!G)
      return {};
    auto F = mlir::SymbolTable::lookupNearestSymbolFrom<cir::FuncOp>(
        G, G.getNameAttr());
    if (!F || !F.getNoProto() || F.isDeclaration())
      return {};
    auto T = mlir::dyn_cast<cir::FuncType>(pointee(To));
    if (T && (T == F.getFunctionType() || (T.isVarArg() && T.getNumInputs() == 0)))
      return F;
    return {};
  }
  /// The variable a 'cir.get_global' names: a file-scope one, or a static
  /// local ('function.variable').
  const VarDecl *globalDecl(cir::GetGlobalOp G) const {
    const auto *D = dyn_cast_or_null<VarDecl>(Gen.getDeclForMangledName(G.getName()));
    if (!D)
      for (auto &KV : Locals)
        if (KV.second.size() == 1 && KV.second.front().VD->isStaticLocal() &&
            G.getName() == (cir::FuncOp(Fn).getSymName() + "." + KV.first()).str())
          D = KV.second.front().VD;
    return D;
  }
  static bool isLockType(QualType T) {
    const RecordDecl *RD = T->getAsRecordDecl();
    return RD && RD->hasAttr<CapabilityAttr>();
  }
  /// Operand I of Op is a lock parameter of the function it calls: one a
  /// lock attribute ('_Acquires(l)', '_Releases(l)', '_Requires(l)') names.
  bool lockArgument(mlir::Operation *Op, unsigned I) const {
    auto C = mlir::dyn_cast<cir::CallOp>(Op);
    if (!C || !C.getCallee())
      return false;
    const auto *F = dyn_cast_or_null<FunctionDecl>(Gen.getDeclForMangledName(*C.getCallee()));
    if (!F)
      return false;
    auto Names = [&](const Expr *E) {
      E = E->IgnoreParenImpCasts();
      if (const auto *U = dyn_cast<UnaryOperator>(E); U && U->getOpcode() == UO_AddrOf)
        E = U->getSubExpr()->IgnoreParenImpCasts();
      if (const auto *U = dyn_cast<UnaryOperator>(E); U && U->getOpcode() == UO_Deref)
        E = U->getSubExpr()->IgnoreParenImpCasts();
      const auto *DRE = dyn_cast<DeclRefExpr>(E);
      const auto *P = DRE ? dyn_cast<ParmVarDecl>(DRE->getDecl()) : nullptr;
      return P && P->getFunctionScopeIndex() == I;
    };
    for (const FunctionDecl *D : F->redecls()) {
      for (const auto *A : D->specific_attrs<AcquireCapabilityAttr>())
        if (llvm::any_of(A->args(), Names))
          return true;
      for (const auto *A : D->specific_attrs<ReleaseCapabilityAttr>())
        if (llvm::any_of(A->args(), Names))
          return true;
      for (const auto *A : D->specific_attrs<RequiresCapabilityAttr>())
        if (llvm::any_of(A->args(), Names))
          return true;
    }
    return false;
  }
  static bool isLockVar(const VarDecl *V) {
    return V && V->hasGlobalStorage() && !V->getTLSKind();
  }
  /// The global lock an attribute's argument names ('lock' or '&lock').
  static const VarDecl *namedLock(const Expr *E) {
    E = E->IgnoreParenImpCasts();
    if (const auto *U = dyn_cast<UnaryOperator>(E); U && U->getOpcode() == UO_AddrOf)
      E = U->getSubExpr()->IgnoreParenImpCasts();
    const auto *DRE = dyn_cast<DeclRefExpr>(E);
    const auto *V = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
    return isLockVar(V) && !isa<ParmVarDecl>(V) ? V->getCanonicalDecl() : nullptr;
  }
  static const ParmVarDecl *namedParam(const Expr *E) {
    const auto *DRE = dyn_cast<DeclRefExpr>(E->IgnoreParenImpCasts());
    return DRE ? dyn_cast<ParmVarDecl>(DRE->getDecl()) : nullptr;
  }
  /// The global lock a call is passed: '&lock' and nothing else, so that the
  /// lock a call takes is known here.
  const VarDecl *lockArg(Value A) const {
    auto G = A.getDefiningOp<cir::GetGlobalOp>();
    const VarDecl *V = G ? globalDecl(G) : nullptr;
    return isLockVar(V) ? V->getCanonicalDecl() : nullptr;
  }
  static bool before(const VarDecl *A, const VarDecl *B) {
    return A->getLocation().getRawEncoding() < B->getLocation().getRawEncoding() ||
           (A->getLocation() == B->getLocation() && A < B);
  }
  static bool isHeld(ArrayRef<const VarDecl *> H, const VarDecl *L) {
    return llvm::is_contained(H, L);
  }
  static void addLock(SmallVectorImpl<const VarDecl *> &H, const VarDecl *L) {
    if (!isHeld(H, L))
      H.insert(llvm::lower_bound(H, L, before), L);
  }
  static std::string lockName(const VarDecl *L) {
    return "'" + L->getNameAsString() + "'";
  }
  /// A lock one set holds and the other does not.
  static const VarDecl *differ(ArrayRef<const VarDecl *> A, ArrayRef<const VarDecl *> B) {
    for (const VarDecl *L : A)
      if (!isHeld(B, L))
        return L;
    for (const VarDecl *L : B)
      if (!isHeld(A, L))
        return L;
    return nullptr;
  }
  static constexpr const char *LockOnlyGlobal =
      "a lock is taken or given back only as '&lock' of a global lock";

  /// D is read, written or has its address taken here.
  void guardedUse(const NamedDecl *D) {
    if (LocksOff)
      return;
    for (const Decl *R : D->redecls()) {
      if (R->hasAttr<PtGuardedByAttr>())
        return fail("'" + D->getNameAsString() + "' is '_Pt_guarded_by', which has no "
                    "rule yet; keep the data in a global marked '_Guarded_by'");
      for (const auto *G : R->specific_attrs<GuardedByAttr>())
      for (const Expr *GA : G->args()) {
        const VarDecl *L = namedLock(GA);
        if (!L)
          return fail("'" + D->getNameAsString() + "' is guarded by something that is "
                      "not a global lock, which has no rule yet; guard it with a "
                      "global lock");
        if (!isHeld(S->Held, L))
          return fail("'" + D->getNameAsString() + "' is guarded by " + lockName(L) +
                      ", which is not held here; call 'mutex_lock(&" +
                      L->getNameAsString() + ")' first");
      }
    }
  }
  /// A member access of a field that may be guarded. By name: CIR's member
  /// index is not the field's when bit-fields share storage, and then the
  /// storage's name is no field's, so such a struct with a guarded field fails.
  void guardedMember(cir::GetMemberOp M) {
    const RecordDecl *RD = recordOf(pointee(M.getAddr().getType()));
    if (!RD || LocksOff)
      return;
    for (const FieldDecl *F : RD->fields())
      if (!M.getName().empty() && F->getName() == M.getName())
        return guardedUse(F);
    for (const FieldDecl *F : RD->fields())
      if (F->hasAttr<GuardedByAttr>() || F->hasAttr<PtGuardedByAttr>())
        return fail("'" + F->getNameAsString() + "' is guarded by a lock, and this "
                    "part of its struct has no rule yet; make it a field of its own "
                    "that is not a bit-field");
  }

  /// The lock attributes of a function, as the global locks a call to it (or
  /// its own body, with Args empty) names. Fails if one cannot be known.
  struct LockAttrs {
    SmallVector<const VarDecl *, 2> Requires, Acquires, Releases;
  };
  std::optional<LockAttrs> lockAttrs(const FunctionDecl *F, const Twine &Name,
                                     std::optional<mlir::OperandRange> Args) {
    LockAttrs Out;
    auto Fail = [&](const Twine &M) {
      fail(M);
      return std::nullopt;
    };
    // A parameter is the lock its call passes; in the function's own body it
    // is unknown, so nothing it guards can be reached (guards are globals).
    auto Resolve = [&](const Expr *E, SmallVectorImpl<const VarDecl *> &To,
                       bool OwnRequires) -> bool {
      if (const VarDecl *G = namedLock(E)) {
        addLock(To, G);
        return true;
      }
      if (const ParmVarDecl *P = namedParam(E)) {
        if (!Args) {
          if (OwnRequires)
            return true;
          fail(LockOnlyGlobal);
          return false;
        }
        unsigned I = P->getFunctionScopeIndex();
        if (const VarDecl *G = I < Args->size() ? lockArg((*Args)[I]) : nullptr) {
          addLock(To, G);
          return true;
        }
      }
      fail(LockOnlyGlobal);
      return false;
    };
    for (const FunctionDecl *D : F->redecls()) {
      if (D->hasAttr<TryAcquireCapabilityAttr>())
        return Fail("'" + Name + "' may or may not take a lock, which has no rule yet; "
                    "take it with a function that always does");
      for (const auto *A : D->specific_attrs<RequiresCapabilityAttr>()) {
        if (A->isShared())
          return Fail("'" + Name + "' needs a lock held shared, which has no rule yet");
        for (const Expr *E : A->args())
          if (!Resolve(E, Out.Requires, true))
            return std::nullopt;
      }
      for (const auto *A : D->specific_attrs<AcquireCapabilityAttr>()) {
        if (A->isShared() || !A->args_size())
          return Fail("'" + Name + "' takes a lock in a way that has no rule yet; "
                      "say which global lock it takes, as in '_Acquires(&lock)'");
        for (const Expr *E : A->args())
          if (!Resolve(E, Out.Acquires, false))
            return std::nullopt;
      }
      for (const auto *A : D->specific_attrs<ReleaseCapabilityAttr>()) {
        if (A->isShared() || !A->args_size())
          return Fail("'" + Name + "' gives back a lock in a way that has no rule yet; "
                      "say which global lock it gives back, as in '_Releases(&lock)'");
        for (const Expr *E : A->args())
          if (!Resolve(E, Out.Releases, false))
            return std::nullopt;
      }
    }
    return Out;
  }
  /// A call: the locks it needs are held, and it takes and gives back the
  /// ones it says.
  void lockCall(const FunctionDecl *Callee, StringRef Name, mlir::OperandRange Args) {
    if (LocksOff)
      return;
    std::optional<LockAttrs> A = lockAttrs(Callee, Name, Args);
    if (!A)
      return;
    for (const VarDecl *L : A->Requires)
      if (!isHeld(S->Held, L))
        return fail("'" + Name + "' is called only with " + lockName(L) +
                    " held, and it is not held here; call 'mutex_lock(&" +
                    L->getNameAsString() + ")' first");
    for (const VarDecl *L : A->Releases) {
      if (!isHeld(S->Held, L))
        return fail("'" + Name + "' gives back " + lockName(L) +
                    ", which is not held here");
      // (blind attack 2026-11-29, g03: unlock, write through '&hits' the
      // caller passed, lock again.)
      if (isHeld(KeptHeld, L))
        return fail("'" + FD->getNameAsString() + "' requires " + lockName(L) +
                    ", so it keeps it for the whole call: its caller may have passed "
                    "it pointers to what the lock guards; give it back only in a "
                    "function marked '_Releases'");
      llvm::erase(S->Held, L);
    }
    for (const VarDecl *L : A->Acquires) {
      if (isHeld(S->Held, L))
        return fail(lockName(L) + " is already held here, so taking it again would "
                    "wait forever; give it back first");
      addLock(S->Held, L);
    }
  }

  bool syncType(mlir::Type T) const;
  bool intoLocal(Value V) const;
  void operation(mlir::Operation *Op);
  void call(cir::CallOp Op);
  void ret(cir::ReturnOp Op);
  void store(cir::StoreOp Op);
  void load(cir::LoadOp Op);
  void cast(cir::CastOp Op);
  void alloca_(cir::AllocaOp Op);
  void flow(mlir::Block *To, mlir::ValueRange Args, State St);
  void block(mlir::Block *B);
};

void FunctionCheck::flow(mlir::Block *To, mlir::ValueRange Args, State O) {
  if (Failed())
    return;
  for (auto [Arg, V] : llvm::zip(To->getArguments(), Args)) {
    Val *X = val(V);
    if (!X)
      continue;
    // '_Unchecked' on one path, so on all of them (an owner cannot become one).
    if ((X->K == Val::Raw || (val(Arg) && val(Arg)->K == Val::Raw)) &&
        X->K != Val::Owner && X->K != Val::Function && X->K != Val::Local) {
      Vals[Arg] = mk(Val::Raw);
      O.N.erase(Arg);
      continue;
    }
    Val NV = mk(Val::Pointer, Arg);
    Node NN;
    const Node *From = nullptr;
    switch (X->K) {
    case Val::OwnerOf:
      NN = borrow(V, true);
      From = node(O, V);
      Joined.insert(Arg);
      break;
    case Val::Pointer:
    case Val::Address:
      NV.K = X->K;
      From = node(O, X->Of);
      NN = borrow(X->Of, capable(From));
      break;
    case Val::Null:
    case Val::Static:
      if (X->ThreadLocal)
        return fail("the address of a '_Thread_local' variable is not kept: it ends with its thread, "
                  "and a pointer kept elsewhere could outlive it; use the variable by name");
      NN = plain(Node::Static);
      break;
    case Val::Owner:
      return fail("an owner flows through '?:', which has no rule; assign it in "
                  "an 'if' and an 'else'");
    case Val::Local:
    case Val::Function:
    case Val::Raw:
    case Val::View:
    case Val::ViewAt:
      return fail("this value flows through '?:', which has no rule");
    }
    if (From && From->K == Node::Static)
      NN = plain(Node::Static);
    if (From && From->K == Node::Dead)
      NN = *From;
    if (Val *Prev = val(Arg)) {
      if (Prev->K == Val::Address || NV.K == Val::Address)
        NV.K = Val::Address;
    }
    Vals[Arg] = NV;
    for (auto &KV : O.N)
      if (KV.second.Parent == Arg) {
        KV.second = Node();
        KV.second.Why = "the loop went round";
      }
    O.N[Arg] = NN;
  }
  // An owner known null on this path points to nothing, so it has no fields
  // that own anything ('if (x) free(_Take(x->q)); free(x);'). Applied to
  // every state that reaches a block, the first one too, so a block's state
  // does not change when the same path reaches it again.
  for (auto &KV : O.F)
    if (const Node *N = node(O, KV.first); N && N->K == Node::Own && N->Null) {
      KV.second = Fields();
      KV.second.AllEmpty = true;
    }
  auto It = In.find(To);
  if (It == In.end()) {
    In.try_emplace(To, std::move(O));
    Work.push_back(To);
    return;
  }
  State &Old = It->second;
  // Not joined: after the join a lock would be both held and not. (The block
  // keeps the first path's locks, and the last pass over the blocks meets this
  // path again and reports it.)
  if (const VarDecl *L = differ(Old.Held, O.Held))
    return fail(lockName(L) + " is held on some paths into here and not on others; "
                "lock and unlock it on every path");
  const State Was = Old;
  bool Changed = false;
  for (auto &KV : Was.N) {
    Value K = KV.first;
    const Node &X = KV.second;
    const Node *Y = node(O, K);
    if (!Y) {
      // (An owner that holds memory on the other path: remembered, so a
      // loop that declares it again reports what the last pass kept.)
      if (holds(X)) {
        Node J;
        J.Why = "it is not set on every path";
        J.Leaky = true;
        if (!J.sameAs(Old.N[K])) {
          Old.N[K] = J;
          Changed = true;
        }
        continue;
      }
      Old.N.erase(K);
      Changed = true;
      continue;
    }
    Node J;
    if (X.K == Node::Dead || Y->K == Node::Dead) {
      J.Why = X.K == Node::Dead ? X.Why : Y->Why;
      J.Tell = X.K == Node::Dead ? X.Tell : Y->Tell;
      // Freed on one path and still held on the other.
      J.Leaky = (X.K == Node::Dead && X.Leaky) || (Y->K == Node::Dead && Y->Leaky) ||
                (X.K == Node::Own && !X.Null) || (Y->K == Node::Own && !Y->Null);
    } else if (X.K == Node::Own && Y->K == Node::Own) {
      J = X;
      J.Null = X.Null && Y->Null;
      if (X.Made != Y->Made)
        J.Made = nullptr;
    } else if (X.sameAs(*Y)) {
      J = X;
      J.Capable = X.Capable && Y->Capable;
    } else if ((X.K == Node::Static && Y->K == Node::Borrow) ||
               (Y->K == Node::Static && X.K == Node::Borrow)) {
      // Static on one path, a borrow on the other ('s = c ? text_str(&e->msg)
      // : STR("")'): the borrow, still of the same field, since static memory
      // is in no field of anything; but no longer the very pointer its parent
      // is.
      J = X.K == Node::Static ? *Y : X;
      J.Same = false;
    } else if (X.K == Node::Borrow && Y->K == Node::Borrow) {
      SmallVector<Value, 8> AX = ancestors(Was, K), AY = ancestors(O, K);
      auto C = llvm::find_if(AX, [&](Value A) { return llvm::is_contained(AY, A); });
      if (C != AX.end()) {
        J = borrow(*C, X.Capable && Y->Capable);
        J.Tell.SetAt = X.Tell.SetAt;
      } else
        J.Why = "it points to different things on different paths";
    } else {
      J.Why = "it was moved on one path";
    }
    if (J.K != Node::Dead && (X.Untested || Y->Untested)) {
      J.Untested = true;
      J.UntestedBy = X.Untested ? X.UntestedBy : Y->UntestedBy;
    }
    Node &Cur = Old.N[K];
    if (!J.sameAs(Cur) || J.Capable != Cur.Capable || J.Untested != Cur.Untested) {
      Cur = J;
      Changed = true;
    }
  }
  for (auto &KV : O.N)
    if (!node(Was, KV.first) && holds(KV.second)) {
      Node J;
      J.Why = "it is not set on every path";
      J.Leaky = true;
      Old.N[KV.first] = J;
      Changed = true;
    }
  // A parent only one side knows: the nearest ancestor both know, or none.
  for (auto &KV : Old.N) {
    Node &N = KV.second;
    if (!N.Parent)
      continue;
    if (!node(Old, N.Parent)) {
      const Node *WN = node(Was, KV.first), *ON = node(O, KV.first);
      const State *From = WN && WN->Parent == N.Parent   ? &Was
                          : ON && ON->Parent == N.Parent ? &O
                                                         : nullptr;
      Value Up;
      if (From)
        for (Value A : ancestors(*From, KV.first))
          if (A != KV.first && node(Old, A)) {
            Up = A;
            break;
          }
      Changed = true;
      if (Up) {
        N.hang(Up);
      } else {
        N = Node();
        N.Why = "its source is gone";
        continue;
      }
    }
    if (const Node *P = node(Old, N.Parent); P && P->K == Node::Dead) {
      std::string Why = P->Why;
      Node::Story T = P->Tell;
      if (N.Tell.SetAt)
        T.SetAt = N.Tell.SetAt;
      N = Node();
      N.Why = Why;
      N.Tell = std::move(T);
      Changed = true;
    }
  }
  // Fields: only what every path says is empty.
  {
    llvm::DenseMap<Value, Fields> J;
    // (A variable declared on one path only keeps what that path knows.)
    for (auto &KV : Was.F)
      if (auto It = O.F.find(KV.first); It != O.F.end())
        J[KV.first] = Fields::join(KV.second, It->second);
      else
        J[KV.first] = KV.second;
    for (auto &KV : O.F)
      if (!Was.F.count(KV.first))
        J[KV.first] = KV.second;
    if (J.size() != Old.F.size())
      Changed = true;
    else
      for (auto &KV : J)
        if (auto It = Old.F.find(KV.first); It == Old.F.end() || !(It->second == KV.second))
          Changed = true;
    Old.F = std::move(J);
  }
  if (Changed)
    Work.push_back(To);
}

void FunctionCheck::alloca_(cir::AllocaOp Op) {
  Value V = Op.getResult();
  mlir::Type T = Op.getAllocaType();
  reparent(V);
  if (Op.isDynamic() && ownersIn(T))
    return fail("a variable-length array of owners has no rule");
  if (Vars.count(V) && Vars[V].Owned && lost(V, "when its block ends"))
    return;
  // A struct variable starts empty: its pointers are set before they are read.
  if (const RecordDecl *RD = recordOf(T); RD && !leaves(RD).empty()) {
    S->F[V] = Fields();
    S->F[V].AllEmpty = true;
  } else {
    S->F.erase(V);
  }
  for (auto &KV : S->N)
    if (KV.second.Parent == V) {
      KV.second = Node();
      KV.second.Why = "its variable's scope ended";
    }
  Var X;
  X.Name = Op.getName().str();
  X.Pointer = isPtr(T);
  const ParmVarDecl *Parm = nullptr;
  for (const ParmVarDecl *P : FD->parameters())
    if (!X.Name.empty() && P->getName() == X.Name)
      Parm = P;
  auto LIt = Locals.find(X.Name);
  // The variable this slot is for: by name, and by place when names repeat.
  const FileRules::Local *L = nullptr;
  if (LIt != Locals.end()) {
    unsigned Matches = 0;
    for (const FileRules::Local &C : LIt->second) {
      SourceManager &SM = R.Ctx.getSourceManager();
      bool At = false;
      for (SourceLocation VL : {C.VD->getLocation(), C.VD->getBeginLoc()}) {
        PresumedLoc PL = SM.getPresumedLoc(VL);
        Op.getLoc()->walk([&](mlir::Location Loc) {
          if (auto F = mlir::dyn_cast<mlir::FileLineColLoc>(Loc))
            At |= PL.isValid() && F.getLine() == PL.getLine() &&
                  F.getColumn() == PL.getColumn();
          return mlir::WalkResult::advance();
        });
      }
      if (At) {
        L = &C;
        ++Matches;
      }
    }
    if (Matches != 1) {
      L = LIt->second.size() == 1 && !Parm ? &LIt->second.front() : nullptr;
      if (!L && X.Pointer)
        return fail("cannot tell which '" + X.Name + "' this is; give it its own name");
    }
  }
  if (L) {
    X.VD = L->VD;
    X.Scope = L->Scope;
  } else if (Parm && LIt == Locals.end()) {
    X.VD = Parm;
  }
  if (X.Pointer) {
    if (X.Name == "__retval") {
      X.Owned = isOwned(FD->getReturnType());
      X.UncheckedResult = pointerKind(FD->getReturnType()) == "unchecked";
      X.Name.clear();
    } else if (X.VD && !X.VD->getType()->isPointerType()) {
      return fail("a pointer in an '_Atomic' or other wrapper has no rule");
    } else if (X.VD) {
      X.Owned = isOwned(X.VD->getType());
      if (!Parm || L)
        X.Capable = !X.VD->getType()->getPointeeType().isConstQualified();
    } else {
      return fail("a temporary holds a pointer, which has no rule; name it");
    }
    S->N.erase(V);
  } else {
    S->N[V] = plain(Node::Own);
    X.View = viewOf(T);
    if (X.View) {
      X.Temporary = !X.VD && X.Name != "__retval" && !Parm;
      if (Op.isDynamic())
        return fail("a '_View' is not kept in an array");
    }
  }
  if (X.View)
    for (mlir::Operation *U : V.getUsers())
      if (auto M = mlir::dyn_cast<cir::GetMemberOp>(U))
        for (const FieldDecl *F : viewPointers(X.View))
          if (F->getName() == M.getName()) {
            Value K = ViewFields.try_emplace({V.getAsOpaquePointer(), F},
                                             M.getResult()).first->second;
            reparent(K);
            S->N.erase(K);
            Var P;
            P.Name = X.Name + "." + F->getNameAsString();
            P.Scope = X.Scope;
            P.Pointer = true;
            P.Temporary = X.Temporary;
            P.Capable = !F->getType()->getPointeeType().isConstQualified();
            Vars[K] = P;
            Vals[M.getResult()] = mk(Val::Local, K);
          }
  Vars[V] = X;
  Vals[V] = mk(Val::Local, V);
}

void FunctionCheck::cast(cir::CastOp Op) {
  Value Src = Op.getSrc(), Res = Op.getResult();
  mlir::Type From = Src.getType(), To = Res.getType();
  using CK = cir::CastKind;
  CK K = Op.getKind();
  if (!isPtr(From) && !isPtr(To)) {
    return;
  }
  if (K == CK::ptr_to_bool) {
    if (!val(Src) || val(Src)->K != Val::Raw)
      base(Src, "test");
    return;
  }
  // An address as a number: nothing turns it back.
  if (K == CK::ptr_to_int) {
    if (!val(Src) || val(Src)->K != Val::Raw)
      base(Src, "used");
    return;
  }
  if (K == CK::array_to_ptrdecay) {
    Val *V = val(Src);
    if (!V)
      return fail("this value has no ownership rule");
    if (V->K == Val::Local) {
      Value Of = V->Of;
      setNode(Res, borrow(Of, true));
      Vals[Res] = mk(Val::Address, Res);
    } else {
      Val Copy = *V;
      Vals[Res] = Copy;
    }
    return;
  }
  if (K != CK::bitcast)
    return fail("this pointer conversion has no ownership rule");
  if (From != To && (mlir::isa<cir::FuncType>(pointee(From)) ||
                     mlir::isa<cir::FuncType>(pointee(To))) &&
      !(val(Src) && val(Src)->K == Val::Null) && !noProtoFunction(Src, To))
    return fail("a function pointer conversion has no ownership rule");
  Val *P = val(Src);
  if (!P)
    return fail("this value has no ownership rule");
  Val V = *P;
  mlir::Type F = pointee(From), T = pointee(To);
  if (V.K == Val::Null || V.K == Val::Function ||
      (V.K == Val::Raw && F == T)) {
    Vals[Res] = V;
    return;
  }
  auto Rename = [&](Val N) {
    if (Node *Old = node(Src)) {
      Node Copy = *Old;
      S->N.erase(Src);
      S->N[Res] = Copy;
    }
    Vals[Res] = N;
  };
  bool FromVoid = mlir::isa<cir::VoidType>(F), ToVoid = mlir::isa<cir::VoidType>(T);
  if (V.K == Val::Owner && FromVoid) {
    if (ownersIn(T) && !V.Zeroed)
      return fail("memory that will hold owners must start null; use 'calloc'");
    if (V.Typed)
      return fail("one allocation is given two types");
    Val N = mk(Val::Owner);
    N.Typed = true;
    N.Zeroed = V.Zeroed;
    P->Typed = true;
    return Rename(N);
  }
  auto OnlyFreed = [&] {
    return llvm::all_of(Res.getUsers(), [&](mlir::Operation *U) {
      auto C = mlir::dyn_cast<cir::CallOp>(U);
      if (C && C.isIndirect() && !ownersIn(F)) {
        const FunctionProtoType *P = calledThrough(C.getIndirectCall());
        unsigned I = 0;
        for (Value A : C.getArgOperands()) {
          if (A == Res && (!P || I >= P->getNumParams() || !isOwned(P->getParamType(I))))
            return false;
          ++I;
        }
        return true;
      }
      if (!C || !C.getCallee())
        return false;
      StringRef N = cName(*C.getCallee());
      // A function of this program that takes the bytes.
      const auto *Fn = dyn_cast_or_null<FunctionDecl>(
          Gen.getDeclForMangledName(*C.getCallee()));
      if (ours(Fn) && !ownersIn(F)) {
        unsigned I = 0;
        for (Value A : C.getArgOperands()) {
          if (A == Res && (I >= Fn->getNumParams() ||
                           !isOwned(Fn->getParamDecl(I)->getType())))
            return false;
          ++I;
        }
        return true;
      }
      // What realloc adds is not null.
      return N == "free" || (N == "realloc" && !ownersIn(F));
    });
  };
  if (ToVoid && OnlyFreed() && libraryRecord(F)) {
    const Node *N = node(Src);
    if (Val *X = val(Src); (!N || !N->Made) && X && X->Of)
      N = node(X->Of);
    if (N && N->K == Node::Own && N->Made)
      return fail("this was made by '" + N->Made->Name + "', so '" +
                  N->Made->Closers[0] + "' must free it, not 'free'");
    // Read as an instruction to call fclose until 2026-11-30 (FFmpeg demo).
    std::string What = "this";
    if (auto RT = mlir::dyn_cast<cir::RecordType>(F); RT && RT.getName())
      What = "this '" + RT.getName().getValue().str() + "'";
    return fail("the library made " + What + ", so only the library's own "
                "function frees it, not 'free' (as a FILE is closed by "
                "'fclose')");
  }
  if (ToVoid && OnlyFreed()) {
    if (V.K == Val::Owner)
      return Rename(mk(Val::Owner));
    if (V.K == Val::OwnerOf) {
      setNode(Res, borrow(Src, true));
      Vals[Res] = mk(Val::OwnerOf, V.Of);
      return;
    }
    Vals[Res] = V;
    return;
  }
  // Two definitions of one struct (C23): one type, if written the same way.
  auto SameStruct = [&] {
    auto RF = mlir::dyn_cast<cir::RecordType>(F), RT = mlir::dyn_cast<cir::RecordType>(T);
    if (!RF || !RT || !RF.getName() || !RT.getName())
      return false;
    auto IF = Records.find(RF.getName().getValue()), IT = Records.find(RT.getName().getValue());
    return IF != Records.end() && IT != Records.end() &&
           safec::sameStructWritten(IF->second, IT->second);
  };
  if (F == T || SameStruct()) {
    if (V.K == Val::Owner)
      return Rename(V);
    if (V.K == Val::OwnerOf) {
      setNode(Res, borrow(Src, true));
      Vals[Res] = mk(Val::OwnerOf, V.Of);
      return;
    }
    Vals[Res] = V;
    return;
  }
  // Nothing turns a 'void *' back into a struct but an '__unsafe' function.
  bool Bytes = !mlir::isa<cir::RecordType>(F) || (ToVoid && !libraryRecord(F));
  if (!ownersIn(F) && !ownersIn(T) && Bytes && !mlir::isa<cir::RecordType>(T) &&
      V.K != Val::Owner) {
    if (V.K == Val::Local) {
      if (Vars.lookup(V.Of).Pointer)
        return fail("the address of a pointer variable has no rule");
      setNode(Res, borrow(V.Of, true));
      Vals[Res] = mk(Val::Address, Res);
    } else if (V.K == Val::OwnerOf) {
      setNode(Res, borrow(Src, true));
      Vals[Res] = mk(Val::Pointer, Res);
    } else {
      Vals[Res] = V;
    }
    return;
  }
  fail("a pointer conversion between different types has no ownership rule; "
       "convert it in a small function marked '__unsafe'");
}

void FunctionCheck::load(cir::LoadOp Op) {
  Value Addr = Op.getAddr(), Res = Op.getResult();
  mlir::Type T = Res.getType();
  Val *V = val(Addr);
  if (!V)
    return fail("a load from a value with no ownership rule");
  if (V->K == Val::Local) {
    Value A = V->Of;
    const Var &X = Vars[A];
    if (X.View) {
      Vals[Res] = mk(Val::View);
      return;
    }
    if (!X.Pointer) {
      if (ownersIn(T))
        return fail("this copies a struct that owns memory; pass a pointer to it");
      return;
    }
    if (const auto *P = dyn_cast_or_null<ParmVarDecl>(X.VD);
        P && R.changesView(P->getType())) {
      Vals[Res] = mk(Val::ViewAt, Fn.getArgument(P->getFunctionScopeIndex()));
      return;
    }
    reparent(Res);
    Node *N = node(A);
    if (!N)
      return fail(nameOf(A) + " may be unset here");
    if (markedUnchecked(A)) {
      Vals[Res] = mk(Val::Raw);
      return;
    }
    if (N->K == Node::Static) {
      S->N[Res] = plain(Node::Static);
      Vals[Res] = mk(Val::Pointer, Res);
      return;
    }
    if (X.Owned) {
      untested(A, Res, nameOf(A));
      if (Failed())
        return;
    }
    // '_Take(p)' of an owner variable: the value moves out, and p is null.
    if (X.Owned && N->K == Node::Own) {
      bool Take = false;
      for (mlir::Operation *Q = Op->getNextNode(); Q; Q = Q->getNextNode()) {
        if (auto St = mlir::dyn_cast<cir::StoreOp>(Q); St && St.getAddr() == Op.getAddr()) {
          auto C = St.getValue().getDefiningOp<cir::ConstantOp>();
          Take = C && C.isNullPtr();
          break;
        }
        if (!mlir::isa<cir::ConstantOp>(Q))
          break;
      }
      if (Take) {
        bool Null = N->Null;
        const Maker *Made = N->Made;
        // (Null now, which the nullability analysis may not know: see store.)
        bool Untested = N->Untested;
        std::string UntestedBy = N->UntestedBy;
        killDescendants(A, "'_Take'" + here());
        reparent(Res);
        S->N[Res] = plain(Node::Own);
        S->N[Res].Null = Null;
        S->N[Res].Made = Made;
        S->N[A] = plain(Node::Own);
        S->N[A].Null = true;
        S->N[A].Untested = Untested;
        S->N[A].UntestedBy = UntestedBy;
        Val V = mk(Val::Owner);
        V.Typed = true;
        V.Took = true;
        Vals[Res] = V;
        return;
      }
    }
    Node New;
    if (N->K == Node::Dead)
      New = *N;
    else
      New = borrow(A, X.Owned ? true : N->Capable);
    New.Same = New.K == Node::Borrow;
    S->N[Res] = New;
    Vals[Res] = X.Owned ? mk(Val::OwnerOf, A) : mk(Val::Pointer, Res);
    return;
  }
  std::optional<Value> B = base(Addr, "read");
  if (!B)
    return;
  if (!isPtr(T)) {
    if (ownersIn(T))
      return fail("this copies a struct that owns memory; pass a pointer to it");
    return;
  }
  if (holdsFunction(T) ? calledThrough(Res) != nullptr : markedUnchecked(Addr)) {
    if (!holdsFunction(T)) {
      Vals[Res] = mk(Val::Raw);
      return;
    }
    setNode(Res, plain(Node::Static));
    Vals[Res] = mk(Val::Pointer, Res);
    return;
  }
  const ParmVarDecl *Args = staticTable(Addr);
  if (inStaticField(Addr) || (V->K == Val::Static && V->Table) ||
      (Args && FileRules::pointsToStatic(Args->getType()))) {
    setNode(Res, plain(Node::Static));
    Vals[Res] = mk(Val::Pointer, Res);
    return;
  }
  if (isStaticBase(B)) {
    // stdin, stdout, stderr and main's arguments live as long as the program.
    std::string G = Globals.lookup(Addr);
    bool Chars = mlir::isa<cir::IntType>(pointee(T)) &&
                 mlir::cast<cir::IntType>(pointee(T)).getWidth() == 8;
    if (G == "__stdinp" || G == "__stdoutp" || G == "__stderrp" || G == "stdin" ||
        G == "stdout" || G == "stderr" || (FD->isMain() && Chars)) {
      setNode(Res, plain(Node::Static));
      Vals[Res] = mk(Val::Pointer, Res);
      return;
    }
    return fail("a pointer loaded from static data has no rule");
  }
  if (auto M = Addr.getDefiningOp<cir::GetMemberOp>())
    if (libraryRecord(pointee(M.getAddr().getType())) &&
        !typesRecord(pointee(M.getAddr().getType())))
      return fail("a pointer in a library's struct has no rule; a types file can "
                  "describe its fields (safe-c-docs/types.md)");
  if (ownerOutValue(Addr)) {
    Value P = Addr.getDefiningOp<cir::LoadOp>().getAddr();
    untested(P, Res, "'*" + Vars.lookup(P).Name + "'");
    if (Failed())
      return;
  }
  // Read, then null stored to the same place: a move out of it ('_Take').
  bool Take = false;
  for (mlir::Operation *Q = Op->getNextNode(); Q; Q = Q->getNextNode()) {
    if (auto St = mlir::dyn_cast<cir::StoreOp>(Q); St && St.getAddr() == Addr) {
      auto C = St.getValue().getDefiningOp<cir::ConstantOp>();
      Take = C && C.isNullPtr();
      break;
    }
    if (!mlir::isa<cir::ConstantOp>(Q))
      break;
  }
  if (Take) {
    mutate(*B, "'_Take'" + here(), "'_Take'", "'_Take'");
    if (Failed())
      return;
    setNode(Res, plain(Node::Own));
    Val N = mk(Val::Owner);
    N.Typed = true;
    N.Took = true;
    Vals[Res] = N;
    return;
  }
  bool Cap = capable(node(*B));
  setNode(Res, borrow(*B, Cap));
  Vals[Res] = mk(Val::Pointer, Res);
}

/// The pointer variable A now points into what P names.
void FunctionCheck::assignBorrow(Value A, Value P, bool Cap) {
  Var X = Vars[A];
  reparent(A);
  S->N.erase(A);
  // Hang off a named variable, not off a temporary that will be reused.
  // (Still inside the field of it that the last temporary was.)
  int Field = -1;
  mlir::Type Record;
  while (P) {
    Node *N = node(P);
    bool Temp = !Vars.count(P) && N && N->K == Node::Borrow && N->Parent;
    if (P != A && !Temp)
      break;
    if (P == A || !N || !N->Same) {
      Field = Temp && P != A ? N->Field : -1;
      Record = Field >= 0 ? N->Record : mlir::Type();
    }
    P = N ? N->Parent : Value();
  }
  if (!P)
    return fail("this would make " + nameOf(A) + " borrow from itself");
  // A variable may not be pointed to from outside its block.
  Value Root = rootOf(*S, P);
  auto RIt = Vars.find(Root);
  if (RIt != Vars.end() && !RIt->second.Pointer && !X.Temporary) {
    const Var &RV = RIt->second;
    if (StringRef(X.Name).starts_with("__retval") || X.Name.empty())
      return fail("this returns a pointer to " + nameOf(Root) +
                  ", which ends with the function");
    if (RV.Scope.empty() || X.Scope.empty())
      return fail(nameOf(A) + " points to a variable or temporary with no known "
                              "block");
    if (!StringRef(X.Scope).starts_with(RV.Scope))
      return fail(nameOf(A) + " outlives " + nameOf(Root) +
                  ", which it would point to; declare " + nameOf(Root) +
                  " in the same block or an outer one");
  }
  S->N[A] = borrow(P, Cap);
  if (S->N[A].K == Node::Borrow) {
    S->N[A].Field = Field;
    S->N[A].Record = Record;
  }
}

void FunctionCheck::store(cir::StoreOp Op) {
  Value V = Op.getValue(), D = Op.getAddr();
  mlir::Type T = V.getType();
  Val *DV = val(D);
  if (!DV)
    return fail("a store to a value with no ownership rule");
  if (ownerOutValue(V)) {
    std::string P = Vars.lookup(V.getDefiningOp<cir::LoadOp>().getAddr()).Name;
    return fail("'" + P + "' is an owner out parameter, which is not copied; use '*" +
                P + "', or pass '" + P + "' on to another owner out parameter");
  }
  if (DV->K == Val::Local) {
    Value A = DV->Of;
    Var X = Vars[A];
    if (isa_and_nonnull<ParmVarDecl>(X.VD) && !FD->isMain() &&
        FileRules::pointsToStatic(X.VD->getType()) &&
        !mlir::isa<mlir::BlockArgument>(V))
      return fail(nameOf(A) + " keeps the array it was given; use an index");
    if (X.View)
      return assignView(A, V);
    if (fixedPart(D) || fixedPart(A))
      return fail("a '_View' with several pointers keeps them while it is behind a "
                  "pointer; only its numbers change, or pass the pointer to change");
    if (!X.Pointer) {
      if (ownersIn(T)) {
        auto C = V.getDefiningOp<cir::ConstantOp>();
        if (!C || !constantOk(C.getValue(), T))
          return fail("this copies a struct that owns memory; fill it field by "
                      "field");
        killDescendants(A, "it was overwritten" + here());
        setFields(A, {}, true);
      }
      return;
    }
    if (auto BA = mlir::dyn_cast<mlir::BlockArgument>(V);
        BA && BA.getOwner()->isEntryBlock()) {
      if (const auto *P = dyn_cast_or_null<ParmVarDecl>(X.VD);
          P && R.changesView(P->getType())) {
        S->N[A] = plain(Node::Static);
        return;
      }
      Node *N = node(V);
      if (!N)
        return fail("this parameter has no ownership rule");
      S->F[A] = Fields();
      if (X.Owned) {
        S->N.erase(V);
        S->N[A] = plain(Node::Own);
      } else if (markedUnchecked(A)) {
        S->N[A] = plain(Node::Static);
      } else if (N->K == Node::Static) {
        S->N[A] = plain(Node::Static);
      } else {
        bool Cap = N->Capable;
        S->N[A] = borrow(V, Cap);
      }
      return;
    }
    if (ownerOutVar(A))
      return fail(nameOf(A) + " is an owner out parameter, which keeps the address it "
                  "was given; assign to '*" + X.Name + "' instead");
    if (X.VD && X.VD->getType()->isFunctionPointerType()) {
      if (!val(V) || val(V)->K != Val::Null)
        functionArgument(V, FileRules::pointedProto(X.VD->getType()));
      reparent(A);
      S->N[A] = plain(Node::Static);
      return;
    }
    if (markedUnchecked(A)) {
      toUnchecked(V);
      reparent(A);
      S->N[A] = plain(Node::Static);
      return;
    }
    if (const auto *P = dyn_cast_or_null<ParmVarDecl>(X.VD);
        P && R.changesView(P->getType()))
      return fail("a parameter that may change a '_View' is not assigned");
    Val *XV = val(V);
    if (!XV)
      return fail("a pointer value with no ownership rule");
    Val SV = *XV;
    S->F[A] = Fields();
    if (X.Owned) {
      if (SV.K == Val::Owner && SV.Zeroed)
        setFields(A, {}, true);
      if (lost(A, "when it is given another value" + here()))
        return;
      bool Null = XV->K == Val::Null;
      const Node *VN = node(V);
      const Maker *Made = VN && VN->K == Node::Own ? VN->Made : nullptr;
      takeOwner(V, "moved");
      if (Failed())
        return;
      killDescendants(A, "its owner was given another value" + here());
      // Null now ('_Take(x)' stores it), which the nullability analysis may
      // not know: still untested.
      bool Untested = Null && node(A) && node(A)->Untested;
      std::string UntestedBy = Untested ? node(A)->UntestedBy : "";
      S->N[A] = plain(Node::Own);
      S->N[A].Null = Null;
      S->N[A].Made = Made;
      S->N[A].Untested = Untested;
      S->N[A].UntestedBy = UntestedBy;
      return;
    }
    if (SV.K == Val::Static && SV.ThreadLocal)
      return fail("the address of a '_Thread_local' variable is not kept: it ends with its thread, "
                  "and a pointer kept elsewhere could outlive it; use the variable by name");
    if (SV.K == Val::Null || SV.K == Val::Static) {
      reparent(A);
      S->N[A] = plain(Node::Static);
      return;
    }
    if (SV.K == Val::Function)
      return fail("a function pointer has no ownership rule");
    if (SV.K == Val::Owner) {
      // Written '_Owned' but read as a plain pointer: a string result kept
      // in a variable that does not say it holds one (usability round 2:
      // 'char *_Owned _Nullable copy = strdup(s)').
      if (X.VD && (isOwned(X.VD->getType()) ||
                   (X.VD->getTypeSourceInfo() &&
                    isOwned(X.VD->getTypeSourceInfo()->getType()))))
        return fail(nameOf(A) + " is '_Owned', but as a local 'char *' it is "
                    "a buffer with bounds, and the value is converted on the way "
                    "in, which loses the owner; for a string (strdup, asprintf) "
                    "declare it 'char *_Owned _Nullable __null_terminated'");
      return fail("the result is an owner; keep it in an '_Owned' variable");
    }
    std::optional<Value> B = base(V, "copy");
    if (!B)
      return;
    if (isStaticBase(B)) {
      reparent(A);
      S->N[A] = plain(Node::Static);
      return;
    }
    bool Cap = capable(node(*B)) && X.Capable;
    Value P = SV.K == Val::OwnerOf ? SV.Of : *B;
    return assignBorrow(A, P, Cap);
  }
  if (!isPtr(T)) {
    std::optional<Value> B = base(D, "write");
    if (!B)
      return;
    // Static data reached through a pointer is read only: main's argv and
    // envp strings, which any thread may be handed (round 8: y88-y92). A
    // global is written by its name, where its own rules apply.
    if (isStaticBase(B) && !namedGlobal(D))
      return fail("this writes static data through a pointer, which any thread "
                  "may hold; write the global by its name, or copy it first");
    if (ownersIn(T))
      return fail("this copies a struct that owns memory; move its fields one by "
                  "one");
    return;
  }
  if (holdsFunction(T) || markedUnchecked(D)) {
    if (!base(D, "write"))
      return;
    if (!holdsFunction(T))
      return toUnchecked(V);
    // Null is any function pointer's ('z_stream s = {0};' clears zalloc).
    if (val(V) && val(V)->K == Val::Null)
      return;
    const FunctionProtoType *Formal = protoAt(D);
    if (!Formal)
      return fail("a function pointer is stored where its type is not known");
    functionArgument(V, Formal);
    return;
  }
  if (inStaticField(D)) {
    if (!base(D, "write"))
      return;
    if (!isStatic(V))
      fail("a '_Static' field holds only literals and the addresses of globals");
    return;
  }
  // The null half of '_Take'.
  Val *XV = val(V);
  if (XV && XV->K == Val::Null)
    for (mlir::Operation *Q = Op->getPrevNode(); Q; Q = Q->getPrevNode()) {
      if (auto L = mlir::dyn_cast<cir::LoadOp>(Q); L && L.getAddr() == D) {
        Val *LV = val(L.getResult());
        if (LV && LV->K == Val::Owner) {
          if (auto Pl = place(D))
            S->F[Pl->first].set(Pl->second, true);
          return;
        }
        break;
      }
      if (!mlir::isa<cir::ConstantOp>(Q))
        break;
    }
  // An owning field that may hold something is not given another value.
  if (auto Pl = place(D)) {
    auto FIt = S->F.find(Pl->first);
    if (((fieldOf(D) && pointerKind(fieldOf(D)->getType()) == "owned") ||
         (ownerOutValue(D) && Pl->second.empty())) &&
        (FIt == S->F.end() || !FIt->second.empty(Pl->second)))
      return fail(pathName(Pl->first, Pl->second) +
                  " may still own memory when it is given another value; free it "
                  "first (free(_Take(...))), or move it out with '_Take'");
    S->F[Pl->first].set(Pl->second, XV && XV->K == Val::Null);
  }
  takeOwner(V, "stored");
  if (Failed())
    return;
  if (ownerOutValue(D))
    if (Node *N = node(D.getDefiningOp<cir::LoadOp>().getAddr()))
      N->Untested = false;
  std::optional<Value> B = base(D, "write");
  if (!B)
    return;
  if (!*B)
    return fail("an owner is stored in static data, which has no rule");
  mutate(*B, "a store" + here(), "this store", "the store");
}

void FunctionCheck::call(cir::CallOp Op) {
  Value Res = Op->getNumResults() ? Op->getResult(0) : Value();
  for (Value A : Op.getArgOperands()) {
    auto Errno =
        mlir::dyn_cast_or_null<cir::CallOp>(addrRoot(A).getDefiningOp());
    if (isPtr(A.getType()) && Errno && Errno.getCallee() &&
        errnoFunction(cName(*Errno.getCallee())))
      return fail("errno's address is not passed: Safe C keeps what it knows "
                  "across a call that sets errno, and a pointer into errno "
                  "would change it; use 'errno' by name");
  }
  // A library function that only reads its arguments ('pure' or 'const', or
  // a string builtin such as strcmp) cannot reuse getenv's buffer, so a
  // pointer into it lives on (usability round 2026-11-30: 'v && (strcmp(v,
  // "1") == 0 || strcmp(v, "true") == 0)' was rejected).
  const bool ReadsOnly = [&] {
    if (Op.isIndirect() || !Op.getCallee())
      return false;
    const auto *FD =
        dyn_cast_or_null<FunctionDecl>(Gen.getDeclForMangledName(*Op.getCallee()));
    if (!FD || R.mine(FD))
      return false;
    if (FD->hasAttr<PureAttr>() || FD->hasAttr<ConstAttr>())
      return true;
    switch (FD->getBuiltinID()) {
    case Builtin::BIstrlen: case Builtin::BIstrcmp:
    case Builtin::BIstrncmp: case Builtin::BImemcmp: case Builtin::BIstrchr:
    case Builtin::BIstrrchr: case Builtin::BIstrstr: case Builtin::BImemchr:
    case Builtin::BIstrspn: case Builtin::BIstrcspn: case Builtin::BIstrpbrk:
      return true;
    default:
      return false;
    }
  }();
  SmallVector<Value, 4> Expiring;
  if (!ReadsOnly)
    for (Value T : Temporaries)
      if (T != Res && node(T))
        Expiring.push_back(T);
  for (Value T : Expiring) {
    bool Here = llvm::any_of(Op.getArgOperands(), [&](Value A) {
      Val *V = val(A);
      return A == T || (V && V->Of && isAncestor(*S, T, V->Of));
    });
    if (!Here) {
      killDescendants(T, "a later call, which may reuse the library's buffer");
      kill(T, "a later call, which may reuse the library's buffer");
    }
  }
  Used.assign(Expiring.begin(), Expiring.end());
  // A call through a pointer: the rules read a signature, never a body, and a
  // function passed as that parameter has the same one.
  const FunctionProtoType *Through = nullptr;
  std::string PointerName;
  // A function without a prototype is called through a cast of its address:
  // that is a call by name.
  StringRef NoProto;
  if (Op.isIndirect())
    if (cir::FuncOp F = noProtoFunction(Op.getIndirectCall(),
                                        Op.getIndirectCall().getType()))
      NoProto = F.getSymName();
  if (Op.isIndirect() && NoProto.empty()) {
    Through = calledThrough(Op.getIndirectCall());
    if (!Through || !R.marks(Through))
      return fail("a call through a function pointer has no ownership rule unless the "
                  "pointer is a variable or a field; call the function by name");
    PointerName = "the function pointer";
  }
  StringRef Sym = Through ? StringRef() : !NoProto.empty() ? NoProto : *Op.getCallee();
  StringRef Name = Through ? StringRef(PointerName) : cName(Sym);
  const auto *Callee =
      Through ? nullptr
              : dyn_cast_or_null<FunctionDecl>(Gen.getDeclForMangledName(Sym));
  // The program's redeclaration that gives a library function its contract
  // is the one the call is checked against.
  bool Contracted = false; // a types file's declaration, believed
  if (Callee)
    for (const FunctionDecl *D : Callee->redecls())
      if (const FunctionDecl *Prev = D->getPreviousDecl(); Prev && R.addsContract(D, Prev)) {
        Callee = D;
        Contracted = true;
        break;
      }
  if (Callee) {
    lockCall(Callee, Name, Op.getArgOperands());
    if (Failed())
      return;
  }
  // A builtin (wcslen) given a contract by a types file is read the same way.
  // '_Until_next_call' is read as the C library's getenv is, wherever it is.
  const bool Ours =
      (Through || ours(Callee) || Contracted) && !FileRules::untilNextCall(Callee);
  Lib K0 = Ours ? Lib::None : libraryContract(Name);
  unsigned FreeArg = 0;
  std::string FreeFamily = libName(Name).str();
  SmallVector<std::string, 2> Closers;
  if (!Ours && Callee && K0 == Lib::None)
    K0 = R.attrContract(Callee, FreeArg, Closers, FreeFamily);
  // The program's own declaration may name the free function too
  // ('malloc(av_frame_free, 1)' in a types file).
  if (Ours && Callee) {
    unsigned Unused = 0;
    std::string UnusedFamily;
    R.attrContract(Callee, Unused, Closers, UnusedFamily);
  }
  if (Closers.empty() && !tableCloser(Name).empty())
    Closers.push_back(tableCloser(Name).str());
  const int OutArg = K0 == Lib::EndOut ? 1 : K0 == Lib::OwnerOut ? 0 : -1;
  auto NumParams = [&] {
    return Through ? Through->getNumParams() : Callee->getNumParams();
  };
  auto ParamType = [&](unsigned I) {
    return Through ? Through->getParamType(I) : Callee->getParamDecl(I)->getType();
  };
  mlir::OperandRange Args = Op.getArgOperands();
  bool ResPtr = Res && isPtr(Res.getType());
  // A call that may change a struct's fields: what was known of them is not.
  // One whose parameter is '_Empties' leaves them empty. (A library function
  // does not set this program's owning fields: writing over pointers is not
  // allowed it.)
  if (Ours) {
    SmallVector<std::pair<Value, Fields::Path>, 2> Emptied;
    for (auto [I, A] : llvm::enumerate(Args)) {
      if (!isPtr(A.getType()))
        continue;
      QualType PT = (Ours && I < NumParams()) ? ParamType(I) : QualType();
      if (!PT.isNull() && PT->isPointerType() &&
          (PT->getPointeeType().isConstQualified() || isOwned(PT)))
        continue;
      Val *V = val(A);
      if (V && (V->K == Val::Owner || V->K == Val::Null || V->K == Val::Static))
        continue;
      auto Pl = placeOf(A);
      if (Pl && !PT.isNull() && pointerKind(PT) == "empties") {
        Emptied.push_back(*Pl);
        continue;
      }
      if (Pl) {
        setFields(Pl->first, Pl->second, false);
        continue;
      }
      // Something else that reaches them.
      Value From = V && V->Of ? V->Of : Value();
      if (!From || !node(From))
        continue;
      Value Root = rootOf(*S, From);
      SmallVector<Value, 4> Gone;
      for (auto &KV : S->F)
        if (node(KV.first) && rootOf(*S, KV.first) == Root)
          Gone.push_back(KV.first);
      for (Value G : Gone)
        S->F[G] = Fields();
    }
    for (auto &E : Emptied)
      setFields(E.first, E.second, true);
  }
  if (!Ours)
    for (Value A : Args)
      if (viewOf(A.getType()))
        return fail("a '_View' is passed only to functions of this program");
  for (auto [I, A] : llvm::enumerate(Args)) {
    if (!isPtr(A.getType()))
      continue;
    Val *V = val(A);
    if (!V)
      return fail("this argument has no ownership rule");
    if (int(I) == OutArg && (V->K == Val::Local || V->K == Val::Null))
      continue;
    if (Ours && I < NumParams() && FileRules::ownerOut(ParamType(I))) {
      ownerOutArgument(A, ParamType(I), Name);
      if (Failed())
        return;
      continue;
    }
    // 'p' is never copied: a copy would change '*p' unseen.
    if (ownerOutValue(A)) {
      std::string P = Vars.lookup(A.getDefiningOp<cir::LoadOp>().getAddr()).Name;
      return fail("'" + P + "' is an owner out parameter, which is passed on only as "
                  "another owner out parameter; pass '*" + P + "' to lend what it holds");
    }
    if (Ours && I < NumParams() && pointerKind(ParamType(I)) == "static") {
      if (!isStatic(A))
        return fail("this parameter is '_Static': a literal or the address of a "
                    "global");
      continue;
    }
    if (Ours && I < NumParams() && pointerKind(ParamType(I)) == "unchecked") {
      toUnchecked(A);
      if (Failed())
        return;
      continue;
    }
    if (Ours && I < NumParams() && FileRules::pointsToStatic(ParamType(I))) {
      auto L = A.getDefiningOp<cir::LoadOp>();
      const ParmVarDecl *Args = staticTable(A);
      if (!L || !Args || (FD->isMain() && !isStatic(A)))
        return fail("this takes main's arguments, or a parameter of the same type");
    }
    // What the callee puts there is any pointer, so nothing else may be there.
    if (Ours && I < NumParams() && FileRules::pointsToUnchecked(ParamType(I))) {
      auto L = A.getDefiningOp<cir::LoadOp>();
      auto P = L ? Vars.find(L.getAddr()) : Vars.end();
      bool HandedOn = P != Vars.end() && isa_and_nonnull<ParmVarDecl>(P->second.VD) &&
                      FileRules::pointsToUnchecked(P->second.VD->getType());
      if (V->K != Val::Null && !HandedOn &&
          !(V->K == Val::Local && Vars.lookup(V->Of).Pointer && markedUnchecked(V->Of)))
        return fail("this takes the address of an '_Unchecked' variable");
      if (V->K == Val::Local)
        continue;
    }
    if (V->K == Val::Local && Vars.lookup(V->Of).Pointer)
      return fail("the address of a pointer variable is passed, which has no rule; "
                  "pass the struct that holds the pointer, or return the pointer");
    if (V->K == Val::Function || mlir::isa<cir::FuncType>(pointee(A.getType()))) {
      const FunctionProtoType *Formal =
          I < (Through || Callee ? NumParams() : 0)
              ? FileRules::pointedProto(ParamType(I))
              : nullptr;
      if (V->K == Val::Null && Formal)
        continue;
      if (!Formal || !(Ours || K0 == Lib::Callback || K0 == Lib::InsideSecond))
        return fail("a function passed here has no ownership rule");
      functionArgument(A, Formal);
      if (!Failed() && !Ours && Name == "signal")
        signalHandler(A);
      if (Failed())
        return;
    }
  }
  auto NewOwner = [&](bool Zeroed, bool Typed) {
    Node O = plain(Node::Own);
    if (!Closers.empty())
      O.Made = &Makers.try_emplace(Name.str(), Maker{Name.str(), Closers}).first->second;
    setNode(Res, O);
    Val N = mk(Val::Owner);
    N.Zeroed = Zeroed;
    N.Typed = Typed;
    Vals[Res] = N;
  };
  if (!Ours) {
    Lib K = K0;
    if (K == Lib::None && !ResPtr && Callee && !Callee->isVariadic() &&
        llvm::none_of(Callee->parameters(), [](const ParmVarDecl *P) {
          return P->getType()->isAnyPointerType();
        }) &&
        llvm::none_of(Args, [](Value A) { return isPtr(A.getType()); }))
      K = Lib::Reads;
    if (K == Lib::None)
      return fail("'" + Name +
                  "' has no ownership contract; call it from a small "
                  "function marked '__unsafe' whose parameters say "
                  "what it frees");
    if (K == Lib::Static) {
      Vals[Res] = mk(Val::Static);
      // errno is each thread's own: its address is not '_Static' (round 11:
      // r19, 'j->ip = &errno').
      if (errnoFunction(libName(Name)))
        Vals[Res].ThreadLocal = true;
      return;
    }
    if (K == Lib::Frees) {
      if (FreeArg >= Args.size())
        return fail("'" + Name + "' frees an argument it is not given");
      // What one library makes, another's free may not free.
      {
        Value A = Args[FreeArg];
        for (unsigned I = 0; I < 8; ++I)
          if (auto C = A.getDefiningOp<cir::CastOp>(); C && C.getKind() == cir::CastKind::bitcast)
            A = C.getSrc();
        Val *AV = val(A);
        const Node *AN = AV && AV->K == Val::OwnerOf ? node(AV->Of) : node(A);
        if (!AN)
          AN = node(Args[FreeArg]);
        if (AN && AN->K == Node::Own && AN->Made &&
            !llvm::is_contained(AN->Made->Closers, FreeFamily))
          return fail("this was made by '" + AN->Made->Name + "', so '" +
                      AN->Made->Closers[0] + "' must free it, not '" + Name + "'");
      }
      // A struct is freed after what its fields own.
      if (Name == "free" && !Args.empty()) {
        Value A0 = Args[0];
        mlir::Type Orig = A0.getType();
        for (unsigned I = 0; I < 8; ++I)
          if (auto C = A0.getDefiningOp<cir::CastOp>(); C && C.getKind() == cir::CastKind::bitcast) {
            A0 = C.getSrc();
            Orig = A0.getType();
          }
        const RecordDecl *RD = isPtr(Orig) ? recordOf(pointee(Orig)) : nullptr;
        // (Only for an owner still held: freeing one given away has its own error.)
        Val *AV = val(A0);
        const Node *AN = AV && AV->K == Val::OwnerOf ? node(AV->Of) : node(A0);
        if (!AN) // (a cast to 'void *' carries the owner's node)
          AN = node(Args[0]);
        bool Held = AN && AN->K == Node::Own && !AN->Null;
        if (RD && Held && !leaves(RD).empty()) {
          auto Pl = placeOf(A0);
          if (!Pl || !Pl->second.empty())
            return fail("this frees a struct whose fields may still own memory; free "
                        "what they own first, in a function of its own (as in "
                        "'node_free(_Take(...))')");
          if (auto Full = fullField(Pl->first, {}))
            return fail(nameOf(Pl->first) + " is freed while " +
                        pathName(Pl->first, *Full) +
                        " may still own memory; free that first (free(_Take(...)))");
        }
      }
      takeOwner(Args[FreeArg], Name == "free" ? "freed" : "closed");
      return;
    }
    if (K == Lib::Reallocs) {
      takeOwner(Args[0], "passed to 'realloc' (which may free it)");
      return Failed() ? void() : NewOwner(false, false);
    }
    for (auto [I, A] : llvm::enumerate(Args)) {
      if (!isPtr(A.getType()) || int(I) == OutArg ||
          mlir::isa<cir::FuncType>(pointee(A.getType())))
        continue;
      if (!base(A, "passed to '" + Name + "'"))
        return;
      if (ownersIn(pointee(A.getType())) && !libraryRecord(pointee(A.getType())))
        return fail("'" + Name + "' works on bytes, and these hold owners");
      if (val(A)->K == Val::Owner)
        return fail("this owner would be lost");
    }
    switch (K) {
    case Lib::Owner:
      // Code generation calls calloc for malloc under Safe C (CGExpr.cpp), so
      // its memory starts null like calloc's.
      return NewOwner(Name == "malloc", Name != "malloc");
    case Lib::ZeroedOwner:
      return NewOwner(true, false);
    case Lib::UntilNextCall: {
      // readdir's entry is also inside its DIR, so closing or giving away the
      // DIR ends it, in the same call too (issue 7: f(e, d) closes d, reads e).
      Node N = borrow(Value(), false);
      if (Name == "readdir" && !Args.empty())
        if (std::optional<Value> B = base(Args[0], "passed"); B && *B)
          N = borrow(*B, false);
      setNode(Res, std::move(N));
      Temporaries.insert(Res);
      Vals[Res] = mk(Val::Pointer, Res);
      return;
    }
    case Lib::EndOut:
    case Lib::OwnerOut: {
      if (ResPtr)
        return fail("the result of '" + Name + "' has no rule");
      if (val(Args[OutArg])->K == Val::Null)
        return;
      Value A = val(Args[OutArg])->Of;
      Var X = Vars.lookup(A);
      if (!X.Pointer)
        return fail("this is not a pointer variable");
      if (K == Lib::OwnerOut) {
        if (!X.Owned)
          return fail("'" + Name + "' makes a new owner; declare " + nameOf(A) +
                      " '_Owned'");
        // A failed call may leave it as it was.
        const Node *N = node(A);
        if (!N || N->K != Node::Own)
          return fail("a failed '" + Name + "' may leave " + nameOf(A) +
                      " as it was; set it to NULL first");
        killDescendants(A, "'" + Name + "' gave its owner another value" + here());
        return;
      }
      if (X.Owned)
        return fail("'" + Name + "' makes " + nameOf(A) + " point into its first "
                    "argument, so it is not an owner");
      std::optional<Value> B = base(Args[0], "passed");
      if (!B)
        return;
      if (isStaticBase(B)) {
        reparent(A);
        S->N[A] = plain(Node::Static);
        return;
      }
      Val *From = val(Args[0]);
      return assignBorrow(A, From->K == Val::OwnerOf ? From->Of : *B, false);
    }
    case Lib::InsideFirst:
    case Lib::InsideSecond: {
      Value In = Args[K == Lib::InsideSecond ? 1 : 0];
      std::optional<Value> B = base(In, "passed");
      if (!B || !Res)
        return;
      // A search inside a thread's own storage is that thread's, never
      // '_Static' (round 11: memchr and bsearch over a '_Thread_local').
      if (!*B && threadLocalValue(In)) {
        setNode(Res, borrow(Value(), false));
        Vals[Res] = mk(Val::Pointer, Res);
        return;
      }
      if (!*B) {
        Vals[Res] = mk(Val::Static);
        return;
      }
      setNode(Res, borrow(*B, false));
      Vals[Res] = mk(Val::Pointer, Res);
      return;
    }
    default:
      if (ResPtr && K == Lib::Callback && Res.use_empty())
        return;
      if (ResPtr)
        return fail("the result of '" + Name + "' has no rule");
      return;
    }
  }
  // '...' is read by an '__unsafe' function's body, which frees and keeps none
  // of it.
  for (unsigned I = NumParams(); I < Args.size(); ++I) {
    if (Through || !R.trusted(Callee))
      return fail("a function with '...' has no ownership rule unless it is "
                  "'__unsafe'");
    Value A = Args[I];
    if (!isPtr(A.getType())) {
      if (ownersIn(A.getType()))
        return fail("a struct that holds pointers is not passed to '...'");
      continue;
    }
    if (!base(A, "passed to '" + Name + "'"))
      return;
    if (ownersIn(pointee(A.getType())) || val(A)->K == Val::Owner)
      return fail("what owns memory is not passed to '...'");
  }
  struct Use {
    Value Base;
    bool Changes;
    unsigned Index;
    bool OwnerOut = false;
  };
  SmallVector<Use, 4> Uses;
  SmallVector<Value, 2> Changed;
  for (unsigned I = 0; I < Args.size() && I < NumParams(); ++I) {
    QualType PT = ParamType(I);
    if (Val *X = isPtr(Args[I].getType()) ? val(Args[I]) : nullptr;
        X && X->K == Val::Local && FileRules::pointsToUnchecked(PT))
      continue;
    const RecordDecl *ByValue = R.view(PT);
    if (ByValue || R.constViewPointer(PT) || R.changesView(PT)) {
      const bool Changes = R.changesView(PT);
      Value Slot;
      if (ByValue) {
        Slot = viewSlot(Args[I]);
        if (!Slot)
          return fail("copy this '_View' into a variable first");
      } else {
        Val *X = val(Args[I]);
        if (X && (X->K == Val::ViewAt ||
                  (X->K == Val::Local && Vars.lookup(X->Of).View)))
          Slot = X->Of;
        if (!Slot && Changes)
          return fail("a '_View' that is changed is a variable or a parameter");
      }
      if (Slot) {
        SmallVector<Value, 2> Parts;
        if (!viewParts(Slot, "passed to '" + Name + "'", Parts))
          return;
        if (Changes && Parts.size() == 1)
          Changed.append(Parts.begin(), Parts.end());
        auto Fields = viewPointers(viewIn(Slot));
        for (auto [F, K] : llvm::zip(Fields, Parts)) {
          if (node(K)->K == Node::Static)
            continue;
          QualType Pointee = F->getType()->getPointeeType();
          Uses.push_back({K, (ByValue || Changes) && !Pointee.isConstQualified() &&
                                 R.hasOwners(Pointee), I});
        }
        continue;
      }
      // A 'const' pointer parameter handed on: an ordinary borrow.
    }
    if (!PT->isPointerType() || PT->isFunctionPointerType() || isOwned(PT) || pointerKind(PT) == "unchecked")
      continue;
    std::optional<Value> B = base(Args[I], "passed to '" + Name + "'");
    if (!B)
      return;
    bool Owners = ownersIn(pointee(Args[I].getType()));
    bool Const = PT->getPointeeType().isConstQualified();
    if (isStaticBase(B)) {
      // (A struct whose pointers are all '_Static' frees nothing when changed:
      // a ring buffer in a global, over a global array.)
      auto RT = mlir::dyn_cast<cir::RecordType>(pointee(Args[I].getType()));
      auto RIt = RT && RT.getName() ? Records.find(RT.getName().getValue()) : Records.end();
      if (RIt != Records.end() && !R.canFree(R.Ctx.getCanonicalTagType(RIt->second)))
        Owners = false;
      if (!Const && Owners && val(Args[I])->K == Val::Static)
        return fail("static data is passed to '" + Name + "', which may change it");
      continue;
    }
    Uses.push_back({*B, !Const && Owners, I, FileRules::ownerOut(PT)});
  }
  for (const Use &U : Uses)
    for (const Use &W : Uses)
      if (&U != &W && U.Changes && rootOf(*S, U.Base) == rootOf(*S, W.Base) &&
          !disjoint(U.Base, W.Base)) {
        // (OUTARGS.md rule 9 for owner out arguments.)
        if (U.OwnerOut || W.OwnerOut)
          return fail("'" + Name + "' may free or replace what its owner out argument "
                      "owns, so no other argument of the call may reach it; pass the "
                      "other argument after the call");
        return fail("two arguments of '" + Name + "' reach the same owner and it "
                    "may change one; make that parameter 'const', or pass a copy");
      }
  // A result that is a borrow comes from the first borrowed parameter.
  int First = -1;
  for (unsigned I = 0; I < NumParams() && First < 0; ++I) {
    QualType PT = ParamType(I);
    if (R.view(PT) ||
        (PT->isPointerType() && !PT->isFunctionPointerType() && !isOwned(PT) &&
         pointerKind(PT) != "unchecked" && pointerKind(PT) != "static"))
      First = I;
  }
  const Use *From = nullptr;
  for (const Use &U : Uses)
    if (int(U.Index) == First)
      From = &U;
  bool FromCap = From && capable(node(From->Base));
  for (unsigned I = 0; I < Args.size() && I < NumParams(); ++I) {
    QualType PT = ParamType(I);
    if (!PT->isPointerType() || !isOwned(PT))
      continue;
    takeOwner(Args[I], "passed to '" + Name + "'");
    if (Failed())
      return;
  }
  for (const Use &U : Uses)
    if (!live(U.Base, "passed to '" + Name + "'"))
      return;
  for (const Use &U : Uses)
    if (U.Changes) {
      mutate(U.Base, "the call to '" + Name + "'" + here(),
             // (Name is a phrase for a call through a pointer.)
             PointerName.empty() ? ("'" + Name + "'").str() : std::string(Name),
             "the call");
      if (Failed())
        return;
    }
  // After the call 'x' of 'f(&x)' holds null or an owner, which one the
  // caller does not know (what it borrowed ended in mutate above: rule 14).
  // An '_Empties' owner out parameter ('void av_frame_free(AVFrame *_Owned
  // _Nullable *_Empties f)') frees what x holds and leaves null: to the caller
  // it is 'free(x); x = NULL;'.
  for (const Use &U : Uses) {
    if (!U.OwnerOut)
      continue;
    bool MayBeNull = mayBeNull(ParamType(U.Index)->getPointeeType());
    bool Empties = pointerKind(ParamType(U.Index)) == "empties";
    Value Slot = U.Base;
    if (ownerOutValue(Args[U.Index]))
      Slot = Args[U.Index].getDefiningOp<cir::LoadOp>().getAddr();
    Node *N = node(Slot);
    if (!N)
      continue;
    if (N->K == Node::Own && Empties) {
      if (N->Made && !N->Null && !llvm::is_contained(N->Made->Closers, Name))
        return fail("this was made by '" + N->Made->Name + "', so '" +
                    N->Made->Closers[0] + "' must free it, not '" + Name + "'");
      N->Null = true;
      N->Made = nullptr;
      N->Untested = true;
      N->UntestedBy = "'" + Name.str() + "'" + here();
      continue;
    }
    if (N->K == Node::Own) {
      N->Null = false;
      N->Made = nullptr;
    }
    if (MayBeNull) {
      N->Untested = true;
      N->UntestedBy = "'" + Name.str() + "'" + here();
    }
  }
  // 'x = f(x)': what borrowed from x itself now hangs off x's parent.
  for (Value K : Changed) {
    if (!live(K, "changed by '" + Name + "'"))
      return;
    Node N = *node(K);
    setNode(K, N);
  }
  if (!Res)
    return;
  const bool ResView = viewOf(Res.getType());
  if (!ResPtr && !ResView) {
    if (ownersIn(Res.getType()))
      fail("a struct that owns memory is returned by value");
    return;
  }
  QualType RT = Through ? Through->getReturnType() : Callee->getReturnType();
  // Bytes have whatever type they are first given, and are not known to be null.
  if (isOwned(RT))
    return NewOwner(!RT->isVoidPointerType(), !RT->isVoidPointerType());
  if (pointerKind(RT) == "unchecked") {
    Vals[Res] = mk(Val::Raw);
    return;
  }
  if (pointerKind(RT) == "static") {
    setNode(Res, plain(Node::Static));
    Vals[Res] = mk(Val::Pointer, Res);
    return;
  }
  if (!From) {
    if (First < 0)
      return fail("'" + Name + "' returns a borrow of nothing; if the caller frees "
                               "the result, mark it '_Owned'; if it is a literal or a "
                  "global, '_Static'");
    // A borrow of a thread's own storage is that thread's, not the
    // program's: a borrow of nothing this function can free, never static,
    // however it is then read (round 7: 'j->p = id(&tl[0])'; round 8, y20:
    // the same through a returned '_View').
    bool TL = First >= 0 && unsigned(First) < Args.size() &&
              threadLocalValue(Args[First]);
    setNode(Res, TL ? borrow(Value(), false) : plain(Node::Static));
    Vals[Res] = mk(ResView ? Val::View : Val::Pointer, Res);
    return;
  }
  if (!live(From->Base, "the result"))
    return;
  setNode(Res, borrow(From->Base, FromCap));
  Vals[Res] = mk(ResView ? Val::View : Val::Pointer, Res);
}

void FunctionCheck::ret(cir::ReturnOp Op) {
  if (!LocksOff)
    if (const VarDecl *L = differ(S->Held, ExitHeld)) {
      std::string F = "'" + FD->getNameAsString() + "'";
      if (isHeld(S->Held, L))
        return fail(lockName(L) + " is still held when " + F + " returns; call "
                    "'mutex_unlock(&" + L->getNameAsString() + ")' first on every "
                    "path, or mark " + F + " '_Acquires(&" + L->getNameAsString() + ")'");
      return fail(lockName(L) + " is not held when " + F + " returns, and " + F +
                  " says it is ('_Acquires' or '_Requires' without '_Releases')");
    }
  Value V = Op->getNumOperands() ? Op->getOperand(0) : Value();
  for (const ParmVarDecl *P : FD->parameters()) {
    if (!R.changesView(P->getType()))
      continue;
    Value A = Fn.getArgument(P->getFunctionScopeIndex());
    SmallVector<Value, 2> Parts;
    if (!viewParts(A, "left in '" + P->getNameAsString() + "'", Parts))
      return;
    for (Value K : Parts)
      if (node(K)->K != Node::Static && rootOf(*S, K) != A)
        return fail("'" + P->getNameAsString() + "' is left with a pointer that is "
                    "not inside the one it came with");
  }
  if (V && viewOf(V.getType())) {
    Value K = viewSlot(V);
    if (K) {
      SmallVector<Value, 2> Parts;
      if (!viewParts(K, "returned", Parts))
        return;
      K = Parts.empty() ? Value() : Parts.front();
    } else {
      K = node(V) ? V : Value();
      if (!K)
        return fail("copy this '_View' into a variable first");
    }
    Node *N = live(K, "returned");
    if (!N)
      return;
    if (N->K != Node::Static &&
        (FirstBorrow < 0 || rootOf(*S, K) != Fn.getArgument(FirstBorrow)))
      return fail("the pointer of a returned '_View' comes from inside the first "
                  "parameter that is not '_Owned'");
  }
  if (V && isPtr(V.getType())) {
    Val *X = val(V);
    if (!X)
      return fail("the returned value has no ownership rule");
    if (isOwned(FD->getReturnType())) {
      takeOwner(V, "returned");
    } else if (pointerKind(FD->getReturnType()) == "unchecked") {
      toUnchecked(V);
    } else if (pointerKind(FD->getReturnType()) == "static") {
      if (!isStatic(V))
        return fail("a '_Static' result is a literal or the address of a global");
    } else if (X->K != Val::Null && X->K != Val::Static) {
      std::optional<Value> B = base(V, "returned");
      if (!B)
        return;
      if (!isStaticBase(B)) {
        Value Root = rootOf(*S, *B);
        if (FirstBorrow < 0 || Root != Fn.getArgument(FirstBorrow))
          return fail("a borrow may only be returned from inside the first "
                      "parameter that is not '_Owned'; if the caller frees it, "
                      "mark the result '_Owned'; if it is a literal or a "
                      "global, '_Static'");
      }
    }
    if (Failed())
      return;
  }
  // Struct variables end here: their owning fields hold nothing. An
  // '_Empties' parameter is left that way too.
  for (auto &KV : Vars) {
    const Var &X = KV.second;
    if (!X.VD || X.Name.empty() || X.Name.front() == '.')
      continue;
    bool Empties = isa<ParmVarDecl>(X.VD) && pointerKind(X.VD->getType()) == "empties";
    if (X.Pointer ? !Empties : isa<ParmVarDecl>(X.VD))
      continue;
    if (!X.Pointer && !X.VD->getType()->getAsRecordDecl())
      continue;
    if (!node(KV.first)) // not declared on this path
      continue;
    if (auto Full = fullField(KV.first, {}))
      return fail(pathName(KV.first, *Full) + " may still own memory when the function "
                  "returns; " + (Empties ? "an '_Empties' parameter is left empty"
                                         : "free it, or pass the struct to a function "
                                           "whose parameter is '_Empties'"));
  }
  leaks();
}

/// The struct type behind T (through arrays) holds an '_Atomic' or a lock.
bool FunctionCheck::syncType(mlir::Type T) const {
  while (auto AT = mlir::dyn_cast<cir::ArrayType>(T))
    T = AT.getElementType();
  auto RT = mlir::dyn_cast<cir::RecordType>(T);
  if (!RT || !RT.getName())
    return false;
  auto It = Records.find(RT.getName().getValue());
  return It != Records.end() &&
         safec::holdsSync(R.Ctx, R.Ctx.getCanonicalTagType(It->second));
}
/// V points into a variable of this function (not shared with any thread):
/// the address of a local, a field or element of one, or a cast of those.
bool FunctionCheck::intoLocal(Value V) const {
  return addrRoot(V).getDefiningOp<cir::AllocaOp>() != nullptr;
}

void FunctionCheck::operation(mlir::Operation *Op) {
  // A struct holding an '_Atomic' or a lock is not copied, assigned or
  // cleared whole outside this function's own variables, however the source
  // spells it (the blind attack's rounds found one syntactic form after
  // another; this is where they all become a load, a store, a copy or a
  // call). Sema says it earlier for the forms it sees.
  {
    auto Bad = [&](Value P) {
      if (!isPtr(P.getType()) || intoLocal(P))
        return false;
      Value Q = P;
      for (unsigned I = 0; I < 8; ++I)
        if (auto C = Q.getDefiningOp<cir::CastOp>())
          Q = C.getSrc();
      return syncType(pointee(Q.getType())) || syncType(pointee(P.getType()));
    };
    StringRef ON = Op->getName().getStringRef();
    bool Whole = false;
    if (auto L = mlir::dyn_cast<cir::LoadOp>(Op))
      Whole = syncType(L.getType()) && Bad(L.getAddr());
    else if (auto St = mlir::dyn_cast<cir::StoreOp>(Op))
      Whole = syncType(St.getValue().getType()) && Bad(St.getAddr());
    else if (ON == "cir.copy" || ON.starts_with("cir.libc.mem"))
      Whole = llvm::any_of(Op->getOperands(), Bad);
    else if (auto C = mlir::dyn_cast<cir::CallOp>(Op); C && C.getCallee()) {
      const auto *F = dyn_cast_or_null<FunctionDecl>(Gen.getDeclForMangledName(*C.getCallee()));
      if (F && !ours(F) && cName(*C.getCallee()) != "free")
        Whole = llvm::any_of(C.getArgOperands(), Bad);
    }
    if (Whole)
      return fail("this copies, assigns or clears whole a struct that holds an "
                  "'_Atomic' or a lock, which touches them without the atomic "
                  "operations or the lock; use its fields one by one");
  }
  // A guarded static local is used where its address is used.
  for (auto [I, O] : llvm::enumerate(Op->getOperands()))
    if (auto G = O.getDefiningOp<cir::GetGlobalOp>()) {
      const VarDecl *D = globalDecl(G);
      if (D && D->isStaticLocal()) {
        guardedUse(D);
        if (Failed())
          return;
      }
      // A lock's address goes only to the lock parameter of a lock function:
      // 'memset(&lock, ...)' or 'lock = fresh' would change it while another
      // thread holds it (blind attack 2026-11-29, g51, g87).
      if (!LocksOff && D && isLockType(D->getType()) && !lockArgument(Op, I))
        return fail(lockName(D) + " is a lock: its address goes only to a function "
                    "that takes or gives back a lock ('mutex_lock(&" +
                    D->getNameAsString() + ")')");
    }
  if (auto A = mlir::dyn_cast<cir::AllocaOp>(Op))
    return alloca_(A);
  if (auto C = mlir::dyn_cast<cir::CastOp>(Op))
    return cast(C);
  if (auto L = mlir::dyn_cast<cir::LoadOp>(Op))
    return load(L);
  if (auto St = mlir::dyn_cast<cir::StoreOp>(Op))
    return store(St);
  if (auto C = mlir::dyn_cast<cir::CallOp>(Op))
    return call(C);
  if (auto Rt = mlir::dyn_cast<cir::ReturnOp>(Op))
    return ret(Rt);
  if (auto C = mlir::dyn_cast<cir::ConstantOp>(Op)) {
    Value Res = C.getResult();
    if (isPtr(Res.getType())) {
      // A 'const' global's value folded to the address of a global or a
      // string literal: static storage (usability round 2: 'static const
      // char *const text = "one";' could not be used).
      if (mlir::isa<cir::GlobalViewAttr>(C.getValue())) {
        Vals[Res] = mk(Val::Static);
        return;
      }
      if (!C.isNullPtr())
        return fail("a constant pointer has no ownership rule");
      Vals[Res] = mk(Val::Null);
      return;
    }
    if (mlir::isa<cir::RecordType, cir::ArrayType>(Res.getType()) &&
        ownersIn(Res.getType()) && !constantOk(C.getValue(), Res.getType()))
      return fail("this initializer puts a pointer in a field that is not "
                  "'_Static', '_Unchecked' or a function pointer; set the field "
                  "afterwards");
    return;
  }
  if (auto G = mlir::dyn_cast<cir::GetGlobalOp>(Op)) {
    Value Res = G->getResult(0);
    StringRef Name = cName(G.getName());
    Globals[Res] = Name.str();
    if (mlir::isa<cir::FuncType>(pointee(Res.getType()))) {
      Vals[Res] = mk(Val::Function);
      return;
    }
    Vals[Res] = mk(Val::Static);
    const VarDecl *D = globalDecl(G);
    // Every use of a guarded global starts here, whatever then loads, stores
    // or passes its address. (A static local's address is taken once where it
    // is declared, before any lock: its uses are checked in operation().)
    if (D && !D->isStaticLocal())
      guardedUse(D);
    if (Failed())
      return;
    Vals[Res].Table = D && R.mine(D) && R.isTable(D->getType());
    Vals[Res].ThreadLocal = D && D->getTLSKind();
    if (D && !Vals[Res].Table && !R.isShareable(D->getType()) && R.mine(D) && ownersIn(pointee(Res.getType())))
      fail("this global holds pointers");
    return;
  }
  if (mlir::isa<cir::GetMemberOp, cir::PtrStrideOp, cir::GetElementOp>(Op)) {
    if (auto M = mlir::dyn_cast<cir::GetMemberOp>(Op)) {
      guardedMember(M);
      if (Failed())
        return;
    }
    Value Src = Op->getOperand(0), Res = Op->getResult(0);
    Val *V = val(Src);
    if (!V)
      return fail("this value has no ownership rule");
    if (V->K == Val::ViewAt) {
      Value Of = V->Of;
      auto M = mlir::dyn_cast<cir::GetMemberOp>(Op);
      if (!M)
        return fail("a '_View' parameter points to one '_View'");
      for (const FieldDecl *F : viewPointers(viewIn(Of)))
        if (F->getName() == M.getName()) {
          Value K = viewField(Of, F);
          if (!K) { // the first, made by run()
            K = ViewFields[{Of.getAsOpaquePointer(), F}] = Res;
            Var P;
            P.Name = F->getNameAsString();
            P.Pointer = true;
            P.Capable = !F->getType()->getPointeeType().isConstQualified();
            Vars[K] = P;
          }
          if (K == Res)
            S->N[K] = borrow(Of, Vars[K].Capable);
          Vals[Res] = mk(Val::Local, K);
          return;
        }
      setNode(Res, borrow(Of, true));
      Vals[Res] = mk(Val::Address, Res);
      return;
    }
    if (V->K == Val::Local) {
      if (Vars.lookup(V->Of).Pointer)
        return fail("the address of a pointer variable has no rule");
      Value Of = V->Of;
      if (const RecordDecl *RD = Vars[Of].View)
        if (auto M = mlir::dyn_cast<cir::GetMemberOp>(Op))
          for (const FieldDecl *F : viewPointers(RD))
            if (F->getName() == M.getName()) {
              Value K = viewField(Of, F);
              if (!K)
                return fail("this '_View' has no rule here");
              Vals[Res] = mk(Val::Local, K);
              return;
            }
      setNode(Res, borrow(Of, true));
      if (!Vars[Of].View)
        markField(Res, Op);
      Vals[Res] = mk(Val::Address, Res);
      return;
    }
    if (V->K == Val::Static) {
      Val Copy = *V;
      Vals[Res] = Copy;
      return;
    }
    std::optional<Value> B = base(Src, "use");
    if (!B)
      return;
    if (isStaticBase(B)) {
      Vals[Res] = mk(Val::Static);
      // main's arguments keep their kind.
      return;
    }
    bool Cap = capable(node(*B));
    setNode(Res, borrow(*B, Cap));
    markField(Res, Op);
    Vals[Res] = mk(Val::Address, Res);
    return;
  }
  if (auto B = mlir::dyn_cast<cir::BrOp>(Op))
    return flow(B.getDest(), B.getDestOperands(), *S);
  if (auto B = mlir::dyn_cast<cir::BrCondOp>(Op)) {
    // A constant condition goes one way: 'do { ... } while (0)' runs once.
    std::optional<bool> K;
    mlir::Value Cond = B.getCond();
    if (auto Cast = Cond.getDefiningOp<cir::CastOp>();
        Cast && Cast.getKind() == cir::CastKind::int_to_bool)
      Cond = Cast.getSrc();
    if (auto C = Cond.getDefiningOp<cir::ConstantOp>()) {
      if (auto Bo = mlir::dyn_cast<cir::BoolAttr>(C.getValue()))
        K = Bo.getValue();
      else if (auto I = mlir::dyn_cast<cir::IntAttr>(C.getValue()))
        K = !I.getValue().isZero();
    }
    // On the branch where an owner is null, it holds nothing.
    auto T = nullTest(B.getCond());
    auto Edge = [&](bool Taken, mlir::Block *To, mlir::ValueRange Ops) {
      if (!T)
        return flow(To, Ops, *S);
      State E = *S;
      // Tested: either way the analysis now knows, so the flag can go.
      {
        // ('if (p)' tests p, not '*p'.)
        Value Of = Vars.count(T->first) ? (ownerOutVar(T->first) ? Value() : T->first)
                   : ownerOutValue(T->first)
                       ? T->first.getDefiningOp<cir::LoadOp>().getAddr()
                       : Value();
        if (auto It = Of ? E.N.find(Of) : E.N.end(); It != E.N.end())
          It->second.Untested = false;
      }
      if (Taken == T->second) {
        if (Vars.count(T->first)) {
          if (auto It = E.N.find(T->first); It != E.N.end() && It->second.K == Node::Own)
            It->second.Null = true;
        } else if (auto Pl = place(T->first)) {
          // 'if (!n->next)': on this branch the field holds nothing.
          E.F[Pl->first].set(Pl->second, true);
        }
      }
      flow(To, Ops, E);
    };
    if (!K || *K)
      Edge(true, B.getDestTrue(), B.getDestOperandsTrue());
    if (!K || !*K)
      Edge(false, B.getDestFalse(), B.getDestOperandsFalse());
    return;
  }
  if (auto Sw = mlir::dyn_cast<cir::SwitchFlatOp>(Op)) {
    if (Sw->getNumOperands() > 1)
      return fail("this 'switch' has no ownership rule");
    for (mlir::Block *B : Sw->getSuccessors())
      flow(B, {}, *S);
    return;
  }
  if (auto C = mlir::dyn_cast<cir::CmpOp>(Op)) {
    Value L = C.getLhs(), Rh = C.getRhs();
    if (isPtr(L.getType())) {
      for (Value X : {L, Rh})
        if (!Failed() && !(val(X) && val(X)->K == Val::Raw))
          base(X, "compared");
    }
    return;
  }
  StringRef N = Op->getName().stripDialect();
  if (N == "select" && Op->getNumOperands() == 3 && isPtr(Op->getResult(0).getType())) {
    // 'c ? p : q' where at most one can end.
    Value Res = Op->getResult(0), From;
    bool Raw = false;
    for (Value X : {Op->getOperand(1), Op->getOperand(2)}) {
      if (val(X) && val(X)->K == Val::Raw)
        Raw = true;
      if (isStatic(X))
        continue;
      if (From || holdsFunction(X.getType()))
        return fail("this value flows through '?:', which has no rule");
      From = X;
    }
    // With an '_Unchecked' pointer, the result is one.
    if (Raw) {
      Vals[Res] = mk(Val::Raw);
      return;
    }
    if (!From) {
      setNode(Res, plain(Node::Static));
      Vals[Res] = mk(Val::Pointer, Res);
      return;
    }
    Val *X = val(From);
    if (!X || X->K == Val::Owner || X->K == Val::Raw || X->K == Val::Local)
      return fail("this value flows through '?:', which has no rule");
    std::optional<Value> B = base(From, "used");
    if (!B || !*B)
      return;
    setNode(Res, borrow(*B, capable(node(*B))));
    Vals[Res] = mk(Val::Pointer, Res);
    return;
  }
  if (N == "trap" || N == "unreachable")
    return;
  if (N == "copy") {
    auto Slot = [&](Value V) {
      Val *X = val(V);
      return X && X->K == Val::Local && Vars[X->Of].View ? X->Of : Value();
    };
    Value D = Slot(Op->getOperand(0)), F = Slot(Op->getOperand(1));
    if (D && F) {
      for (const FieldDecl *FD : viewPointers(Vars[D].View)) {
        Value K = viewField(D, FD), P = viewField(F, FD);
        if (!K && !P)
          continue;
        if (!K || !P || !node(P))
          return fail("'" + Vars[F].Name + "." + FD->getNameAsString() +
                      "' may be unset here");
        assignPart(K, P);
        if (Failed())
          return;
      }
      return;
    }
  }
  if (N == "copy" || N.starts_with("libc.mem")) {
    for (unsigned I = 0; I < 2 && I < Op->getNumOperands(); ++I) {
      Value A = Op->getOperand(I);
      if (!isPtr(A.getType()))
        continue;
      Val *V = val(A);
      // One struct to another of its type, with no owner and no borrow in it.
      auto Plain = [&](mlir::Type T) {
        auto RT = mlir::dyn_cast<cir::RecordType>(T);
        auto It = RT && RT.getName() ? Records.find(RT.getName().getValue())
                                     : Records.end();
        return It != Records.end() &&
               R.isShareable(R.Ctx.getCanonicalTagType(It->second));
      };
      if (N == "copy" && Op->getOperand(0).getType() == Op->getOperand(1).getType() &&
          Plain(pointee(A.getType()))) {
        if (!base(A, "copied"))
          return;
        continue;
      }
      if (ownersIn(pointee(A.getType())))
        return fail("this copies bytes that hold owners; move them one by one");
      if (V && V->K == Val::Local && Vars.lookup(V->Of).Pointer)
        return fail("the address of a pointer variable has no rule");
      if (!base(A, "copied"))
        return;
    }
    if (Op->getNumResults()) {
      Val *V = val(Op->getOperand(0));
      if (V) {
        Val Copy = *V;
        Vals[Op->getResult(0)] = Copy;
      }
    }
    return;
  }
  if (N == "ptr_diff") {
    if (base(Op->getOperand(0), "subtracted"))
      base(Op->getOperand(1), "subtracted");
    return;
  }
  if (N == "var_annotation" || N.starts_with("lifetime.start"))
    return;
  // atomic_fetch_add(&n, 1), atomic_exchange, compare-exchange, test-and-set:
  // a read and a write of a number through a pointer that must be live, as
  // '*p += 1' is. (An atomic pointer value would copy or replace a pointer
  // unseen, so it has no rule.)
  if (N == "atomic.fetch" || N == "atomic.xchg" || N == "atomic.cmpxchg" ||
      N == "atomic.test_and_set" || N == "atomic.clear") {
    for (mlir::Value O : Op->getOperands().drop_front())
      if (isPtr(O.getType()))
        return fail("an atomic pointer has no ownership rule; keep an index, or an "
                    "'_Atomic' number");
    for (mlir::Type T : Op->getResultTypes())
      if (isPtr(T))
        return fail("an atomic pointer has no ownership rule; keep an index, or an "
                    "'_Atomic' number");
    base(Op->getOperand(0), "written");
    return;
  }
  if (N == "atomic.fence")
    return;
  // A bit-field holds a number, never a pointer: reading or writing one is a
  // read or write through a pointer that must be live, as for any number
  // (usability round 2, 2026-11-30: register maps could not be written).
  if (N == "get_bitfield" || N == "set_bitfield") {
    base(Op->getOperand(0), N == "get_bitfield" ? "read" : "written");
    return;
  }
  // No pointer goes in or out, so it can neither free nor keep one.
  auto Holds = [&](mlir::Type T) { return isPtr(T) || mlir::isa<cir::RecordType>(T); };
  if (Op->getNumSuccessors() || Op->getNumRegions() ||
      llvm::any_of(Op->getOperandTypes(), Holds) ||
      llvm::any_of(Op->getResultTypes(), Holds) || N.contains("asm") ||
      N.contains("call") || N.contains("throw"))
    return fail("the operation '" + N + "' has no ownership rule");
}

void FunctionCheck::block(mlir::Block *B) {
  State St = In[B];
  S = &St;
  for (mlir::Operation &Op : *B) {
    Cur = &Op;
    if (!Used.empty() && !mlir::isa_and_nonnull<cir::CallOp>(&Op)) {
      for (Value T : Used) {
        const char *Why = "the call that used it, which may have reused the "
                          "library's buffer";
        killDescendants(T, Why);
        kill(T, Why);
      }
      Used.clear();
    } else if (!Used.empty()) {
      SmallVector<Value, 2> Last = std::move(Used);
      Used.clear();
      for (Value T : Last) {
        const char *Why = "the call that used it, which may have reused the "
                          "library's buffer";
        killDescendants(T, Why);
        kill(T, Why);
      }
    }
    operation(&Op);
    if (Failed())
      return;
    if (auto C = mlir::dyn_cast<cir::CallOp>(&Op);
        C && C.getCallee() && libraryContract(cName(*C.getCallee())) == Lib::Stops) {
      const auto *D = dyn_cast_or_null<FunctionDecl>(
          Gen.getDeclForMangledName(*C.getCallee()));
      if (!D || !R.mine(D) || D->getBuiltinID()) {
        Used.clear();
        return; // never comes back
      }
    }
  }
}

std::optional<Rejected> FunctionCheck::run() {
  Locals = R.body(FD);
  struct Blocks : RecursiveASTVisitor<Blocks> {
    SmallVectorImpl<SourceRange> &Out;
    explicit Blocks(SmallVectorImpl<SourceRange> &O) : Out(O) {}
    bool VisitAttributedStmt(AttributedStmt *S) {
      for (const Attr *A : S->getAttrs())
        if (const auto *Sup = dyn_cast<SuppressAttr>(A);
            Sup && llvm::is_contained(Sup->diagnosticIdentifiers(), "safe-c"))
          Out.push_back(S->getSourceRange());
      return true;
    }
  } B(UnsafeBlocks);
  B.TraverseStmt(FD->getBody());
  // Name every pointer of every view, used or not.
  SmallVector<cir::AllocaOp, 4> Views;
  Fn.walk([&](cir::AllocaOp A) {
    if (viewOf(A.getAllocaType()))
      Views.push_back(A);
  });
  if (Fn.getNumArguments() == FD->getNumParams())
    for (const ParmVarDecl *P : FD->parameters())
      if (R.changesView(P->getType())) {
        Value A = Fn.getArgument(P->getFunctionScopeIndex());
        auto RT = isPtr(A.getType())
                      ? mlir::dyn_cast<cir::RecordType>(pointee(A.getType()))
                      : cir::RecordType();
        mlir::OpBuilder B(Fn.getContext());
        B.setInsertionPointToStart(&Fn.getBody().front());
        for (const FieldDecl *F : viewPointers(R.view(P->getType()->getPointeeType()))) {
          unsigned I = F->getFieldIndex();
          if (!RT || I >= RT.getMembers().size() || !isPtr(RT.getMembers()[I])) {
            fail("the layout of this '_View' has no rule");
            return Failure;
          }
          cir::GetMemberOp::create(B, Fn.getLoc(),
                                   cir::PointerType::get(RT.getMembers()[I]), A,
                                   F->getName(), I);
        }
      }
  for (cir::AllocaOp A : Views) {
    auto RT = mlir::cast<cir::RecordType>(A.getAllocaType());
    mlir::OpBuilder B(A->getContext());
    B.setInsertionPointAfter(A);
    for (const FieldDecl *F : viewPointers(viewOf(RT))) {
      unsigned I = F->getFieldIndex();
      if (I >= RT.getMembers().size() || !isPtr(RT.getMembers()[I])) {
        fail("the layout of this '_View' has no rule");
        return Failure;
      }
      cir::GetMemberOp::create(B, A.getLoc(), cir::PointerType::get(RT.getMembers()[I]),
                               A.getResult(), F->getName(), I);
    }
  }
  mlir::Block &Entry = Fn.getBody().front();
  State St;
  LocksOff = llvm::any_of(FD->redecls(), [](const FunctionDecl *D) {
    return D->hasAttr<NoThreadSafetyAnalysisAttr>();
  });
  if (!LocksOff) {
    // Held on entry: what it requires, and what it gives back. Held at every
    // return: those, less what it gives back, plus what it takes.
    std::optional<LockAttrs> A = lockAttrs(FD, FD->getNameAsString(), std::nullopt);
    if (!A)
      return Failure;
    // No one calls main, so no one holds a lock for it (g02, g86, g90); nor
    // a constructor or destructor, run before or after main (round 5: v84).
    if ((FD->isMain() || FD->hasAttr<ConstructorAttr>() ||
         FD->hasAttr<DestructorAttr>()) &&
        (!A->Requires.empty() || !A->Releases.empty() || !A->Acquires.empty())) {
      fail("'" + FD->getNameAsString() + "' is called by no function of the "
           "program, so no lock is held when it starts and none is wanted when "
           "it returns; remove '_Requires', '_Acquires' and '_Releases' from it");
      return Failure;
    }
    for (const VarDecl *L : llvm::concat<const VarDecl *const>(A->Requires, A->Releases))
      addLock(St.Held, L);
    for (const VarDecl *L : A->Requires)
      if (!isHeld(A->Releases, L)) {
        addLock(ExitHeld, L);
        addLock(KeptHeld, L);
      }
    for (const VarDecl *L : A->Acquires)
      addLock(ExitHeld, L);
  }
  for (unsigned I = 0; I < FD->getNumParams(); ++I) {
    QualType T = FD->getParamDecl(I)->getType();
    const RecordDecl *View = R.view(T);
    if (!T->isPointerType() && !View)
      continue;
    if (I >= Entry.getNumArguments()) {
      fail("this function's parameters have no ownership rule");
      return Failure;
    }
    Value A = Entry.getArgument(I);
    if (R.changesView(T)) {
      if (Fn.getNumArguments() != FD->getNumParams()) {
        fail("this function's parameters have no ownership rule");
        return Failure;
      }
      St.N[A] = borrow(Value(), llvm::any_of(viewPointers(R.view(T->getPointeeType())),
                                             [](const FieldDecl *F) {
        return !F->getType()->getPointeeType().isConstQualified();
      }));
      Vals[A] = mk(Val::ViewAt, A);
      continue;
    }
    if (View) {
      // One root for all its pointers, which ends more than it must.
      if (Fn.getNumArguments() != FD->getNumParams() || !viewOf(A.getType())) {
        fail("this function's parameters have no ownership rule");
        return Failure;
      }
      if (FirstBorrow < 0)
        FirstBorrow = I;
      bool Cap = llvm::any_of(viewPointers(View), [](const FieldDecl *F) {
        return !F->getType()->getPointeeType().isConstQualified();
      });
      St.N[A] = borrow(Value(), Cap);
      Vals[A] = mk(Val::View, A);
      continue;
    }
    if (T->isFunctionPointerType() || pointerKind(T) == "unchecked" ||
        pointerKind(T) == "static") {
      St.N[A] = plain(Node::Static);
      Vals[A] = mk(Val::Pointer, A);
      continue;
    }
    if (isOwned(T)) {
      St.N[A] = plain(Node::Own);
    } else {
      if (FirstBorrow < 0)
        FirstBorrow = I;
      St.N[A] = FD->isMain()
                    ? plain(Node::Static)
                    : borrow(Value(), !T->getPointeeType().isConstQualified());
    }
    Vals[A] = mk(Val::Pointer, A);
  }
  In.try_emplace(&Entry, std::move(St));
  Work.push_back(&Entry);
  for (unsigned Steps = 0; !Work.empty(); ++Steps) {
    if (Steps > 20000) {
      fail("this function is too tangled to check; split it");
      break;
    }
    block(Work.pop_back_val());
    // Not yet what every path into the block agrees on: a block that fails goes
    // no further, and is run again if what reaches it changes.
    Failure.reset();
  }
  if (Failed())
    return Failure;
  // Now it is. A block that does not fail here has gone on to its successors.
  for (mlir::Block &B : Fn.getBody()) {
    if (!In.count(&B))
      continue;
    block(&B);
    if (Failed())
      break;
    if (!Work.empty()) {
      fail("this function is too tangled to check; split it");
      break;
    }
  }
  return Failure;
}

//===----------------------------------------------------------------------===//
// The whole file
//===----------------------------------------------------------------------===//

class Consumer : public SemaConsumer {
  CompilerInstance &CI;
  SmallVector<DeclGroupRef, 64> Groups;
  SmallVector<VarDecl *, 8> Tentative;

public:
  explicit Consumer(CompilerInstance &CI) : CI(CI) {}
  bool HandleTopLevelDecl(DeclGroupRef D) override {
    Groups.push_back(D);
    return true;
  }
  void CompleteTentativeDefinition(VarDecl *D) override { Tentative.push_back(D); }
  void InitializeSema(Sema &S) override {
    S.SafeCOwnershipReportsUnusedUnsafe = true;
  }
  void HandleTranslationUnit(ASTContext &Ctx) override;
};

/// A member access carries where its field is declared, which is outside the
/// function.
SourceLocation sourceOf(ASTContext &Ctx, mlir::Location L, const FunctionDecl *In) {
  SourceManager &SM = Ctx.getSourceManager();
  SourceLocation Out;
  L->walk([&](mlir::Location X) {
    auto F = mlir::dyn_cast<mlir::FileLineColLoc>(X);
    if (!F)
      return mlir::WalkResult::advance();
    SourceLocation Here;
    if (auto File = SM.getFileManager().getOptionalFileRef(F.getFilename().getValue()))
      Here = SM.translateFileLineCol(&File->getFileEntry(), F.getLine(),
                                   F.getColumn());
    if (Here.isInvalid())
      return mlir::WalkResult::advance();
    SourceRange R = In->getSourceRange();
    bool Inside = SM.isPointWithin(Here, SM.getExpansionLoc(R.getBegin()),
                                   SM.getExpansionLoc(R.getEnd()));
    if (Inside)
      Out = Here;
    return Inside ? mlir::WalkResult::interrupt() : mlir::WalkResult::advance();
  });
  return Out;
}

void Consumer::HandleTranslationUnit(ASTContext &Ctx) {
  DiagnosticsEngine &Diags = CI.getDiagnostics();
  if (Diags.hasErrorOccurred())
    return;
  FileRules R(CI.getSema(), CI.getHeaderSearchOpts().ResourceDir);
  R.BuiltInContract = [](StringRef N) { return libraryContract(N) != Lib::None; };
  // Every struct definition, and later each by the name of its CIR type. Not
  // by its own name: two functions can each define a different 'struct A',
  // and CIR calls the second "A.0".
  llvm::StringMap<const RecordDecl *> Records;
  SmallVector<const RecordDecl *, 32> Defs;
  SmallVector<const FunctionDecl *, 32> Functions;
  // '__unsafe' functions: not checked, but each is run through the checks once
  // to see whether it needed them off.
  SmallVector<const FunctionDecl *, 32> UnsafeFunctions;
  // Structs declared but defined nowhere in this file. One from a library
  // (glibc's 'struct _IO_FILE', which is FILE) holds the library's pointers;
  // one of the program's own may hold owners, defined in another file.
  SmallVector<const RecordDecl *, 8> Opaque;
  struct Collect : RecursiveASTVisitor<Collect> {
    SmallVectorImpl<const RecordDecl *> &Defs, &Opaque;
    Collect(SmallVectorImpl<const RecordDecl *> &D,
            SmallVectorImpl<const RecordDecl *> &O)
        : Defs(D), Opaque(O) {}
    llvm::SmallPtrSet<const RecordDecl *, 32> Seen;
    void add(const RecordDecl *RD) {
      if (RD->isThisDeclarationADefinition() && Seen.insert(RD).second)
        Defs.push_back(RD);
      else if (const auto *C = cast<RecordDecl>(RD->getCanonicalDecl());
               !RD->getDefinition() && Seen.insert(C).second)
        Opaque.push_back(C);
    }
    bool VisitRecordDecl(RecordDecl *RD) {
      add(RD);
      return true;
    }
    // A struct defined in a parameter list ('void f(struct P {...} *p)') is
    // in the function's own scope, which the traversal does not walk.
    bool VisitFunctionDecl(FunctionDecl *FD) {
      for (Decl *D : FD->decls())
        if (auto *RD = dyn_cast<RecordDecl>(D))
          add(RD);
      return true;
    }
  } C(Defs, Opaque);
  C.TraverseDecl(Ctx.getTranslationUnitDecl());

  for (DeclGroupRef G : Groups)
    for (Decl *D : G) {
      if (!R.mine(D))
        continue;
      if (auto *FD = dyn_cast<FunctionDecl>(D)) {
        if (!FD->isImplicit())
          R.function(FD);
        if (FD->isThisDeclarationADefinition())
          (R.trusted(FD) ? UnsafeFunctions : Functions).push_back(FD);
      } else if (auto *VD = dyn_cast<VarDecl>(D)) {
        R.global(VD);
      }
    }
  for (const RecordDecl *RD : Defs)
    if (R.mine(RD))
      for (const FieldDecl *F : RD->fields())
        R.field(F);
  if (Diags.hasErrorOccurred())
    return;

  // Unoptimized, whatever the program is compiled with: lifetime markers merge
  // the paths that leave a block.
  CodeGenOptions Opts = CI.getCodeGenOpts();
  Opts.OptimizationLevel = 0;
  Opts.DisableLifetimeMarkers = true;
  cir::CIRGenerator Gen(Diags, &CI.getVirtualFileSystem(), Opts);
  Gen.Initialize(Ctx);
  for (DeclGroupRef G : Groups)
    Gen.HandleTopLevelDecl(G);
  for (VarDecl *VD : Tentative)
    Gen.CompleteTentativeDefinition(VD);
  // Nothing calls an unused static function, but it is checked all the same.
  Gen.emitEvenIfUnused(Functions);
  Gen.emitEvenIfUnused(UnsafeFunctions);
  Gen.HandleTranslationUnit(Ctx);
  if (Diags.hasErrorOccurred() || !Gen.getModule())
    return;
  for (const RecordDecl *RD : Defs)
    if (StringRef N = Gen.getRecordTypeName(RD); !N.empty())
      Records[N] = RD;
  // A library's undefined struct is known as the library's (no owners of the
  // program's in it); the program's own stays unknown, which counts as owners.
  for (const RecordDecl *RD : Opaque)
    if (!R.mine(RD))
      if (StringRef N = Gen.getRecordTypeName(RD); !N.empty())
        Records.try_emplace(N, RD);
  mlir::PassManager PM(&Gen.getMLIRContext());
  // A jump past a declaration leaves uses its slot does not dominate, which the
  // verifier rejects. Here such a variable is one that may be unset.
  PM.enableVerifier(false);
  PM.addPass(mlir::createCIRFlattenCFGPass());
  PM.addPass(mlir::createGotoSolverPass());
  if (mlir::failed(PM.run(Gen.getModule()))) {
    R.error(SourceLocation(), "this file's ownership could not be checked");
    return;
  }
  llvm::DenseSet<const FunctionDecl *> Seen;
  SmallVector<cir::FuncOp, 32> Fns;
  SmallVector<std::pair<cir::FuncOp, const FunctionDecl *>, 8> Trials;
  // '_When' and other 'annotate' attributes name a place; they do nothing to it.
  Gen.getModule().walk([](mlir::Operation *Op) {
    if (auto P = mlir::dyn_cast<cir::PtrAnnotationOp>(Op)) {
      P.getResult().replaceAllUsesWith(P.getAddr());
      P.erase();
    } else if (mlir::isa<cir::VarAnnotationOp>(Op))
      Op->erase();
  });
  // A result kept past the end of the temporaries in its expression: stored
  // once, by the compiler, and only read after that.
  Gen.getModule().walk([](cir::FuncOp F) {
    if (F.isDeclaration())
      return;
    mlir::DominanceInfo Dom(F);
    SmallVector<cir::AllocaOp, 4> Slots;
    F.walk([&](cir::AllocaOp A) {
      if (A.getName() == "tmp.exprcleanup" &&
          mlir::isa<cir::PointerType>(A.getAllocaType()))
        Slots.push_back(A);
    });
    for (cir::AllocaOp A : Slots) {
      cir::StoreOp Store;
      SmallVector<cir::LoadOp, 2> Loads;
      bool Ok = true;
      for (mlir::Operation *U : A.getResult().getUsers()) {
        auto St = mlir::dyn_cast<cir::StoreOp>(U);
        if (auto L = mlir::dyn_cast<cir::LoadOp>(U))
          Loads.push_back(L);
        else if (St && !Store && St.getValue() != A.getResult())
          Store = St;
        else
          Ok = false;
      }
      for (cir::LoadOp L : Loads)
        Ok &= Store && Dom.properlyDominates(Store.getOperation(), L.getOperation());
      if (!Ok || !Store)
        continue;
      for (cir::LoadOp L : Loads) {
        L.getResult().replaceAllUsesWith(Store.getValue());
        L.erase();
      }
      Store.erase();
      A.erase();
    }
  });
  // '= {0}' fills a struct inside another with zeros, as a 'u8 *'. (Zeros are
  // null owners, so nothing can be freed twice or used after it.)
  Gen.getModule().walk([](cir::MemSetOp Op) {
    auto C = Op.getVal().getDefiningOp<cir::ConstantOp>();
    auto Zero = C ? mlir::dyn_cast<cir::IntAttr>(C.getValue()) : cir::IntAttr();
    auto ToVoid = Op.getDst().getDefiningOp<cir::CastOp>();
    auto ToByte = ToVoid ? ToVoid.getSrc().getDefiningOp<cir::CastOp>() : cir::CastOp();
    if (!Zero || !Zero.getValue().isZero() || !ToByte || !ToVoid->hasOneUse() ||
        !ToByte->hasOneUse() || !ToByte.getSrc().getDefiningOp<cir::GetMemberOp>())
      return;
    auto From = mlir::dyn_cast<cir::PointerType>(ToByte.getSrc().getType());
    auto To = mlir::dyn_cast<cir::PointerType>(ToByte.getType());
    auto Byte = To ? mlir::dyn_cast<cir::IntType>(To.getPointee()) : cir::IntType();
    if (!From || !mlir::isa<cir::RecordType>(From.getPointee()) || !Byte ||
        Byte.getWidth() != 8)
      return;
    Op.erase();
    ToVoid.erase();
    ToByte.erase();
  });
  Gen.getModule().walk([&](cir::FuncOp F) { Fns.push_back(F); });
  for (cir::FuncOp F : Fns) {
    if (F.isDeclaration())
      continue;
    const auto *FD =
        dyn_cast_or_null<FunctionDecl>(Gen.getDeclForMangledName(F.getSymName()));
    const FunctionDecl *Def = FD ? FD->getDefinition() : nullptr;
    if (Def && llvm::is_contained(UnsafeFunctions, Def))
      Trials.push_back({F, Def});
    if (!Def || !llvm::is_contained(Functions, Def))
      continue;
    Seen.insert(Def);
    FunctionCheck Check(R, Gen, F, Def, Records);
    if (std::optional<Rejected> Bad = Check.run()) {
      SourceLocation L = sourceOf(Ctx, Bad->Loc, Def);
      for (mlir::Location A : Bad->Around)
        if (L.isInvalid())
          L = sourceOf(Ctx, A, Def);
      L = L.isValid() ? L : Def->getLocation();
      R.error(L, Bad->Message);
      for (const auto &[At, Text] : Bad->Notes) {
        SourceLocation NL = At ? sourceOf(Ctx, At, Def) : L;
        if (NL.isValid())
          R.note(NL, Text);
      }
    }
  }
  for (const FunctionDecl *FD : Functions)
    if (!Seen.contains(FD))
      R.error(FD->getLocation(), "'" + FD->getNameAsString() +
                                     "' was not checked: it has no CIR");

  // A function's '__unsafe' turns its ownership checks off. One whose body
  // would pass them anyway is rejected, so a function that only needed a cast
  // does not silently lose them for every later edit. The trials run after
  // every checked function, which may rely on an '__unsafe' callee.
  SmallVector<std::pair<const FunctionDecl *, bool>, 8> Passed;
  for (auto [F, Def] : Trials) {
    unsigned Errors = 0;
    R.Counting = &Errors;
    FunctionCheck Check(R, Gen, F, Def, Records);
    bool Failed = Check.run().has_value();
    R.Counting = nullptr;
    Passed.push_back({Def, !Failed && Errors == 0});
  }
  // (This also stands in for Sema's unused-'__unsafe' warning on functions.)
  for (auto [Def, Clean] : Passed) {
    if (!Clean || FileRules::signatureNeedsUnsafe(Def) ||
        R.ReliesOnUnsafe.contains(Def))
      continue;
    R.error(Def->getLocation(),
            "'" + Def->getNameAsString() +
                "' is '__unsafe', which turns off its ownership checks, but "
                "its body passes them; keep them on: remove '__unsafe' from "
                "the function and put only the lines that need it in an "
                "'__unsafe { }' block");
  }
  // Sema left this report to now (see InitializeSema): the blocks that only
  // follow '_Unchecked' pointers have just been marked used.
  CI.getSema().emitSafeCUnusedUnsafeWarnings();
}

class Action : public WrapperFrontendAction {
public:
  explicit Action(std::unique_ptr<FrontendAction> Inner)
      : WrapperFrontendAction(std::move(Inner)) {}

protected:
  std::unique_ptr<ASTConsumer> CreateASTConsumer(CompilerInstance &CI,
                                                 StringRef File) override {
    std::unique_ptr<ASTConsumer> Inner =
        WrapperFrontendAction::CreateASTConsumer(CI, File);
    if (!Inner)
      return nullptr;
    std::vector<std::unique_ptr<ASTConsumer>> Both;
    Both.push_back(std::make_unique<Consumer>(CI));
    Both.push_back(std::move(Inner));
    return std::make_unique<MultiplexConsumer>(std::move(Both));
  }
};

} // namespace

std::unique_ptr<FrontendAction>
cir::wrapWithSafeCOwnership(std::unique_ptr<FrontendAction> Inner) {
  return std::make_unique<Action>(std::move(Inner));
}
