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
#include "mlir/IR/IRMapping.h"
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
  std::string Name; // empty: it came from a place declared '_Owned'
  SmallVector<std::string, 2> Closers;
  // What frees the memory in the end: the closer, or if that is a function of
  // this program, what the closer's own parameter says ('free' or 'f' of
  // '_Owned_by(f)'). Empty: different on different paths.
  std::string Family;
  // The place is a library's struct that several functions free, and does not
  // say which.
  bool Unsaid = false;
};
// An owner that two paths made with allocators no one function frees.
static const Maker MixedMaker;

// The pool a borrow points into, which decides what an '_In_pool' field may
// hold: an owner variable it was allocated from (Root only), an owning field
// of a variable (Root, the Path to the struct and the Field: 'c->pool'), or a
// pointer parameter (the block argument: the pool it is in, equal to no
// other). Empty: no pool the checker can name. It never decides what dies;
// the borrow tree does.
struct Home {
  Value Root;
  SmallVector<unsigned, 2> Path;
  const clang::FieldDecl *Field = nullptr;
  explicit operator bool() const { return bool(Root); }
  bool operator==(const Home &O) const {
    return Root == O.Root && Field == O.Field &&
           ArrayRef<unsigned>(Path) == ArrayRef<unsigned>(O.Path);
  }
  bool operator!=(const Home &O) const { return !(*this == O); }
};

struct Node {
  enum Kind { Own, Dead, Static, Borrow } K = Dead;
  const Maker *Made = nullptr; // Own: null when not known
  Value Parent;          // Borrow
  bool Capable = false;  // Borrow: may change what the object owns
  std::string Why;       // Dead: what ended it
  // Dead: ... which was only that the paths into this block disagree on it.
  mlir::Block *JoinedAt = nullptr;
  // Borrow: exactly this field of what Parent means now. Dropped whenever the
  // node is hung from something else ('n = n->next' makes a field of the old n a
  // part of what n came from, and no one field of that).
  int Field = -1;
  mlir::Type Record;
  bool Same = false; // Borrow: the very pointer Parent is now. Dropped likewise.
  // Borrow: points into a block a pool allocator handed out, which a later
  // allocation from the pool keeps. Kept by 'hang': the memory is the same.
  bool Block = false;
  Home H; // Borrow: the pool it points into, if known
  // Own: known to be null on this path, so it holds nothing. Dead: on another
  // path it was not freed, which a return reports.
  bool Null = false, Leaky = false;
  // The call to 'realloc' (its result) this owner came from, until the program
  // tests it: null means the call failed.
  Value Grew;
  // Dead: given to that call, which leaves the block alone when it fails. On
  // the branch where the result is null this is an owner again, of what Before
  // made. Leaky if it held a block, and not if it was null.
  Value Awaits;
  const Maker *Before = nullptr;
  // Static: only null was stored on every path here, no static data. A join
  // with a borrow into a pool then keeps the pool: the variable is null or a
  // block of it.
  bool OnlyNull = false;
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
           Leaky == O.Leaky && Made == O.Made && Grew == O.Grew &&
           Awaits == O.Awaits && (!Awaits || Before == O.Before);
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

/// A fact that copies of a state share until one of them changes it. Every
/// branch copies the state, and few statements change more than a fact or two.
template <class T> class Shared {
  struct Box : llvm::RefCountedBase<Box> {
    T V;
    Box(T V) : V(std::move(V)) {}
  };
  llvm::IntrusiveRefCntPtr<Box> P;

public:
  Shared() = default;
  Shared(T V) : P(llvm::makeIntrusiveRefCnt<Box>(std::move(V))) {}
  const T &operator*() const { return P->V; }
  const T *operator->() const { return &P->V; }
  /// To change it: this state's own copy.
  T &edit() {
    if (!P)
      P = llvm::makeIntrusiveRefCnt<Box>(T());
    else if (P->UseCount() != 1)
      P = llvm::makeIntrusiveRefCnt<Box>(P->V);
    return P->V;
  }
  /// The very same fact, not only an equal one.
  bool is(const Shared &O) const { return P == O.P; }
};

struct State {
  llvm::MapVector<Value, Shared<Node>> N;
  // Absent: the variable is not declared on this path. Fields() with nothing
  // empty: nothing known.
  llvm::DenseMap<Value, Shared<Fields>> F;
  // The local arrays of owners that were given one on some path here. Elements
  // are not told apart: a loop that frees each one can't be told from a loop
  // that frees some, so Taken stands for both. Where paths meet, the larger.
  enum Given { Once, Often, Taken };
  llvm::DenseMap<Value, Given> Arrays;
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
  bool Zeroed = false, Typed = false; // Owner; Pointer when Fresh
  bool Fresh = false; // Pointer: a pool allocator's result, given no type yet
  bool Table = false; // Static: inside a constant table of static pointers
  // Static: a '_Thread_local' variable's address. Valid in this thread, but
  // gone when it ends, so it is not '_Static' (found by review 2026-11-29: a
  // thread kept '&tls' of a thread that had ended).
  bool ThreadLocal = false;
  bool Took = false;  // Owner: moved out by '_Take'; dropped unused, it is let go
};

struct Rejected {
  mlir::Location Loc;
  SafeCRule Rule;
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

/// The declaration of each struct and union type ClangIR made.
using RecordMap = llvm::DenseMap<mlir::Type, const RecordDecl *>;

class FunctionCheck {
  FileRules &R;
  cir::CIRGenerator &Gen;
  cir::FuncOp Fn;
  const FunctionDecl *FD;
  FileRules::LocalScopes Locals;
  SmallVector<std::pair<const StmtExpr *, std::string>, 4> StmtExprs;
  const RecordMap &Records;

  llvm::DenseMap<Value, Val> Vals;
  struct Var {
    const VarDecl *VD = nullptr; // null for the return slot
    // The type of a struct the program gave no name, such as a compound
    // literal; null for the rest.
    const RecordDecl *Unnamed = nullptr;
    std::string Scope, Name;
    bool Pointer = false, Owned = false, Capable = true;
    const RecordDecl *View = nullptr;
    bool UncheckedResult = false;
    // A view the program has no name for: its blocks are checked where it is
    // copied to one that has.
    bool Temporary = false;
  };
  // In the order they are declared: the first one that still owns memory at a
  // return is the one named, the same in every run.
  llvm::MapVector<Value, Var> Vars;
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
                const RecordMap &Records)
      : R(R), Gen(Gen), Fn(Fn), FD(FD), Records(Records) {}
  std::optional<Rejected> run();
  /// After a failure: the block whose paths would each have to be checked on
  /// their own for this use to have a rule. Null if that would not help.
  mlir::Block *SplitAt = nullptr;
  /// This check renamed the pointers of a '_View' in the function itself, so it
  /// can't be checked a second time.
  bool NamedViews = false;

private:
  std::optional<Rejected> Failure;
  bool Failed() const { return Failure.has_value(); }
  void fail(SafeCRule Rule, const Twine &M) {
    if (Failure)
      return;
    Failure = Rejected{Cur ? Cur->getLoc() : Fn.getLoc(), Rule, M.str()};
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
      const RecordDecl *RD = recordOf(RT);
      return !RD || R.hasOwners(R.Ctx.getCanonicalTagType(RD));
    }
    return false;
  }
  /// A library struct a types file restated with its fields annotated
  /// (mergeSafeCTypesRecord).
  bool typesRecord(mlir::Type T) const {
    const RecordDecl *RD = recordOf(T);
    if (!RD)
      return false;
    for (const auto *A : RD->specific_attrs<AnnotateAttr>())
      if (A->getAnnotation() == "safec_types")
        return true;
    return false;
  }
  bool libraryRecord(mlir::Type T) const {
    const RecordDecl *RD = recordOf(T);
    return RD && !R.mine(RD);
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

  /// The local variable P points into, if arrays of owners are part of it.
  Value ownerArray(Value P) const {
    Value Root = rootOf(*S, P);
    auto A = Root ? Root.getDefiningOp<cir::AllocaOp>() : cir::AllocaOp();
    return A && hasOwnerArray(A.getAllocaType()) ? Root : Value();
  }
  bool hasOwnerArray(mlir::Type T) const {
    if (auto A = mlir::dyn_cast<cir::ArrayType>(T))
      return ownersIn(A.getElementType());
    if (auto RT = mlir::dyn_cast<cir::RecordType>(T))
      if (const RecordDecl *RD = recordOf(RT); RD && R.mine(RD))
        return llvm::any_of(RT.getMembers(), [&](mlir::Type M) { return hasOwnerArray(M); });
    return false;
  }
  void takenFrom(Value P) {
    if (Value A = ownerArray(P))
      if (auto It = S->Arrays.find(A); It != S->Arrays.end())
        It->second = State::Taken;
  }
  /// The array A was given an owner, and nothing was taken out of it.
  bool lostElements(Value A, const Twine &When) {
    auto It = S->Arrays.find(A);
    if (It == S->Arrays.end() || It->second == State::Taken)
      return false;
    fail(SafeCRule::MayLeak,
         (Vars.lookup(A).VD ? nameOf(A) : std::string("this unnamed array")) +
             " was given memory to own, and nothing is taken out of it " + When +
             "; free each element (free(_Take(...))), or give it away");
    return true;
  }

  const Node *node(Value V) const { return node(*S, V); }
  /// To change it. Ends what a pointer from node() to the same fact points to.
  Node *edit(Value V) {
    auto It = S->N.find(V);
    return It == S->N.end() ? nullptr : &It->second.edit();
  }
  static const Node *node(const State &St, Value V) {
    auto It = St.N.find(V);
    return It == St.N.end() ? nullptr : &*It->second;
  }
  static bool isAncestor(const State &St, Value A, Value Of) {
    // A chain without a cycle has no more links than there are nodes.
    for (size_t I = 0; Of && I <= St.N.size(); ++I) {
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
    for (Value P = N ? N->Parent : Value(); P && Out.size() <= St.N.size();) {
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
  const Node *live(Value V, const Twine &What) {
    const Node *N = node(V);
    if (!N)
      fail(SafeCRule::ReadBeforeSet, nameOf(V) + " may be unset here");
    else if (N->K == Node::Dead) {
      bool First = !Failure;
      if (First)
        SplitAt = N->JoinedAt;
      fail(SafeCRule::UseAfterEnd,
           ended(V, What.str(), N->Why.empty() ? StringRef("it ended") : StringRef(N->Why)));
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
    const Node *N = node(V);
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
    Node D;
    D.Why = Why.str();
    D.Tell = std::move(T);
    S->N[V] = std::move(D);
  }
  template <class Pred>
  void killIf(Pred P, const Twine &Why, StringRef Note = "", StringRef After = "") {
    SmallVector<Value, 8> Out;
    for (auto &KV : S->N)
      if (KV.second->K == Node::Borrow && P(KV.first))
        Out.push_back(KV.first);
    // What hangs off one that ends ends too: cut off from its root, nothing
    // could end it later.
    llvm::DenseSet<Value> Ended(Out.begin(), Out.end());
    for (auto &KV : S->N)
      if (KV.second->K == Node::Borrow && !Ended.contains(KV.first))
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
    Node *N = edit(Res);
    if (!M || !N || N->K != Node::Borrow)
      return;
    auto RT = mlir::dyn_cast<cir::RecordType>(pointee(M.getAddr().getType()));
    if (!RT || RT.isUnion())
      return;
    N->Field = M.getIndex();
    N->Record = RT;
  }
  /// The struct or union ClangIR made this type for; null if it isn't one, or
  /// has no definition here.
  const RecordDecl *recordOf(mlir::Type T) const {
    return T ? Records.lookup(T) : nullptr;
  }
  /// The owning pointer fields of a struct, by path, through the structs it
  /// embeds. (Not arrays of owners: their elements are not followed.)
  void leaves(const RecordDecl *RD, Fields::Path &At,
              SmallVectorImpl<Fields::Path> &Out) const {
    if (!RD || RD->isUnion() || !R.mine(RD))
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
    } else if (VIt != Vars.end() && VIt->second.Unnamed) {
      RD = VIt->second.Unnamed;
      Out = "(unnamed " + QualType(R.Ctx.getCanonicalTagType(RD)).getAsString() + ")";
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
    if (VIt == Vars.end())
      return nullptr;
    const RecordDecl *RD = VIt->second.Unnamed;
    if (const VarDecl *VD = VIt->second.VD)
      RD = (VIt->second.Pointer ? VD->getType()->getPointeeType() : VD->getType())
               ->getAsRecordDecl();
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
      if (It == S->F.end() || !It->second->empty(Full))
        return Full;
    }
    return std::nullopt;
  }
  /// Every owning field under a place becomes empty, or unknown.
  void setFields(Value Root, ArrayRef<unsigned> Prefix, bool Empty) {
    if (Prefix.empty()) {
      if (Empty) {
        S->F[Root] = Fields();
        S->F[Root].edit().AllEmpty = true;
      } else {
        S->F[Root] = Fields();
      }
      return;
    }
    Fields &Fs = S->F[Root].edit();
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
  /// The maker of a block that one of two paths made.
  const Maker *joinMakers(const Maker *X, const Maker *Y) {
    if (X == Y || !X || !Y)
      return X == Y ? X : nullptr;
    if (X->Family != Y->Family)
      return &MixedMaker;
    return X->Closers == Y->Closers ? X : familyMaker(X->Family);
  }
  /// What A, an owner, holds would be lost now.
  bool lost(Value A, const Twine &When) {
    const Node *N = node(A);
    if (!N || !holds(*N))
      return false;
    if (N->Awaits) {
      fail(SafeCRule::MayLeak,
           nameOf(A) + " still owns its memory " + When +
               " if 'realloc' failed; keep the result in another variable, and "
               "where that is null free " + nameOf(A));
      return true;
    }
    fail(SafeCRule::MayLeak,
         nameOf(A) +
             (N->K == Node::Dead ? " may still own memory (it is not freed on every path) "
                                 : " still owns memory ") +
             When + "; free it first, or give it away" + inferredOwner(A));
    return true;
  }
  /// The owners a return would lose: variables, and results never kept.
  void leaks() {
    for (auto &KV : S->N) {
      if (!holds(*KV.second))
        continue;
      auto VIt = Vars.find(KV.first);
      bool Var = VIt != Vars.end() && VIt->second.Owned && !VIt->second.Name.empty();
      Val *X = val(KV.first);
      // ('(void)_Take(p)' lets it go on purpose.)
      bool Result = !Var && X && X->K == Val::Owner && !(X->Took && KV.first.use_empty());
      if (Var && lost(KV.first, "when the function returns"))
        return;
      if (Result && holds(*KV.second) && KV.second->Awaits)
        return fail(SafeCRule::MayLeak,
                    "if 'realloc' fails, the block it was given is still "
                    "allocated and nothing holds it; put the block in an "
                    "'_Owned' variable first, and free that where the result is "
                    "null");
      if (Result && holds(*KV.second))
        return fail(SafeCRule::MayLeak,
                    "this call's result owns memory that is never freed; keep it in an "
                    "'_Owned' variable and free it, or cast it to (void) only if it "
                    "is freed elsewhere");
    }
  }
  /// 'if ((p = malloc(n)) == NULL)' tests the value that was stored, not a
  /// load of 'p'. The address of 'p', when nothing between the store and At
  /// could change what it holds or end what V points to.
  static Value justStoredTo(Value V, mlir::Operation *At) {
    for (unsigned I = 0; V && I < 4; ++I) {
      for (mlir::Operation *U : V.getUsers()) {
        auto St = mlir::dyn_cast<cir::StoreOp>(U);
        if (!St || St.getValue() != V || St->getBlock() != At->getBlock())
          continue;
        for (mlir::Operation *Op = St->getNextNode(); Op; Op = Op->getNextNode()) {
          if (Op == At)
            return St.getAddr();
          if (!mlir::isa<cir::ConstantOp, cir::CastOp, cir::CmpOp, cir::NotOp>(Op))
            break;
        }
      }
      auto Cast = V.getDefiningOp<cir::CastOp>();
      V = Cast && Cast.getKind() == cir::CastKind::bitcast ? Cast.getSrc() : Value();
    }
    return Value();
  }
  /// The pointer that a branch tests for null: (owner variable, true when the
  /// test is true means null).
  /// (The pointer's load, for a field: see fieldNullTest.)
  mutable cir::LoadOp TestedLoad;
  std::optional<std::pair<Value, bool>> nullTest(Value C, mlir::Operation *Branch) const {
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
          if (!L) {
            if (Value To = justStoredTo(Cast.getSrc(), Branch))
              return std::make_pair(To, Flip);
            return std::nullopt;
          }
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
        bool EqMeansNull = Cmp.getKind() == cir::CmpOpKind::eq;
        if (!L) {
          if (Value To = P ? justStoredTo(P, Branch) : Value())
            return std::make_pair(To, EqMeansNull != Flip);
          return std::nullopt;
        }
        TestedLoad = L;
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
  /// With KeepBlocks (a pool allocator's call), what points into a block the
  /// pool handed out lives on; a borrow of the pool's own fields still ends.
  void mutate(Value V, const Twine &Why, StringRef Act, StringRef After,
              bool KeepBlocks = false) {
    const Node *N = live(V, "change");
    if (!N)
      return;
    if (N->K == Node::Static)
      return fail(SafeCRule::NotTheOwner, "this points at static data, which owns nothing");
    if (N->K == Node::Borrow && !N->Capable)
      return fail(SafeCRule::NotTheOwner,
                  "this pointer is 'const' or was made from one that is, so what "
                  "its object owns cannot be changed through it; take a pointer "
                  "that is not 'const', or if a call returned it for the caller "
                  "to free, declare that result '_Owned'");
    Value Root = rootOf(*S, V);
    // A caller keeps its blocks across a call that is given their pool for
    // '_In_pool_of' parameters or result (call): so here the pool changes
    // only by a call that ends no block.
    if (!KeepBlocks)
      if (auto BA = mlir::dyn_cast_or_null<mlir::BlockArgument>(Root);
          BA && BA.getOwner()->isEntryBlock() &&
          BA.getOwner()->getParentOp() == Fn.getOperation() &&
          BA.getArgNumber() < FD->getNumParams() &&
          namedPool(FD, BA.getArgNumber()))
        return fail(SafeCRule::PoolEnded,
                    "'" + FD->getParamDecl(BA.getArgNumber())->getNameAsString() +
                        "' is the pool of an '_In_pool_of' parameter, so callers "
                        "rely on its blocks staying alive across this call, and this "
                        "may free some; only allocate from it here, or pass it to "
                        "functions that take it the same way");
    SmallVector<Value, 8> Anc = ancestors(*S, V);
    killIf(
        [&](Value X) {
          if (KeepBlocks && inBlock(X))
            return false;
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
  /// V is null: the literal, or read from a variable that holds only null
  /// on every path here.
  bool isNull(Value V) {
    Val *X = val(V);
    if (!X)
      return false;
    if (X->K == Val::Null)
      return true;
    const Node *N = X->K == Val::Pointer ? node(X->Of) : nullptr;
    return N && N->K == Node::Static && N->OnlyNull;
  }
  /// X, or a borrow it was made from, points into a pool's block.
  bool inBlock(Value X) const { return inBlock(*S, X); }
  static bool inBlock(const State &St, Value X) {
    for (unsigned I = 0; X && I < 1000; ++I) {
      const Node *N = node(St, X);
      if (!N || N->K != Node::Borrow)
        return false;
      if (N->Block)
        return true;
      X = N->Parent;
    }
    return false;
  }
  /// V was read from an '_In_pool' field of what parameter K points to,
  /// directly or through more such fields ('f->cur', 'f->cur->next'), or is
  /// the return slot when each store to it is such a value or null: a block
  /// of the pool K's struct is in (H2). K is the untagged root, so its node
  /// is not marked a block. Only that exact shape: a field of a local copy
  /// or of an '_In_pool_of' field is not matched. Which store reaches the
  /// return does not matter: K cannot be reassigned while it names the
  /// result's pool, so every such read is a block of the same pool.
  bool inPoolFieldOfParam(Value V, int K) {
    auto L = V.getDefiningOp<cir::LoadOp>();
    if (!L)
      return false;
    Value Slot = L.getAddr();
    auto It = Vars.find(Slot);
    if (It == Vars.end() || It->second.VD || !Slot.getDefiningOp<cir::AllocaOp>())
      return fieldOfParam(V, K);
    bool Any = false;
    for (mlir::Operation *U : Slot.getUsers()) {
      auto St = mlir::dyn_cast<cir::StoreOp>(U);
      if (!St) {
        if (auto UL = mlir::dyn_cast<cir::LoadOp>(U); UL && UL.getAddr() == Slot)
          continue;
        return false;
      }
      if (St.getAddr() != Slot)
        return false;
      Value SV = St.getValue();
      if (auto C = SV.getDefiningOp<cir::ConstantOp>();
          C && mlir::isa<cir::ConstPtrAttr>(C.getValue()) &&
          mlir::cast<cir::ConstPtrAttr>(C.getValue()).isNullValue())
        continue;
      if (!fieldOfParam(SV, K))
        return false;
      Any = true;
    }
    return Any;
  }
  /// V is a load of an '_In_pool' field of parameter K's struct, or of such a
  /// field of a value that is one.
  bool fieldOfParam(Value V, int K) {
    for (unsigned Depth = 0; Depth < 64; ++Depth) {
      auto L = V.getDefiningOp<cir::LoadOp>();
      if (!L)
        return false;
      Value Addr = L.getAddr();
      if (auto M = Addr.getDefiningOp<cir::GetMemberOp>()) {
        if (!inPool(fieldOf(Addr)))
          return false;
        V = M.getAddr();
        continue;
      }
      // The load of the parameter itself, which cannot be reassigned while
      // it names the result's pool. Its slot is only stored by the entry
      // copy of the argument and only loaded, so no alias rewrites it.
      auto It = Depth ? Vars.find(Addr) : Vars.end();
      const auto *P = It != Vars.end() ? dyn_cast_or_null<ParmVarDecl>(It->second.VD) : nullptr;
      if (!P || int(P->getFunctionScopeIndex()) != K)
        return false;
      for (mlir::Operation *U : Addr.getUsers()) {
        if (auto UL = mlir::dyn_cast<cir::LoadOp>(U); UL && UL.getAddr() == Addr)
          continue;
        auto St = mlir::dyn_cast<cir::StoreOp>(U);
        if (!St || St.getAddr() != Addr || St.getValue() != Fn.getArgument(K))
          return false;
      }
      return true;
    }
    return false;
  }
  /// V points into a pool's block: made from one, or a pointer to a struct
  /// with '_In_pool' fields, which lives only in a pool's memory (F2).
  bool blockPointer(Value V) {
    Val *X = val(V);
    if (!X || X->K != Val::Pointer)
      return false;
    if (inBlock(X->Of))
      return true;
    auto PT = mlir::dyn_cast<cir::PointerType>(V.getType());
    return PT && poolStructType(PT.getPointee());
  }
  /// A struct with '_In_pool' fields, or an array of them (F2).
  bool poolStructType(mlir::Type T) const {
    while (auto A = mlir::dyn_cast<cir::ArrayType>(T))
      T = A.getElementType();
    const RecordDecl *RD = recordOf(T);
    return RD && R.poolStruct(R.Ctx.getCanonicalTagType(RD));
  }
  /// The pool the pointer value V points into, if known.
  Home homeOf(Value V) {
    Val *X = val(V);
    if (!X || (X->K != Val::Pointer && X->K != Val::Address))
      return Home();
    const Node *N = node(X->Of);
    return N && N->K == Node::Borrow ? N->H : Home();
  }
  /// The pool a handle passed to an allocator is the handle of: an owner
  /// variable, an owning field read through a variable ('c->pool'), or the
  /// home of a borrowed handle (a parameter, an '_In_pool' field).
  Home handleHome(Value Arg) {
    Val *X = val(Arg);
    if (X && X->K == Val::OwnerOf)
      return Home{X->Of, {}};
    if (auto L = Arg.getDefiningOp<cir::LoadOp>())
      if (L.getAddr().getDefiningOp<cir::GetMemberOp>())
        if (const FieldDecl *F = fieldOf(L.getAddr()); F && isOwned(F->getType()))
          return fieldHome(L.getAddr(), F);
    return homeOf(Arg);
  }
  /// The pool owned by field F of the struct that the member address Addr is
  /// a field of ('c->data' gives 'c->pool' for F = pool), if its place is known.
  Home fieldHome(Value Addr, const FieldDecl *F) {
    auto Pl = place(Addr);
    if (!F || !Pl || Pl->second.empty())
      return Home();
    return Home{Pl->first,
                SmallVector<unsigned, 2>(Pl->second.begin(), Pl->second.end() - 1), F};
  }
  /// 'c->pool' for a home in an owning field.
  std::string fieldName(const Home &H) const {
    bool Ptr = Vars.lookup(H.Root).Pointer;
    std::string Base = H.Path.empty() ? Vars.lookup(H.Root).Name
                                      : StringRef(pathName(H.Root, H.Path)).trim('\'').str();
    return "'" + Base + (H.Path.empty() && Ptr ? "->" : ".") +
           H.Field->getNameAsString() + "'";
  }
  /// F5: the owning field at OwnerAddr was emptied or reset by Op (What says
  /// how). Each '_In_pool_of' field that names it is set to null through the
  /// same variable before any call, branch or return, so none is read
  /// pointing into a pool that is gone.
  void dependentsNulled(mlir::Operation *Op, Value OwnerAddr, const Twine &What) {
    const FieldDecl *F = fieldOf(OwnerAddr);
    SmallVector<const FieldDecl *, 2> Need = poolDependents(F);
    if (Need.empty() || Failed())
      return;
    Home H = fieldHome(OwnerAddr, F);
    if (!H)
      return fail(SafeCRule::PoolLifetime, "'" + Need[0]->getNameAsString() +
                                               "' points into the pool '" + F->getNameAsString() +
                                               "' owns, and is set to null with it; "
                                               "reach the struct through a variable");
    for (mlir::Operation *Q = Op->getNextNode(); Q && !Need.empty(); Q = Q->getNextNode()) {
      if (auto St = mlir::dyn_cast<cir::StoreOp>(Q)) {
        auto C = St.getValue().getDefiningOp<cir::ConstantOp>();
        const FieldDecl *SF = fieldOf(St.getAddr());
        Home SH = fieldHome(St.getAddr(), SF);
        if (C && C.isNullPtr() && SH.Root == H.Root &&
            ArrayRef<unsigned>(SH.Path) == ArrayRef<unsigned>(H.Path))
          llvm::erase(Need, SF);
        continue;
      }
      // (A read now would outlive the pool: it hangs from the struct, not
      // from the owner that is destroyed next.)
      if (auto Ld = mlir::dyn_cast<cir::LoadOp>(Q);
          Ld && llvm::is_contained(Need, fieldOf(Ld.getAddr())))
        break;
      if (mlir::isa<cir::CallOp>(Q) || Q->hasTrait<mlir::OpTrait::IsTerminator>())
        break;
    }
    if (Need.empty())
      return;
    Home D = H;
    D.Field = Need[0];
    fail(SafeCRule::PoolLifetime, fieldName(D) + " points into the pool " + fieldName(H) +
                                      " held, which " + What + "; set " + fieldName(D) +
                                      " to null right after, before any "
                                      "call, branch or return");
  }
  std::string homeName(const Home &H) const {
    if (H.Field)
      return "the pool " + fieldName(H);
    if (auto BA = mlir::dyn_cast<mlir::BlockArgument>(H.Root))
      if (BA.getArgNumber() < FD->getNumParams())
        return "the pool of parameter '" +
               FD->getParamDecl(BA.getArgNumber())->getNameAsString() + "'";
    return "the pool " + nameOf(H.Root);
  }
  /// Variable A is given another value: a home named through it, 'A->pool',
  /// names another pool now.
  void forgetHomes(Value A) {
    for (auto &KV : S->N)
      if (KV.second->H.Root == A)
        KV.second.edit().H = Home();
  }
  /// V is about to mean something else: its borrows now hang off its parent.
  void reparent(Value V) {
    const Node *N = node(V);
    Value P = N ? N->Parent : Value();
    // (What was made from a block is still inside it.)
    bool Blk = inBlock(V);
    for (auto &KV : S->N)
      if (KV.second->Parent == V) {
        if (P) {
          KV.second.edit().hang(P);
          KV.second.edit().Block |= Blk;
        } else {
          KV.second = Node();
          KV.second.edit().Why = "its source was reassigned";
        }
      }
  }
  void moveOwner(Value V, const Twine &Why) {
    const Node *N = live(V, Why);
    if (!N)
      return;
    if (N->K != Node::Own)
      return fail(SafeCRule::NotTheOwner, "this is not an owner");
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
    S->N[V].edit().Why = W;
    if (Cur && !Note.empty()) {
      S->N[V].edit().Tell.EndAt = Cur->getLoc();
      S->N[V].edit().Tell.Note = Note;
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
      fail(SafeCRule::NoOwnershipRule, What + ": this value has no ownership rule");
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
      fail(SafeCRule::UncheckedPointer,
           "an '_Unchecked' pointer is followed only inside '__unsafe'");
      return std::nullopt;
    case Val::View:
    case Val::ViewAt:
      fail(SafeCRule::ViewUse, What + ": a '_View' is used by its fields");
      return std::nullopt;
    case Val::Static:
    case Val::Function:
    case Val::Null:
      return Value();
    case Val::Owner:
      if (!node(V)) {
        fail(SafeCRule::UseAfterEnd, What + ": this owner has already moved");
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
  /// Reports freeing Arg with 'Name' (of the given family) when what made it
  /// names other functions for that.
  bool madeForAnother(Value Arg, StringRef Family, StringRef Name) {
    Value A = Arg;
    for (unsigned I = 0; I < 8; ++I)
      if (auto C = A.getDefiningOp<cir::CastOp>(); C && C.getKind() == cir::CastKind::bitcast)
        A = C.getSrc();
    Val *AV = val(A);
    const Node *N = AV && AV->K == Val::OwnerOf ? node(AV->Of) : node(A);
    if (!N) // (a cast to 'void *' carries the owner's node)
      N = node(Arg);
    if (!N || N->K != Node::Own || !N->Made || N->Null ||
        llvm::is_contained(N->Made->Closers, Family))
      return false;
    if (N->Made->Unsaid)
      fail(SafeCRule::WrongDeallocator, "several functions free this library's struct; say on the "
                                        "declaration which one frees it, as in '_Owned_by(" +
                                            Name + ")'");
    else if (N->Made->Closers.empty())
      fail(SafeCRule::WrongDeallocator, "this comes from different allocators on different paths, "
                                        "which different functions free; free it on each path");
    else if (N->Made->Name.empty())
      fail(SafeCRule::WrongDeallocator, "this is declared as freed by '" + N->Made->Closers[0] +
                                            "', not '" + Name + "'" +
                                            (Family == "free"
                                                 ? ""
                                                 : "; if '" + Name + "' frees it, declare it "
                                                   "'_Owned_by(" + Name + ")'"));
    else
      fail(SafeCRule::WrongDeallocator, "this was made by '" + N->Made->Name + "', so '" +
                                            N->Made->Closers[0] + "' must free it, not '" + Name +
                                            "'");
    return true;
  }
  static std::string freedBy(QualType T) {
    StringRef By = safec::ownedBy(T);
    return By.empty() ? "free" : By.str();
  }
  /// What frees memory whose closers are these (see Maker::Family).
  std::string familyOf(ArrayRef<std::string> Closers) {
    if (llvm::is_contained(Closers, "free"))
      return "free";
    for (auto &KV : R.deallocs())
      if (KV.first->getName() == Closers[0]) {
        const FunctionDecl *D = KV.first;
        if (ours(D) && !R.addedContract(D) && KV.second < D->getNumParams()) {
          QualType T = D->getParamDecl(KV.second)->getType();
          if (!safec::ownedBy(T).empty() || !R.isLibraryRecord(T))
            return freedBy(T);
          std::string Usual = libraryCloser(T);
          return Usual.empty() ? Closers[0] : Usual;
        }
      }
    return Closers[0];
  }
  /// The function that frees a library's struct when its declaration names
  /// none: the one the library's allocators name. '?' if they name several,
  /// and empty if none is known.
  std::string libraryCloser(QualType T) {
    T = R.Ctx.getBaseElementType(T)->getPointeeType();
    // ('popen' makes a 'FILE' too, which only 'pclose' closes.)
    if (QualType File = R.Ctx.getFILEType(); !File.isNull() && R.Ctx.hasSameUnqualifiedType(T, File))
      return "fclose";
    std::string Out;
    for (auto &KV : R.deallocs()) {
      const FunctionDecl *D = KV.first;
      if ((ours(D) && !R.addedContract(D)) || KV.second >= D->getNumParams())
        continue;
      QualType P = D->getParamDecl(KV.second)->getType();
      if (!P->isPointerType() || !R.Ctx.hasSameUnqualifiedType(P->getPointeeType(), T))
        continue;
      if (!Out.empty() && Out != D->getName())
        return "?";
      Out = D->getName().str();
    }
    return Out;
  }
  const Maker *familyMaker(const std::string &Family) {
    return &Makers.try_emplace("=" + Family, Maker{"", {Family}, Family}).first->second;
  }
  /// The maker of an owner that came out of a place of type T: the type says
  /// what frees it. (Null for a library's struct, which its library frees.)
  const Maker *declaredMaker(QualType T) {
    if (T.isNull() || !isOwned(T))
      return nullptr;
    if (safec::ownedBy(T).empty() && R.isLibraryRecord(T)) {
      std::string Usual = libraryCloser(T);
      if (Usual == "?")
        return &Makers.try_emplace("?", Maker{"", {}, "", true}).first->second;
      return Usual.empty() ? nullptr : familyMaker(Usual);
    }
    return familyMaker(freedBy(T));
  }
  /// The declared type of the owner at Addr: a field, a global, a variable, or
  /// what an owner out parameter points to. (Null if not known, which is read
  /// as a plain '_Owned'.)
  QualType declaredType(Value Addr) const {
    if (const FieldDecl *F = fieldOf(Addr))
      return F->getType();
    if (auto L = Addr.getDefiningOp<cir::LoadOp>(); L && ownerOutValue(Addr))
      if (auto It = Vars.find(L.getAddr()); It != Vars.end() && It->second.VD)
        return It->second.VD->getType()->getPointeeType();
    if (auto G = addrRoot(Addr).getDefiningOp<cir::GetGlobalOp>())
      if (const VarDecl *D = globalDecl(G))
        return D->getType();
    if (auto It = Vars.find(Addr); It != Vars.end() && It->second.VD &&
                                   !safec::ownedBy(It->second.VD->getType()).empty())
      return It->second.VD->getType();
    return QualType();
  }
  /// The pointer type of A if it points to a library's struct, else T.
  QualType typeOfRecord(Value A, QualType T) const {
    if (const RecordDecl *RD = recordOf(pointee(A.getType())))
      return R.Ctx.getPointerType(R.Ctx.getCanonicalTagType(RD));
    return T;
  }
  /// Reports moving Arg to a place whose type (or Need, if given) says another
  /// function frees it: from there on only the type is known.
  bool forgetsMaker(Value Arg, QualType Dest, const Twine &Where, std::string Need = "") {
    Value A = Arg;
    for (unsigned I = 0; I < 8; ++I)
      if (auto C = A.getDefiningOp<cir::CastOp>(); C && C.getKind() == cir::CastKind::bitcast)
        A = C.getSrc();
    Val *AV = val(A);
    const Node *N = AV && AV->K == Val::OwnerOf ? node(AV->Of) : node(A);
    if (!N)
      N = node(Arg);
    if (!N || N->K != Node::Own || !N->Made || N->Null)
      return false;
    const Maker &M = *N->Made;
    const bool Library = isPtr(A.getType()) && libraryRecord(pointee(A.getType()));
    if (Need.empty() && safec::ownedBy(Dest).empty() &&
        (Library || (!Dest.isNull() && R.isLibraryRecord(Dest)))) {
      // The library's own function frees it wherever it goes, so 'malloc' may
      // not have made it.
      std::string Usual = libraryCloser(Library || Dest.isNull() ? typeOfRecord(A, Dest) : Dest);
      if (M.Unsaid || (M.Family != "free" && (Usual.empty() || M.Family == Usual)))
        return false;
      if (M.Family != "free") {
        fail(SafeCRule::WrongDeallocator,
             "only '" + M.Family + "' may free this, but " + Where +
                 (Usual == "?" ? " does not say so" : " is freed by '" + Usual + "'") +
                 "; annotate it '_Owned_by(" + M.Family + ")'");
        return true;
      }
      fail(SafeCRule::WrongDeallocator,
           "'malloc' made this library's struct, but " + Where +
               " is read as one the library made; free it in this function");
      return true;
    }
    if (Need.empty())
      Need = freedBy(Dest);
    if (M.Family == Need)
      return false;
    if (M.Closers.empty())
      return madeForAnother(Arg, Need, Need);
    std::string From = M.Name.empty() ? "this is declared as freed by '" + M.Family + "'"
                                      : "this was made by '" + M.Name + "', so '" + M.Closers[0] +
                                            "' must free it";
    fail(SafeCRule::WrongDeallocator,
         From + ", but " + Where + " is freed by '" + Need + "'" +
             (M.Family == "free" ? "" : "; annotate it '_Owned_by(" + M.Family + ")'"));
    return true;
  }
  void takeOwner(Value V, const Twine &Why) {
    Val *X = val(V);
    if (!X)
      return fail(SafeCRule::NoOwnershipRule, "this value has no ownership rule");
    if (X->K == Val::Null)
      return;
    if (X->K == Val::Owner) {
      const Node *N = node(V);
      if (!N || N->K != Node::Own)
        return fail(SafeCRule::UseAfterEnd, Why + ": it has already moved");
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
      return fail(SafeCRule::NotTheOwner, Why +
                                              ": an owner picked with '?:' is borrowed, not moved; "
                                              "pick it in an 'if' and an 'else'");
    // A pool block: other blocks may still point at it, so only the pool ends it.
    if (X->K == Val::Pointer && inBlock(X->Of))
      return fail(SafeCRule::NotTheOwner,
                  Why + ": this is a block of a pool, and other blocks may "
                        "still point at it; a pool's blocks are freed together, "
                        "by destroying the pool");
    fail(SafeCRule::NotTheOwner, Why + ": this is a borrow, not an owner; move a field out with "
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
      return fail(SafeCRule::SignalHandler, "a signal handler is named, and defined in this file");
    struct Calls : RecursiveASTVisitor<Calls> {
      const CallExpr *Bad = nullptr;
      const Expr *Kept = nullptr;
      static bool hasInvariant(const RecordDecl *RD) {
        RD = RD ? RD->getDefinition() : nullptr;
        return RD && (RD->hasAttr<SafeCInvariantAttr>() ||
                      llvm::any_of(RD->fields(), [](const FieldDecl *F) {
                        return hasInvariant(
                            F->getType()->getBaseElementTypeUnsafe()->getAsRecordDecl());
                      }));
      }
      bool VisitMemberExpr(MemberExpr *M) {
        const auto *F = dyn_cast<FieldDecl>(M->getMemberDecl());
        const RecordDecl *RD = F ? F->getParent()->getDefinition() : nullptr;
        if (RD && RD->hasAttr<SafeCInvariantAttr>())
          Kept = M;
        return true;
      }
      bool VisitCastExpr(CastExpr *C) {
        if (C->getCastKind() == CK_LValueToRValue && hasInvariant(C->getType()->getAsRecordDecl()))
          Kept = C;
        return true;
      }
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
    if ((W.Bad || W.Kept) && R.trusted(Def))
      R.ReliesOnUnsafe.insert(Def);
    else if (W.Bad)
      fail(SafeCRule::SignalHandler,
           "a signal may arrive in the middle of 'malloc' or 'printf', so a handler "
           "calls nothing but 'write' and '_exit'; set a 'volatile sig_atomic_t' and "
           "act on it later");
    else if (W.Kept)
      fail(SafeCRule::SignalHandler,
           "a signal may arrive between two writes that keep an '_Invariant' only "
           "together, so a handler reads no struct with an '_Invariant', whole or by "
           "field; set a 'volatile sig_atomic_t' and act on it later");
  }
  /// Is A a pointer of a view parameter that may not change it?
  bool fixedPart(Value A) {
    auto M = A.getDefiningOp<cir::GetMemberOp>();
    Val *X = M ? val(M.getAddr()) : nullptr;
    return M && ((X && X->K == Val::ViewAt && viewPointers(viewIn(X->Of)).size() != 1) ||
                 (Fn.getNumArguments() && llvm::is_contained(Fn.getArguments(), M.getAddr()) &&
                  viewPointers(viewIn(M.getAddr())).size() != 1));
  }
  /// The field a member access is of: ClangIR leaves the field's index on the
  /// operation. Null if it left none, or the struct has no definition here.
  const FieldDecl *memberField(cir::GetMemberOp M) const {
    auto I = M->getAttrOfType<mlir::IntegerAttr>("safec.field");
    const RecordDecl *RD = recordOf(pointee(M.getAddr().getType()));
    if (!I || !RD || I.getInt() >= std::distance(RD->field_begin(), RD->field_end()))
      return nullptr;
    return *std::next(RD->field_begin(), I.getInt());
  }
  /// The field an address is in, or is an element of.
  const FieldDecl *fieldOf(Value Addr) const {
    while (mlir::Operation *Op = Addr.getDefiningOp()) {
      if (auto M = mlir::dyn_cast<cir::GetMemberOp>(Op)) {
        return memberField(M);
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
  /// D is a global, or a field or element of one, written by its name; or a
  /// '_Thread_variable' a function gives the address of ('(*__error())').
  bool namedGlobal(Value D) const {
    mlir::Operation *Op = addrRoot(D).getDefiningOp();
    if (Op && mlir::isa<cir::GetGlobalOp>(Op))
      return true;
    auto C = mlir::dyn_cast_or_null<cir::CallOp>(Op);
    return C && C.getCallee() &&
           safec::threadVariable(dyn_cast_or_null<FunctionDecl>(
               Gen.getDeclForMangledName(*C.getCallee())));
  }
  /// V is (a part of) a '_Thread_local' variable, or a value carrying the
  /// mark (a '_Thread_variable').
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
    if (auto G = addrRoot(Addr).getDefiningOp<cir::GetGlobalOp>();
        G && !fieldOf(Addr)) {
      const VarDecl *D = globalDecl(G);
      return D && R.mine(D) ? FileRules::pointedProto(
                                  R.Ctx.getBaseElementType(D->getType()))
                            : nullptr;
    }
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
  /// The op being run is in an '__unsafe' region: the function is '__unsafe',
  /// or ClangIR tagged the op as part of an '__unsafe { }' statement. A block
  /// found here is needed, which Sema could not see.
  bool inUnsafe() {
    if (FileRules::unsafeFunction(FD))
      return true;
    if (!Cur || !Cur->hasAttr("safec.unsafe"))
      return false;
    // Only to say which block was needed. A member access is where its field
    // is declared: look around it, as fail() does.
    SourceLocation L = sourceOf(R.Ctx, Cur->getLoc(), FD);
    for (Value V : Cur->getResults())
      for (mlir::Operation *U : V.getUsers())
        if (L.isInvalid())
          L = sourceOf(R.Ctx, U->getLoc(), FD);
    for (Value V : Cur->getOperands())
      if (mlir::Operation *D = V.getDefiningOp(); D && L.isInvalid())
        L = sourceOf(R.Ctx, D->getLoc(), FD);
    if (L.isValid())
      R.S.noteSafeCUnsafeRegionUsed(R.Ctx.getSourceManager().getExpansionLoc(L));
    return true;
  }
  /// In an '__unsafe { }' statement of a function that is checked. An
  /// '__unsafe' function is run too, to tell whether it needs to be, so a rule
  /// that only its body breaks must still fail there.
  bool inUnsafeBlock() {
    return !FileRules::unsafeFunction(FD) && inUnsafe();
  }
  /// Any pointer may become '_Unchecked' but an owner, which would be lost.
  void toUnchecked(Value V) {
    Val *X = val(V);
    if (!X)
      return fail(SafeCRule::NoOwnershipRule, "a pointer value with no ownership rule");
    if (X->K == Val::Raw)
      return;
    if (X->K == Val::Owner)
      return fail(SafeCRule::MayLeak, "this owner would be lost; keep it in an '_Owned' variable");
    if (X->K == Val::Function || (X->K == Val::Local && Vars.lookup(X->Of).Pointer))
      return fail(SafeCRule::UncheckedPointer, "this has no rule as an '_Unchecked' pointer");
    base(V, "copied");
  }
  /// The function an argument names ('f' or '&f'), if it names one.
  const FunctionDecl *namedFunction(Value A) {
    while (auto C = A.getDefiningOp<cir::CastOp>())
      A = C.getSrc();
    auto G = A.getDefiningOp<cir::GetGlobalOp>();
    const auto *F = G ? dyn_cast_or_null<FunctionDecl>(
                            Gen.getDeclForMangledName(G.getName()))
                      : nullptr;
    return F && F->getDefinition() ? F->getDefinition() : F;
  }
  /// The callback of an annotated call reads its 'void *' as one type, which
  /// Sema checked against every use of the callback (SemaSafeCCallback.cpp).
  bool checkedCallback(cir::CallOp C, const safec::CallbackPair &P) {
    if (P.Callback >= C.getArgOperands().size())
      return false;
    const FunctionDecl *Cb = namedFunction(C.getArgOperands()[P.Callback]);
    return Cb && P.Position < Cb->getNumParams() &&
           safec::checkedCallbackUser(Cb->getParamDecl(P.Position));
  }
  std::optional<safec::CallbackPair> callbackOf(cir::CallOp C) {
    if (C.isIndirect() || !C.getCallee())
      return std::nullopt;
    return safec::callbackPair(dyn_cast_or_null<FunctionDecl>(
        Gen.getDeclForMangledName(*C.getCallee())));
  }
  /// V goes only to calls as their 'void *user', each to a checked callback.
  bool callbackUserOnly(Value V) {
    if (V.use_empty())
      return false;
    for (mlir::Operation *U : V.getUsers()) {
      auto C = mlir::dyn_cast<cir::CallOp>(U);
      std::optional<safec::CallbackPair> P = C ? callbackOf(C) : std::nullopt;
      if (!P || !checkedCallback(C, *P))
        return false;
      for (auto [I, A] : llvm::enumerate(C.getArgOperands()))
        if (A == V && I != P->User)
          return false;
    }
    return true;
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
  /// A pointer that may be null and is not tested is only tested, compared,
  /// freed, or passed to a function of this program that takes null.
  bool untestedUseOk(Value V, unsigned Depth = 0) {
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
          Call && !Call.isIndirect()) {
        if (cName(*Call.getCallee()) == "free")
          continue;
        const auto *Callee = dyn_cast_or_null<FunctionDecl>(
            Gen.getDeclForMangledName(*Call.getCallee()));
        if (ours(Callee) &&
            llvm::all_of(llvm::enumerate(Call.getArgOperands()), [&](auto A) {
              return A.value() != V ||
                     (A.index() < Callee->getNumParams() &&
                      mayBeNull(Callee->getParamDecl(A.index())->getType()));
            }))
          continue;
      }
      return false;
    }
    return true;
  }
  /// What Slot holds (x, or '*p' for an owner out parameter p) is read into
  /// Res; after an owner out call it may be null until tested.
  void untested(Value Slot, Value Res, StringRef What) {
    const Node *N = node(Slot);
    if (N && N->Untested && !untestedUseOk(Res))
      fail(SafeCRule::MayBeNull, What + " may be null after the call to " + N->UntestedBy +
                                     ", which may free it; test it ('if (" +
                                     What.drop_front().drop_back().str() + ")') before using it");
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
        return fail(SafeCRule::OwnerOutArgument, "an owner out argument of '" + Name +
                                                     "' is '&x' for an '_Owned' "
                                                     "pointer variable x");
      // A callee that takes a non-null owner reads it.
      if (const Node *N = node(V->Of);
          X.Owned && N && N->Untested && !mayBeNull(PT->getPointeeType()))
        return fail(SafeCRule::MayBeNull,
                    nameOf(V->Of) + " may be null after the call to " + N->UntestedBy + ", and '" +
                        Name + "' takes a non-null owner; test it ('if (" + X.Name + ")') first");
      if (X.Owned)
        return;
      return fail(SafeCRule::NotTheOwner,
                  nameOf(V->Of) + " is a borrow, so '" + Name +
                      "' could free what it "
                      "points to through its owner out parameter; pass the address of the "
                      "'_Owned' variable that owns it");
    }
    if (ownerOutValue(A)) {
      const Var &P = Vars.lookup(A.getDefiningOp<cir::LoadOp>().getAddr());
      bool Mine = mayBeNull(P.VD->getType()->getPointeeType()),
           Theirs = mayBeNull(PT->getPointeeType());
      if (!Mine && Theirs)
        return fail(SafeCRule::MayBeNull,
                    "'" + P.Name + "' leaves its caller a non-null owner, and '" + Name +
                        "' may leave null in it; pass it only to an owner out parameter "
                        "without '_Nullable'");
      // (The nullability analysis does not check what 'p' points to here.)
      if (Mine && !Theirs)
        return fail(SafeCRule::MayBeNull,
                    "'*" + P.Name + "' may be null, and '" + Name +
                        "' takes a non-null "
                        "owner; pass it only to an owner out parameter that is '_Nullable' "
                        "too");
      return;
    }
    if (A.getDefiningOp<cir::GetMemberOp>())
      return fail(SafeCRule::OwnerOutArgument,
                  "the address of a field is passed as an owner out argument of '" + Name +
                      "', which has no rule; pass the struct that holds it");
    if (V && V->K == Val::Static)
      return fail(SafeCRule::OwnerOutArgument,
                  "the address of a global is passed as an owner out argument of '" + Name +
                      "'; keep the owner in a local variable, or in a struct that "
                      "main owns");
    fail(SafeCRule::OwnerOutArgument, "an owner out argument of '" + Name +
                                          "' is '&x' for an '_Owned' variable x, "
                                          "or an owner out parameter passed on; write it that way");
  }
  /// Is V a function that promises exactly what Formal does? A library's
  /// prototype promises nothing, so its functions are not passed.
  void functionArgument(Value V, const FunctionProtoType *Formal) {
    auto Want = R.marks(Formal);
    if (!Want)
      return fail(SafeCRule::NoOwnershipRule, "this function pointer's type has no ownership rule");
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
      if (!R.definedHere(F) &&
          (!ours(F) || libraryContract(It->second) != Lib::None))
        return fail(SafeCRule::FunctionType,
                    "only a function of this program may be passed, by name or from "
                    "a parameter; write a small function that calls this one");
      Got = F->getType()->getAs<FunctionProtoType>();
    }
    // A function that never returns may be passed where one that returns is
    // expected. Clang gives 'abort' the first type however it is declared.
    if (Got && Got->getNoReturnAttr() && !Formal->getNoReturnAttr())
      Got = llvm::cast<FunctionProtoType>(R.Ctx.adjustFunctionType(
          Got, Got->getExtInfo().withNoReturn(false)));
    if (!Got || !R.Ctx.hasSameType(QualType(Got, 0), QualType(Formal, 0)))
      return fail(SafeCRule::FunctionType, "this function's type differs from the parameter's");
    auto Has = R.marks(Got);
    if (!Has || *Has != *Want)
      fail(SafeCRule::FunctionType,
           "this function's parameters or result are annotated differently from the "
           "function pointer's; write the same annotations in both");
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
    const RecordDecl *RD = recordOf(T);
    return RD && R.isShareable(R.Ctx.getCanonicalTagType(RD));
  }
  void assignBorrow(Value A, Value P, bool Cap);

  const RecordDecl *viewOf(mlir::Type T) const {
    const RecordDecl *RD = recordOf(T);
    return RD ? R.view(R.Ctx.getCanonicalTagType(RD)) : nullptr;
  }
  bool nameViewPointers(mlir::OpBuilder &B, mlir::Location Loc, Value A,
                        cir::RecordType RT, const RecordDecl *View);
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
  /// V is a parameter 'const struct V *', V a '_View', or a copy of one.
  bool ofConstView(Value V) {
    Value Root = rootOf(*S, V);
    for (const ParmVarDecl *P : FD->parameters())
      if (R.constViewPointer(P->getType()) &&
          Fn.getArgument(P->getFunctionScopeIndex()) == Root)
        return true;
    return false;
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
        fail(SafeCRule::ReadBeforeSet,
             "'" + Vars.lookup(V).Name + "." + F->getNameAsString() + "' may be unset here");
        return false;
      }
      if (!live(K, What))
        return false;
      Out.push_back(K);
    }
    return true;
  }
  void assignPart(Value A, Value From) {
    const Node *N = live(From, "copied");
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
      return fail(SafeCRule::ViewUse, "a '_View' is set from another, or field by field");
    Value Slot = viewSlot(From);
    if (!Slot && !node(From))
      return fail(SafeCRule::ViewUse, "copy this '_View' into a variable first");
    if (!Slot && !live(From, "copied"))
      return;
    for (const FieldDecl *F : viewPointers(RD)) {
      Value K = viewField(V, F), P = Slot ? viewField(Slot, F) : From;
      if (Slot && (!P || !node(P)))
        return fail(SafeCRule::ReadBeforeSet,
                    "'" + Vars[Slot].Name + "." + F->getNameAsString() + "' may be unset here");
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
  /// The global that V is the address of, or of a part of.
  const VarDecl *globalUnder(Value V) const {
    for (unsigned I = 0; V && I < 64; ++I) {
      mlir::Operation *Op = V.getDefiningOp();
      if (auto G = mlir::dyn_cast_or_null<cir::GetGlobalOp>(Op))
        return globalDecl(G);
      if (!Op || !isPtr(V.getType()) ||
          !mlir::isa<cir::GetMemberOp, cir::PtrStrideOp, cir::GetElementOp,
                     cir::CastOp>(Op))
        return nullptr;
      V = Op->getOperand(0);
    }
    return nullptr;
  }
  const VarDecl *globalDecl(cir::GetGlobalOp G) const {
    const auto *D = dyn_cast_or_null<VarDecl>(Gen.getDeclForMangledName(G.getName()));
    if (!D)
      for (const auto &[VD, Scope] : Locals)
        if (VD->isStaticLocal() && Gen.getStaticLocalName(VD) == G.getName())
          D = VD;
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
        return fail(SafeCRule::Guarded,
                    "'" + D->getNameAsString() +
                        "' is '_Pt_guarded_by', which has no "
                        "rule yet; keep the data in a global annotated '_Guarded_by'");
      for (const auto *G : R->specific_attrs<GuardedByAttr>())
      for (const Expr *GA : G->args()) {
        const VarDecl *L = namedLock(GA);
        if (!L)
          return fail(SafeCRule::Guarded,
                      "'" + D->getNameAsString() +
                          "' is guarded by something that is "
                          "not a global lock, which has no rule yet; guard it with a "
                          "global lock");
        if (!isHeld(S->Held, L))
          return fail(SafeCRule::Guarded, "'" + D->getNameAsString() + "' is guarded by " +
                                              lockName(L) +
                                              ", which is not held here; call 'mutex_lock(&" +
                                              L->getNameAsString() + ")' first");
      }
    }
  }
  /// A member access of a field that may be guarded. An unnamed struct or union
  /// in a struct with a guarded field fails.
  void guardedMember(cir::GetMemberOp M) {
    const RecordDecl *RD = recordOf(pointee(M.getAddr().getType()));
    if (!RD || LocksOff)
      return;
    if (const FieldDecl *F = memberField(M); F && F->getDeclName())
      return guardedUse(F);
    for (const FieldDecl *F : RD->fields())
      if (F->hasAttr<GuardedByAttr>() || F->hasAttr<PtGuardedByAttr>())
        return fail(SafeCRule::Guarded,
                    "'" + F->getNameAsString() +
                        "' is guarded by a lock, and this "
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
      fail(SafeCRule::LockUnknown, M);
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
          fail(SafeCRule::LockUnknown, LockOnlyGlobal);
          return false;
        }
        unsigned I = P->getFunctionScopeIndex();
        if (const VarDecl *G = I < Args->size() ? lockArg((*Args)[I]) : nullptr) {
          addLock(To, G);
          return true;
        }
      }
      fail(SafeCRule::LockUnknown, LockOnlyGlobal);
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
        return fail(SafeCRule::LockNotHeld,
                    "'" + Name + "' is called only with " + lockName(L) +
                        " held, and it is not held here; call 'mutex_lock(&" +
                        L->getNameAsString() + ")' first");
    for (const VarDecl *L : A->Releases) {
      if (!isHeld(S->Held, L))
        return fail(SafeCRule::LockNotHeld,
                    "'" + Name + "' gives back " + lockName(L) + ", which is not held here");
      // (blind attack 2026-11-29, g03: unlock, write through '&hits' the
      // caller passed, lock again.)
      if (isHeld(KeptHeld, L))
        return fail(SafeCRule::LockNotHeld,
                    "'" + FD->getNameAsString() + "' requires " + lockName(L) +
                        ", so it keeps it for the whole call: its caller may have passed "
                        "it pointers to what the lock guards; give it back only in a "
                        "function annotated '_Releases'");
      llvm::erase(S->Held, L);
    }
    for (const VarDecl *L : A->Acquires) {
      if (isHeld(S->Held, L))
        return fail(SafeCRule::LockNotHeld, lockName(L) +
                                                " is already held here, so taking it again would "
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
      if (From)
        NN.H = From->H;
      break;
    case Val::Null:
    case Val::Static:
      if (X->ThreadLocal)
        return fail(
            SafeCRule::OutlivesReferent,
            "the address of a '_Thread_local' variable is not kept: it ends with its thread, "
            "and a pointer kept elsewhere could outlive it; use the variable by name");
      NN = plain(Node::Static);
      break;
    case Val::Owner:
      return fail(SafeCRule::NoOwnershipRule,
                  "an owner flows through '?:', which has no rule; assign it in "
                  "an 'if' and an 'else'");
    case Val::Local:
    case Val::Function:
    case Val::Raw:
    case Val::View:
    case Val::ViewAt:
      if (!Failure)
        SplitAt = To;
      return fail(SafeCRule::NoOwnershipRule, "this value flows through '?:', which has no rule");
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
      if (KV.second->Parent == Arg) {
        KV.second = Node();
        KV.second.edit().Why = "the loop went round";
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
      KV.second.edit().AllEmpty = true;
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
    return fail(SafeCRule::LockNotHeld, lockName(L) +
                                            " is held on some paths into here and not on others; "
                                            "lock and unlock it on every path");
  const State Was = Old;
  bool Changed = false;
  for (auto &KV : Was.N) {
    Value K = KV.first;
    const Node &X = *KV.second;
    auto At = O.N.find(K);
    if (At != O.N.end() && At->second.is(KV.second))
      continue; // the same on both paths, so the same after them
    const Node *Y = At == O.N.end() ? nullptr : &*At->second;
    if (!Y) {
      // (An owner that holds memory on the other path: remembered, so a
      // loop that declares it again reports what the last pass kept.)
      if (holds(X)) {
        Node J;
        J.Why = "it is not set on every path";
        J.Leaky = true;
        if (!J.sameAs(*Old.N[K])) {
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
      J.JoinedAt = X.K == Node::Dead ? X.JoinedAt : Y->JoinedAt;
      J.Tell = X.K == Node::Dead ? X.Tell : Y->Tell;
      // Freed on one path and still held on the other.
      J.Leaky = (X.K == Node::Dead && X.Leaky) || (Y->K == Node::Dead && Y->Leaky) ||
                (X.K == Node::Own && !X.Null) || (Y->K == Node::Own && !Y->Null);
      if (X.K == Y->K && X.Awaits && X.Awaits == Y->Awaits) {
        J.Awaits = X.Awaits;
        J.Before = !X.Leaky    ? Y->Before
                   : !Y->Leaky ? X.Before
                               : joinMakers(X.Before, Y->Before);
      }
    } else if (X.K == Node::Own && Y->K == Node::Own) {
      J = X;
      J.Null = X.Null && Y->Null;
      if (X.Grew != Y->Grew)
        J.Grew = Value();
      if (X.Null && !Y->Null)
        J.Made = Y->Made;
      else if (!(Y->Null && !X.Null))
        J.Made = joinMakers(X.Made, Y->Made);
    } else if (X.sameAs(*Y)) {
      J = X;
      J.OnlyNull = X.OnlyNull && Y->OnlyNull;
      J.Capable = X.Capable && Y->Capable;
      J.Block = X.Block && Y->Block;
      J.H = X.H == Y->H ? X.H : Home();
    } else if ((X.K == Node::Static && Y->K == Node::Borrow) ||
               (Y->K == Node::Static && X.K == Node::Borrow)) {
      // Static on one path, a borrow on the other ('s = c ? text_str(&e->msg)
      // : STR("")'): the borrow, still of the same field, since static memory
      // is in no field of anything; but no longer the very pointer its parent
      // is.
      const Node &B = X.K == Node::Static ? *Y : X;
      const State &BS = X.K == Node::Static ? O : Was;
      bool OnlyNull = X.K == Node::Static ? X.OnlyNull : Y->OnlyNull;
      if (OnlyNull && B.H && inBlock(BS, K)) {
        // Null on one path, a block of a known pool on the other ('head =
        // NULL', then 'head = c' in a loop): null or a block of that pool.
        // Hung from the root the block came from, as the join of two blocks
        // of one pool is: the variables on the way may be gone or differ on
        // the other path.
        SmallVector<Value, 8> A = ancestors(BS, K);
        J = borrow(A.empty() ? B.Parent : A.back(), B.Capable);
        J.Tell.SetAt = B.Tell.SetAt;
        J.Block = true;
        J.H = B.H;
      } else {
        J = B;
        J.Same = false;
        J.H = Home(); // (static data is in no pool)
      }
    } else if (X.K == Node::Borrow && Y->K == Node::Borrow) {
      SmallVector<Value, 8> AX = ancestors(Was, K), AY = ancestors(O, K);
      auto C = llvm::find_if(AX, [&](Value A) { return llvm::is_contained(AY, A); });
      if (C != AX.end()) {
        J = borrow(*C, X.Capable && Y->Capable);
        J.Tell.SetAt = X.Tell.SetAt;
        // Into a pool's block on both paths ('tail = cl' round a loop).
        J.Block = inBlock(Was, K) && inBlock(O, K);
        J.H = X.H == Y->H ? X.H : Home();
      } else {
        J.Why = "it points to different things on different paths; use it "
                "inside each branch, before they join";
        J.JoinedAt = To;
      }
    } else {
      J.Why = "it was moved on one path";
    }
    if (J.K != Node::Dead && (X.Untested || Y->Untested)) {
      J.Untested = true;
      J.UntestedBy = X.Untested ? X.UntestedBy : Y->UntestedBy;
    }
    const Node &Cur = *Old.N[K];
    if (!J.sameAs(Cur) || J.Capable != Cur.Capable || J.Untested != Cur.Untested ||
        J.Block != Cur.Block || J.H != Cur.H || J.OnlyNull != Cur.OnlyNull) {
      Old.N[K] = std::move(J);
      Changed = true;
    }
  }
  for (auto &KV : O.N)
    if (!node(Was, KV.first) && holds(*KV.second)) {
      Node J;
      J.Why = "it is not set on every path";
      J.Leaky = true;
      Old.N[KV.first] = J;
      Changed = true;
    }
  // A parent only one side knows: the nearest ancestor both know, or none.
  for (auto &KV : Old.N) {
    Value Parent = KV.second->Parent;
    if (!Parent)
      continue;
    if (const Node *P = node(Old, Parent); P && P->K != Node::Dead)
      continue;
    Node &N = KV.second.edit();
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
    llvm::DenseMap<Value, Shared<Fields>> J;
    // (A variable declared on one path only keeps what that path knows.)
    for (auto &KV : Was.F)
      if (auto It = O.F.find(KV.first); It != O.F.end())
        J[KV.first] = It->second.is(KV.second) ? KV.second : Fields::join(*KV.second, *It->second);
      else
        J[KV.first] = KV.second;
    for (auto &KV : O.F)
      if (!Was.F.count(KV.first))
        J[KV.first] = KV.second;
    if (J.size() != Old.F.size())
      Changed = true;
    else
      for (auto &KV : J)
        if (auto It = Old.F.find(KV.first); It == Old.F.end() || !(It->second.is(KV.second) || *It->second == *KV.second))
          Changed = true;
    Old.F = std::move(J);
  }
  for (auto [A, G] : O.Arrays) {
    auto [It, New] = Old.Arrays.try_emplace(A, G);
    if (New || It->second < G) {
      It->second = G;
      Changed = true;
    }
  }
  if (Changed)
    Work.push_back(To);
}

void FunctionCheck::alloca_(cir::AllocaOp Op) {
  Value V = Op.getResult();
  mlir::Type T = Op.getAllocaType();
  reparent(V);
  // (F2) Its '_In_pool' fields point into the pool it is in; a variable is
  // in none, and starts with whatever bytes were there.
  if (poolStructType(T))
    return fail(SafeCRule::PoolContents,
                "a struct with '_In_pool' fields lives only in a pool's "
                "memory; allocate it with the pool's allocator and keep the "
                "pointer");
  if (Op.isDynamic() && ownersIn(T))
    return fail(SafeCRule::NoOwnershipRule, "a variable-length array of owners has no rule");
  if (Vars.count(V) && Vars[V].Owned && lost(V, "when its block ends"))
    return;
  if (lostElements(V, "when its block ends"))
    return;
  S->Arrays.erase(V);
  // A struct variable starts empty: its pointers are set before they are read.
  if (const RecordDecl *RD = recordOf(T); RD && !leaves(RD).empty()) {
    S->F[V] = Fields();
    S->F[V].edit().AllEmpty = true;
  } else {
    S->F.erase(V);
  }
  for (auto &KV : S->N)
    if (KV.second->Parent == V) {
      KV.second = Node();
      KV.second.edit().Why = "its variable's scope ended";
    }
  Var X;
  // CIR marks the return value slot with return_slot and leaves it unnamed;
  // the rest of this pass knows it by its old name.
  X.Name = Op.getReturnSlot() ? std::string("__retval") : Op.getName().str();
  X.Pointer = isPtr(T);
  const VarDecl *VD = Op.getReturnSlot() ? nullptr : Gen.getLocalVar(Op);
  if (!VD && !Op.getReturnSlot())
    X.Unnamed = recordOf(T);
  const auto *Parm = dyn_cast_or_null<ParmVarDecl>(VD);
  if (auto L = Locals.find(VD); L != Locals.end()) {
    X.VD = VD;
    X.Scope = L->second;
  } else if (Parm) {
    X.VD = Parm;
    // A parameter is last used in the body, so it may point to what the body's
    // own block declares ('if (!p) p = &fallback;'). FileRules::body numbers
    // that block first.
    X.Scope = "/1/";
  }
  if (X.Pointer) {
    if (X.Name == "__retval") {
      X.Owned = isOwned(FD->getReturnType());
      X.UncheckedResult = pointerKind(FD->getReturnType()) == "unchecked";
      X.Name.clear();
    } else if (X.VD && !X.VD->getType()->isPointerType()) {
      return fail(SafeCRule::NoOwnershipRule,
                  "a pointer in an '_Atomic' or other wrapper has no rule");
    } else if (X.VD) {
      X.Owned = isOwned(X.VD->getType());
      if (!Parm)
        X.Capable = !X.VD->getType()->getPointeeType().isConstQualified();
    } else if (X.Name == "tmp") {
      // The value of a statement expression, '({ ...; p; })': a local with no
      // name, which owns nothing. (An empty name would make it the return
      // value.) Its block is the one around the '({'. One macro can expand to
      // several at one place: then the innermost block around all of them,
      // which lets it point to the fewest variables.
      X.Name = "({...})";
      X.Scope = "/";
      bool Found = false;
      for (const auto &[SE, Scope] : StmtExprs) {
        PresumedLoc PL =
            R.Ctx.getSourceManager().getPresumedLoc(SE->getBeginLoc());
        bool At = false;
        Op.getLoc()->walk([&](mlir::Location Loc) {
          if (auto F = mlir::dyn_cast<mlir::FileLineColLoc>(Loc))
            At |= PL.isValid() && F.getLine() == PL.getLine() &&
                  F.getColumn() == PL.getColumn();
          return mlir::WalkResult::advance();
        });
        if (!At)
          continue;
        if (!Found) {
          X.Scope = Scope;
        } else {
          size_t N = 0;
          while (N < X.Scope.size() && N < Scope.size() &&
                 X.Scope[N] == Scope[N])
            ++N;
          X.Scope.resize(X.Scope.rfind('/', N ? N - 1 : 0) + 1);
        }
        Found = true;
      }
    } else {
      return fail(SafeCRule::NoOwnershipRule,
                  "a temporary holds a pointer, which has no rule; name it");
    }
    S->N.erase(V);
  } else {
    S->N[V] = plain(Node::Own);
    X.View = viewOf(T);
    if (X.View) {
      X.Temporary = !X.VD && X.Name != "__retval" && !Parm;
      if (Op.isDynamic())
        return fail(SafeCRule::ViewUse, "a '_View' is not kept in an array");
    }
  }
  if (X.View)
    for (mlir::Operation *U : V.getUsers())
      if (auto M = mlir::dyn_cast<cir::GetMemberOp>(U))
        for (const FieldDecl *F : viewPointers(X.View))
          if (F == memberField(M)) {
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

/// Whether a value of type \p T has no bytes: an empty struct (GNU C), or a
/// struct or array of only those. A zero-length array of anything else is not one.
static bool hasNoBytes(mlir::Type T) {
  while (auto A = mlir::dyn_cast<cir::ArrayType>(T))
    T = A.getElementType();
  auto R = mlir::dyn_cast<cir::RecordType>(T);
  return R && R.isComplete() && llvm::all_of(R.getMembers(), hasNoBytes);
}

/// The address of an empty member. It has no index in the ClangIR struct, so
/// '&o->e' is a cast to bytes, a step to its offset and a cast to its type (one
/// cast at offset 0). Each cast borrows from the struct as '&o->x' does.
static bool emptyMemberCast(mlir::Operation *Op) {
  auto C = mlir::dyn_cast<cir::CastOp>(Op);
  if (!C || C.getKind() != cir::CastKind::bitcast)
    return false;
  auto To = mlir::dyn_cast<cir::PointerType>(C.getType());
  auto From = mlir::dyn_cast<cir::PointerType>(C.getSrc().getType());
  if (!From || !To)
    return false;
  auto Byte = [](mlir::Type T) {
    auto I = mlir::dyn_cast<cir::IntType>(T);
    return I && I.getWidth() == 8;
  };
  auto Step = [](mlir::Value V) { return V.getDefiningOp<cir::PtrStrideOp>(); };
  // The last cast.
  if (hasNoBytes(To.getPointee())) {
    if (mlir::isa<cir::RecordType>(From.getPointee()))
      return true;
    auto St = Byte(From.getPointee()) ? Step(C.getSrc()) : cir::PtrStrideOp();
    auto First = St ? St.getBase().getDefiningOp<cir::CastOp>() : cir::CastOp();
    return First && emptyMemberCast(First);
  }
  // The first: its bytes pointer has no use but the step to the member.
  if (!mlir::isa<cir::RecordType>(From.getPointee()) || !Byte(To.getPointee()) ||
      !C->hasOneUse())
    return false;
  auto St = mlir::dyn_cast<cir::PtrStrideOp>(*C->user_begin());
  if (!St || !St->hasOneUse() || !St.getStride().getDefiningOp<cir::ConstantOp>())
    return false;
  auto Last = mlir::dyn_cast<cir::CastOp>(*St->user_begin());
  auto L = Last ? mlir::dyn_cast<cir::PointerType>(Last.getType()) : cir::PointerType();
  return L && Last.getKind() == cir::CastKind::bitcast && hasNoBytes(L.getPointee());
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
    if ((!val(Src) || val(Src)->K != Val::Raw) && !justStoredTo(Src, Op))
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
      return fail(SafeCRule::NoOwnershipRule, "this value has no ownership rule");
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
  // What a cast in an '__unsafe' block gives: a borrow of what Of points to. The
  // block vouches for the type, not for how long the object lives.
  auto Vouched = [&](Value Of) {
    Val *O = val(Of);
    if (!O || O->K == Val::Owner || O->K == Val::View || O->K == Val::ViewAt)
      return false;
    if (O->K == Val::Local) {
      if (Vars.lookup(O->Of).Pointer)
        return false;
      setNode(Res, borrow(O->Of, true));
      Vals[Res] = mk(Val::Address, Res);
    } else if (O->K == Val::OwnerOf) {
      setNode(Res, borrow(Of, true));
      Vals[Res] = mk(Val::Pointer, Res);
    } else {
      Val Copy = *O;
      Vals[Res] = Copy;
    }
    return true;
  };
  if (K == CK::int_to_ptr && inUnsafeBlock()) {
    // '(struct s *)((unsigned long)p - offsetof(struct s, m))': still p's
    // object. A number that came from no pointer here is the block's word.
    SmallVector<Value, 2> From;
    std::function<void(Value, unsigned)> Trace = [&](Value I, unsigned Depth) {
      mlir::Operation *D = I.getDefiningOp();
      if (!D || Depth > 16)
        return;
      if (auto C = mlir::dyn_cast<cir::CastOp>(D);
          C && C.getKind() == CK::ptr_to_int) {
        if (!llvm::is_contained(From, C.getSrc()))
          From.push_back(C.getSrc());
        return;
      }
      if (!mlir::isa<cir::LoadOp>(D))
        for (Value O : D->getOperands())
          Trace(O, Depth + 1);
    };
    Trace(Src, 0);
    if (From.size() > 1 || (From.size() == 1 && !Vouched(From[0])))
      return fail(SafeCRule::NoOwnershipRule,
                  "cannot tell which pointer this number came from; convert it "
                  "in a small function annotated '__unsafe'");
    if (From.empty()) {
      setNode(Res, plain(Node::Static));
      Vals[Res] = mk(Val::Pointer, Res);
    }
    return;
  }
  if (K != CK::bitcast)
    return fail(SafeCRule::NoOwnershipRule, "this pointer conversion has no ownership rule");
  if (From != To && (mlir::isa<cir::FuncType>(pointee(From)) ||
                     mlir::isa<cir::FuncType>(pointee(To))) &&
      !(val(Src) && val(Src)->K == Val::Null) && !noProtoFunction(Src, To))
    return fail(SafeCRule::NoOwnershipRule, "a function pointer conversion has no ownership rule");
  Val *P = val(Src);
  if (!P)
    return fail(SafeCRule::NoOwnershipRule, "this value has no ownership rule");
  Val V = *P;
  mlir::Type F = pointee(From), T = pointee(To);
  if (V.K == Val::Null || V.K == Val::Function ||
      (V.K == Val::Raw && F == T)) {
    Vals[Res] = V;
    return;
  }
  auto Rename = [&](Val N) {
    if (const Node *Old = node(Src)) {
      Node Copy = *Old;
      S->N.erase(Src);
      S->N[Res] = Copy;
    }
    Vals[Res] = N;
  };
  bool FromVoid = mlir::isa<cir::VoidType>(F), ToVoid = mlir::isa<cir::VoidType>(T);
  if (V.K == Val::Owner && FromVoid) {
    if (poolStructType(T))
      return fail(SafeCRule::PoolContents, "a struct with '_In_pool' fields lives only in a pool's "
                                           "memory; allocate it with the pool's allocator");
    if (ownersIn(T) && !V.Zeroed)
      return fail(SafeCRule::NotZeroed,
                  "memory that will hold owners must start null; use 'calloc'");
    if (V.Typed)
      return fail(SafeCRule::PointerCast, "one allocation is given two types");
    Val N = mk(Val::Owner);
    N.Typed = true;
    N.Zeroed = V.Zeroed;
    P->Typed = true;
    return Rename(N);
  }
  // A pool's fresh block, given its one type as malloc's is. Destroying the
  // pool frees nothing its fields own, so the type holds no owner.
  if (V.K == Val::Pointer && V.Fresh && FromVoid && !ToVoid) {
    if (V.Typed)
      return fail(SafeCRule::PointerCast, "one block of a pool is given two types");
    if (ownersIn(T) && !V.Zeroed)
      return fail(SafeCRule::NotZeroed, "memory that will hold pointers must start null; allocate "
                                        "it with a '_Zeroed' allocator");
    if (auto RT = mlir::dyn_cast<cir::RecordType>(T)) {
      const RecordDecl *RD = recordOf(RT);
      if (!RD || R.canFree(R.Ctx.getCanonicalTagType(RD)))
        return fail(SafeCRule::PoolContents,
                    "a block of a pool holds no owner, since destroying the "
                    "pool frees nothing its fields own; allocate this struct "
                    "with 'malloc' and keep it in an '_Owned' pointer");
      // H4: a pointer in a block is an '_In_pool' one, of a pool struct.
      std::function<bool(QualType, unsigned)> Pointers = [&](QualType Q, unsigned D) {
        Q = R.Ctx.getBaseElementType(Q);
        if (Q->isAnyPointerType() || Q->isBlockPointerType())
          return true;
        const RecordDecl *RD = Q->getAsRecordDecl();
        RD = RD ? RD->getDefinition() : nullptr;
        return RD && (D > 8 || llvm::any_of(RD->fields(), [&](const FieldDecl *FL) {
                        return Pointers(FL->getType(), D + 1);
                      }));
      };
      QualType RT2 = R.Ctx.getCanonicalTagType(RD);
      if (!R.poolStruct(RT2) && Pointers(RT2, 0))
        return fail(SafeCRule::PoolContents,
                    "a pool block may hold only numbers and '_In_pool' pointers, "
                    "and this struct holds other pointers; annotate its pointer fields "
                    "'_In_pool', or allocate it with 'malloc' and keep it in an "
                    "'_Owned' pointer");
    } else if (ownersIn(T)) {
      return fail(SafeCRule::PoolContents, "a block of a pool holds no pointer of this kind");
    }
    P->Typed = true;
    Val N = V;
    N.Typed = true;
    Vals[Res] = N;
    return;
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
      // A function of this program that takes the bytes, or a library's whose
      // types file says it does.
      const auto *Fn = dyn_cast_or_null<FunctionDecl>(
          Gen.getDeclForMangledName(*C.getCallee()));
      const FunctionDecl *Added = R.addedContract(Fn);
      if (Added)
        Fn = Added;
      if ((Added || ours(Fn)) && !ownersIn(F)) {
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
  const Node *N = node(Src);
  if (Val *X = val(Src); (!N || !N->Made) && X && X->Of)
    N = node(X->Of);
  // (The program may 'malloc' a library's struct, and then it frees it.)
  const bool Malloced = N && N->K == Node::Own && N->Made &&
                        llvm::is_contained(N->Made->Closers, "free");
  if (ToVoid && !Malloced && OnlyFreed() && libraryRecord(F)) {
    std::string Freer = "free";
    for (mlir::Operation *U : Res.getUsers())
      if (auto C = mlir::dyn_cast<cir::CallOp>(U); C && C.getCallee())
        Freer = cName(*C.getCallee()).str();
    if (N && N->K == Node::Own && N->Made)
      return fail(SafeCRule::WrongDeallocator, "this was made by '" + N->Made->Name + "', so '" +
                                                   N->Made->Closers[0] + "' must free it, not '" +
                                                   Freer + "'");
    // Read as an instruction to call fclose until 2026-11-30 (FFmpeg demo).
    std::string What = "this";
    if (auto RT = mlir::dyn_cast<cir::RecordType>(F); RT && RT.getName())
      What = "this '" + RT.getName().getValue().str() + "'";
    return fail(SafeCRule::WrongDeallocator,
                "the library made " + What +
                    ", so only the library's own "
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
    const RecordDecl *RF = recordOf(F), *RT = recordOf(T);
    return RF && RT && safec::sameStructWritten(RF, RT);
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
  // A struct lent as a callback's 'void *user': the callback reads it as that
  // struct (Sema checked), and the call is where it may change it.
  if (ToVoid && V.K != Val::Owner && callbackUserOnly(Res)) {
    if (V.K == Val::Local) {
      if (Vars.lookup(V.Of).Pointer)
        return fail(SafeCRule::NoOwnershipRule, "the address of a pointer variable has no rule");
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
  // And the callback turning it back.
  if (FromVoid)
    if (auto L = Src.getDefiningOp<cir::LoadOp>()) {
      auto It = Vars.find(L.getAddr());
      if (It != Vars.end() &&
          safec::checkedCallbackUser(dyn_cast_or_null<ParmVarDecl>(It->second.VD))) {
        Vals[Res] = V;
        return;
      }
    }
  // Nothing turns a 'void *' back into a struct but an '__unsafe' function,
  // except a struct any bytes are a value of (bytesStruct), seen in the same
  // bytes: it borrows from where they live, as the bytes pointer does.
  auto ByteType = [](mlir::Type Ty) {
    if (mlir::isa<cir::VoidType>(Ty))
      return true;
    auto I = mlir::dyn_cast<cir::IntType>(Ty);
    return I && I.getWidth() == 8;
  };
  auto ViewType = [&](mlir::Type Ty) {
    const RecordDecl *RD = recordOf(Ty);
    return RD && R.bytesStruct(R.Ctx.getCanonicalTagType(RD));
  };
  bool View = (ByteType(F) && ViewType(T)) || (ViewType(F) && ByteType(T));
  bool Bytes = !mlir::isa<cir::RecordType>(F) || (ToVoid && !libraryRecord(F));
  if (!ownersIn(F) && !ownersIn(T) &&
      (View || (Bytes && !mlir::isa<cir::RecordType>(T))) && V.K != Val::Owner) {
    if (V.K == Val::Local) {
      if (Vars.lookup(V.Of).Pointer)
        return fail(SafeCRule::NoOwnershipRule, "the address of a pointer variable has no rule");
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
  if (inUnsafeBlock() && Vouched(Src))
    return;
  fail(SafeCRule::PointerCast,
       "a pointer conversion between different types has no ownership rule; "
       "convert it in an '__unsafe { }' block");
}

void FunctionCheck::load(cir::LoadOp Op) {
  Value Addr = Op.getAddr(), Res = Op.getResult();
  mlir::Type T = Res.getType();
  Val *V = val(Addr);
  if (!V)
    return fail(SafeCRule::NoOwnershipRule, "a load from a value with no ownership rule");
  if (V->K == Val::Local) {
    Value A = V->Of;
    const Var &X = Vars[A];
    if (X.View) {
      Vals[Res] = mk(Val::View);
      return;
    }
    if (!X.Pointer) {
      if (ownersIn(T))
        return fail(SafeCRule::CopiesOwner,
                    "this copies a struct that owns memory; pass a pointer to it");
      return;
    }
    if (const auto *P = dyn_cast_or_null<ParmVarDecl>(X.VD);
        P && R.changesView(P->getType())) {
      Vals[Res] = mk(Val::ViewAt, Fn.getArgument(P->getFunctionScopeIndex()));
      return;
    }
    reparent(Res);
    const Node *N = node(A);
    if (!N)
      return fail(SafeCRule::ReadBeforeSet, nameOf(A) + " may be unset here");
    if (markedUnchecked(A)) {
      Vals[Res] = mk(Val::Raw);
      return;
    }
    if (N->K == Node::Static) {
      bool OnlyNull = N->OnlyNull;
      S->N[Res] = plain(Node::Static);
      S->N[Res].edit().OnlyNull = OnlyNull;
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
        S->N[Res].edit().Null = Null;
        S->N[Res].edit().Made = Made;
        S->N[A] = plain(Node::Own);
        S->N[A].edit().Null = true;
        S->N[A].edit().Untested = Untested;
        S->N[A].edit().UntestedBy = UntestedBy;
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
    if (!X.Owned && N->K == Node::Borrow && New.K == Node::Borrow)
      New.H = N->H;
    S->N[Res] = New;
    Vals[Res] = X.Owned ? mk(Val::OwnerOf, A) : mk(Val::Pointer, Res);
    return;
  }
  std::optional<Value> B = base(Addr, "read");
  if (!B)
    return;
  if (!isPtr(T)) {
    if (ownersIn(T))
      return fail(SafeCRule::CopiesOwner,
                  "this copies a struct that owns memory; pass a pointer to it");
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
    // Nothing says what an '__unsafe' global's pointers point to, or when that
    // ends.
    auto Global = addrRoot(Addr).getDefiningOp<cir::GetGlobalOp>();
    if (const VarDecl *D = Global ? globalDecl(Global) : nullptr;
        D && FileRules::unsafeVariable(D) && !holdsFunction(T) && inUnsafe()) {
      Vals[Res] = mk(Val::Raw);
      return;
    }
    return fail(SafeCRule::NoOwnershipRule, "a pointer loaded from static data has no rule");
  }
  if (auto M = Addr.getDefiningOp<cir::GetMemberOp>())
    if (libraryRecord(pointee(M.getAddr().getType())) &&
        !typesRecord(pointee(M.getAddr().getType())))
      return fail(SafeCRule::NoOwnershipRule,
                  "a pointer in a library's struct has no rule; a types file can "
                  "describe its fields (safe-c-docs/types.md)");
  if (ownerOutValue(Addr)) {
    Value P = Addr.getDefiningOp<cir::LoadOp>().getAddr();
    untested(P, Res, "'*" + Vars.lookup(P).Name + "'");
    if (Failed())
      return;
  }
  // Read, then null stored to the same place: a move out of it ('_Take').
  bool Take = false;
  mlir::Operation *TakeStore = nullptr;
  for (mlir::Operation *Q = Op->getNextNode(); Q; Q = Q->getNextNode()) {
    if (auto St = mlir::dyn_cast<cir::StoreOp>(Q); St && St.getAddr() == Addr) {
      auto C = St.getValue().getDefiningOp<cir::ConstantOp>();
      Take = C && C.isNullPtr();
      TakeStore = Q;
      break;
    }
    if (!mlir::isa<cir::ConstantOp>(Q))
      break;
  }
  // (A pool's block is a borrow: nothing moves it out to be freed alone.)
  if (Take && inPool(fieldOf(Addr)))
    return fail(SafeCRule::NotTheOwner,
                "'_Take' moves an owner out of an '_Owned' field; an '_In_pool' "
                "field holds a borrow, which ends with its pool: set it to null");
  if (Take) {
    mutate(*B, "'_Take'" + here(), "'_Take'", "'_Take'");
    if (Failed())
      return;
    dependentsNulled(TakeStore, Addr, "'_Take' emptied");
    if (Failed())
      return;
    takenFrom(*B);
    setNode(Res, plain(Node::Own));
    S->N[Res].edit().Made = declaredMaker(declaredType(Addr));
    Val N = mk(Val::Owner);
    N.Typed = true;
    N.Took = true;
    Vals[Res] = N;
    return;
  }
  bool Cap = capable(node(*B));
  // An '_In_pool' field points into the pool its struct is in.
  const FieldDecl *F = fieldOf(Addr);
  // An '_In_pool_of(p)' field points into the pool 's->p' owns.
  Home H = inPool(F) ? homeOf(Addr) : fieldHome(Addr, inPoolOf(F));
  // An '_In_pool_of(p)' field points into what 's->p' owns, not into this
  // field: hung from the struct, so '_Take(s->p)' is no disjoint change.
  Value From = *B;
  if (inPoolOf(F))
    if (const Node *AN = node(*B); AN && AN->K == Node::Borrow && AN->Parent)
      From = AN->Parent;
  setNode(Res, borrow(From, Cap));
  if (Node *N = edit(Res); N && N->K == Node::Borrow)
    N->H = H;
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
  bool Blk = false;
  while (P) {
    const Node *N = node(P);
    bool Temp = !Vars.count(P) && N && N->K == Node::Borrow && N->Parent;
    if (P != A && !Temp)
      break;
    if (Temp && P != A)
      Blk |= N->Block;
    if (P == A || !N || !N->Same) {
      Field = Temp && P != A ? N->Field : -1;
      Record = Field >= 0 ? N->Record : mlir::Type();
    }
    P = N ? N->Parent : Value();
  }
  if (!P)
    return fail(SafeCRule::OutlivesReferent,
                "this would make " + nameOf(A) + " borrow from itself");
  // A variable may not be pointed to from outside its block.
  Value Root = rootOf(*S, P);
  auto RIt = Vars.find(Root);
  if (RIt != Vars.end() && !RIt->second.Pointer && !X.Temporary) {
    const Var &RV = RIt->second;
    if (StringRef(X.Name).starts_with("__retval") || X.Name.empty())
      return fail(SafeCRule::OutlivesReferent,
                  "this returns a pointer to " + nameOf(Root) + ", which ends with the function");
    if (RV.Scope.empty() || X.Scope.empty())
      return fail(SafeCRule::OutlivesReferent,
                  nameOf(A) + " points to a variable or temporary with no known "
                              "block");
    if (!StringRef(X.Scope).starts_with(RV.Scope))
      return fail(SafeCRule::OutlivesReferent,
                  nameOf(A) + " outlives " + nameOf(Root) + ", which it would point to; declare " +
                      nameOf(Root) + " in the same block or an outer one");
  }
  S->N[A] = borrow(P, Cap);
  if (S->N[A].edit().K == Node::Borrow) {
    S->N[A].edit().Field = Field;
    S->N[A].edit().Record = Record;
    S->N[A].edit().Block = Blk;
  }
}

void FunctionCheck::store(cir::StoreOp Op) {
  Value V = Op.getValue(), D = Op.getAddr();
  mlir::Type T = V.getType();
  Val *DV = val(D);
  if (!DV)
    return fail(SafeCRule::NoOwnershipRule, "a store to a value with no ownership rule");
  if (ownerOutValue(V)) {
    std::string P = Vars.lookup(V.getDefiningOp<cir::LoadOp>().getAddr()).Name;
    return fail(SafeCRule::OwnerOutArgument,
                "'" + P + "' is an owner out parameter, which is not copied; use '*" + P +
                    "', or pass '" + P + "' on to another owner out parameter");
  }
  if (DV->K == Val::Local) {
    Value A = DV->Of;
    Var X = Vars[A];
    if (isa_and_nonnull<ParmVarDecl>(X.VD) && !FD->isMain() &&
        FileRules::pointsToStatic(X.VD->getType()) &&
        !mlir::isa<mlir::BlockArgument>(V))
      return fail(SafeCRule::ViewUse, nameOf(A) + " keeps the array it was given; use an index");
    if (X.View)
      return assignView(A, V);
    if (fixedPart(D) || fixedPart(A))
      return fail(SafeCRule::ViewUse,
                  "a '_View' with several pointers keeps them while it is behind a "
                  "pointer; only its numbers change, or pass the pointer to change");
    if (!X.Pointer) {
      // The results of an allowed asm statement are all integers.
      if (ownersIn(T) && !V.getDefiningOp<cir::InlineAsmOp>()) {
        auto C = V.getDefiningOp<cir::ConstantOp>();
        if (!C || !constantOk(C.getValue(), T))
          return fail(SafeCRule::CopiesOwner,
                      "this copies a struct that owns memory; fill it field by "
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
      const Node *N = node(V);
      if (!N)
        return fail(SafeCRule::NoOwnershipRule, "this parameter has no ownership rule");
      S->F[A] = Fields();
      if (X.Owned) {
        S->N.erase(V);
        S->N[A] = plain(Node::Own);
        S->N[A].edit().Made = declaredMaker(X.VD ? X.VD->getType() : QualType());
      } else if (markedUnchecked(A)) {
        S->N[A] = plain(Node::Static);
      } else if (N->K == Node::Static) {
        S->N[A] = plain(Node::Static);
      } else {
        bool Cap = N->Capable;
        S->N[A] = borrow(V, Cap);
        S->N[A].edit().H = Home{V, {}};
        // '_In_pool_of(p)': a block of the pool of parameter 'p', or, when 'p' is
        // a block, of the pool 'p' is in: the home the chain of tags ends at.
        if (const auto *P = dyn_cast_or_null<ParmVarDecl>(X.VD)) {
          int K = poolRootOf(FD, int(P->getFunctionScopeIndex()));
          if (K >= 0 && Fn.getNumArguments() != FD->getNumParams())
            return fail(SafeCRule::NoOwnershipRule,
                        "this function's parameters have no ownership rule");
          if (K >= 0) {
            S->N[A].edit().H = Home{Fn.getArgument(K), {}};
            S->N[A].edit().Block = true;
          }
        }
      }
      return;
    }
    // The tags of the function's '_In_pool_of' pointers name this parameter's pool.
    if (const auto *P = dyn_cast_or_null<ParmVarDecl>(X.VD);
        P && namedPool(FD, P->getFunctionScopeIndex()))
      return fail(SafeCRule::PoolLifetime,
                  "'" + P->getNameAsString() +
                      "' cannot be reassigned: it is the pool of an "
                      "'_In_pool_of' parameter or result, which would then name the "
                      "wrong pool");
    if (ownerOutVar(A))
      return fail(SafeCRule::OwnerOutArgument,
                  nameOf(A) +
                      " is an owner out parameter, which keeps the address it "
                      "was given; assign to '*" +
                      X.Name + "' instead");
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
      return fail(SafeCRule::ViewUse, "a parameter that may change a '_View' is not assigned");
    Val *XV = val(V);
    if (!XV)
      return fail(SafeCRule::NoOwnershipRule, "a pointer value with no ownership rule");
    Val SV = *XV;
    Home H = homeOf(V);
    forgetHomes(A);
    if (H.Root == A)
      H = Home();
    S->F[A] = Fields();
    if (X.Owned) {
      if (SV.K == Val::Owner && SV.Zeroed)
        setFields(A, {}, true);
      if (lost(A, "when it is given another value" + here()))
        return;
      bool Null = XV->K == Val::Null;
      const Node *VN = node(V);
      const Maker *Made = VN && VN->K == Node::Own ? VN->Made : nullptr;
      Value Grew = VN && VN->K == Node::Own ? VN->Grew : Value();
      takeOwner(V, "moved");
      if (Failed())
        return;
      killDescendants(A, "its owner was given another value" + here());
      // Null now ('_Take(x)' stores it), which the nullability analysis may
      // not know: still untested.
      bool Untested = Null && node(A) && node(A)->Untested;
      std::string UntestedBy = Untested ? node(A)->UntestedBy : "";
      S->N[A] = plain(Node::Own);
      S->N[A].edit().Null = Null;
      S->N[A].edit().Made = Made;
      S->N[A].edit().Grew = Grew;
      S->N[A].edit().Untested = Untested;
      S->N[A].edit().UntestedBy = UntestedBy;
      return;
    }
    if (SV.K == Val::Static && SV.ThreadLocal)
      return fail(SafeCRule::OutlivesReferent,
                  "the address of a '_Thread_local' variable is not kept: it ends with its thread, "
                  "and a pointer kept elsewhere could outlive it; use the variable by name");
    if (SV.K == Val::Null || SV.K == Val::Static) {
      reparent(A);
      S->N[A] = plain(Node::Static);
      S->N[A].edit().OnlyNull = SV.K == Val::Null;
      return;
    }
    if (SV.K == Val::Function)
      return fail(SafeCRule::NoOwnershipRule, "a function pointer has no ownership rule");
    if (SV.K == Val::Owner) {
      // Written '_Owned' but read as a plain pointer: a string result kept
      // in a variable that does not say it holds one (usability round 2:
      // 'char *_Owned _Nullable copy = strdup(s)').
      if (X.VD && (isOwned(X.VD->getType()) ||
                   (X.VD->getTypeSourceInfo() &&
                    isOwned(X.VD->getTypeSourceInfo()->getType()))))
        return fail(SafeCRule::MayLeak,
                    nameOf(A) + " is '_Owned', but as a local 'char *' it is "
                                "a buffer with bounds, and the value is converted on the way "
                                "in, which loses the owner; for a string (strdup, asprintf) "
                                "declare it 'char *_Owned _Nullable __null_terminated'");
      return fail(SafeCRule::MayLeak, "the result is an owner; keep it in an '_Owned' variable");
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
    assignBorrow(A, P, Cap);
    if (Node *N = edit(A); N && N->K == Node::Borrow && !Failed())
      N->H = H;
    return;
  }
  if (!isPtr(T)) {
    std::optional<Value> B = base(D, "write");
    if (!B)
      return;
    // Static data reached through a pointer is read only: main's argv and
    // envp strings, which any thread may be handed (round 8: y88-y92). A
    // global is written by its name, where its own rules apply.
    if (isStaticBase(B) && !namedGlobal(D))
      return fail(SafeCRule::SharedMutable,
                  "this writes static data through a pointer, which any thread "
                  "may hold; write the global by its name, or copy it first");
    if (ownersIn(T))
      return fail(SafeCRule::CopiesOwner,
                  "this copies a struct that owns memory; move its fields one by "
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
      return fail(SafeCRule::NoOwnershipRule,
                  "a function pointer is stored where its type is not known");
    functionArgument(V, Formal);
    return;
  }
  if (inStaticField(D)) {
    if (!base(D, "write"))
      return;
    if (!isStatic(V))
      fail(SafeCRule::StaticOnly,
           "a '_Static' field holds only literals and the addresses of globals");
    return;
  }
  // An '_In_pool' field (F1): it keeps a borrow, so what it points to must
  // last as long as the struct does, which the same pool is. Nothing is
  // freed by the store, so no other borrow ends.
  if (const FieldDecl *F = fieldOf(D); inPool(F)) {
    std::optional<Value> DB = base(D, "write");
    if (!DB)
      return;
    if (isNull(V))
      return;
    std::string Field = "'" + F->getNameAsString() + "'";
    std::string Name = written(V).empty() ? "this pointer" : "'" + written(V) + "'";
    std::optional<Value> VB = base(V, "stored");
    if (!VB)
      return;
    Home HV = *VB ? homeOf(V) : Home(), HD = *DB ? homeOf(D) : Home();
    if (!HV)
      return fail(SafeCRule::PoolLifetime,
                  Name + " is not in a pool, so nothing keeps it as long as " + Field +
                      " is; store a block of the struct's pool (its "
                      "allocator's result, or a part of one) or null");
    if (!HD)
      return fail(SafeCRule::PoolLifetime,
                  "the struct holding " + Field +
                      " is not known to be in a pool; "
                      "write it through a block of a pool, a parameter, or another "
                      "'_In_pool' field");
    if (HV != HD)
      return fail(SafeCRule::PoolLifetime, Name + " is in " + homeName(HV) +
                                               ", but the struct holding " + Field + " is in " +
                                               homeName(HD) + "; " + homeName(HV) +
                                               " may be freed first and leave " + Field +
                                               " pointing at "
                                               "freed memory; allocate it from the struct's pool");
    return;
  }
  // An '_In_pool_of(p)' field (F4): a block of the pool 's->p' owns, named
  // through the same 's', so that '_Take(s->p)' finds it to null.
  if (const FieldDecl *F = fieldOf(D); const FieldDecl *P = inPoolOf(F)) {
    std::optional<Value> DB = base(D, "write");
    if (!DB)
      return;
    if (val(V) && val(V)->K == Val::Null)
      return;
    std::string Name = written(V).empty() ? "this pointer" : "'" + written(V) + "'";
    std::optional<Value> VB = base(V, "stored");
    if (!VB)
      return;
    Home HD = fieldHome(D, P), HV = *VB ? homeOf(V) : Home();
    if (!HD)
      return fail(SafeCRule::PoolLifetime,
                  "'" + F->getNameAsString() +
                      "' is written through a "
                      "variable that points to its struct, as '" +
                      P->getNameAsString() + "' is read for the allocation: 'c->" +
                      F->getNameAsString() + "' with 'c' a local or parameter");
    if (HV != HD)
      return fail(SafeCRule::PoolLifetime,
                  Name + " is stored in '" + F->getNameAsString() +
                      "', which "
                      "points into " +
                      homeName(HD) +
                      ", but it is not known to "
                      "be a block of that pool, and its own pool may be freed "
                      "first; copy it into " +
                      homeName(HD) +
                      " with that pool's "
                      "allocator");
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
            S->F[Pl->first].edit().set(Pl->second, true);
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
        (FIt == S->F.end() || !FIt->second->empty(Pl->second)))
      return fail(SafeCRule::MayLeak,
                  pathName(Pl->first, Pl->second) +
                      " may still own memory when it is given another value; free it "
                      "first (free(_Take(...))), or move it out with '_Take'");
    S->F[Pl->first].edit().set(Pl->second, XV && XV->K == Val::Null);
  }
  if (forgetsMaker(V, declaredType(D), "the place it is stored in"))
    return;
  const Node *Given = node(XV && XV->Of ? XV->Of : V);
  const bool Full = !Given || holds(*Given);
  takeOwner(V, "stored");
  if (Failed())
    return;
  if (ownerOutValue(D))
    if (Node *N = edit(D.getDefiningOp<cir::LoadOp>().getAddr()))
      N->Untested = false;
  std::optional<Value> B = base(D, "write");
  if (!B)
    return;
  if (!*B)
    return fail(SafeCRule::NoOwnershipRule, "an owner is stored in static data, which has no rule");
  mutate(*B, "a store" + here(), "this store", "the store");
  if (Value A = Full && !place(D) ? ownerArray(*B) : Value()) {
    auto [It, New] = S->Arrays.try_emplace(A, State::Once);
    if (!New)
      It->second = It->second == State::Taken ? State::Once : State::Often;
  }
}

void FunctionCheck::call(cir::CallOp Op) {
  Value Res = Op->getNumResults() ? Op->getResult(0) : Value();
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
  // A function without a prototype is called through a cast of its address,
  // and a 'const' global function pointer's value is folded to the function's
  // address: those are calls by name.
  StringRef NoProto;
  if (Op.isIndirect()) {
    if (auto C = Op.getIndirectCall().getDefiningOp<cir::ConstantOp>())
      if (auto GV = mlir::dyn_cast<cir::GlobalViewAttr>(C.getValue());
          GV && !GV.getIndices())
        if (auto F = mlir::SymbolTable::lookupNearestSymbolFrom<cir::FuncOp>(
                Op, GV.getSymbol());
            F && F.getFunctionType() == pointee(C.getResult().getType()))
          NoProto = F.getSymName();
    if (cir::FuncOp F = noProtoFunction(Op.getIndirectCall(),
                                        Op.getIndirectCall().getType()))
      NoProto = F.getSymName();
  }
  if (Op.isIndirect() && NoProto.empty()) {
    Through = calledThrough(Op.getIndirectCall());
    if (!Through || !R.marks(Through))
      return fail(SafeCRule::NoOwnershipRule,
                  "a call through a function pointer has no ownership rule unless the "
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
  if (const FunctionDecl *D = R.addedContract(Callee)) {
    Callee = D;
    Contracted = true;
  }
  if (R.callNeedsUnsafe(Callee))
    return fail(SafeCRule::NoOwnershipRule,
                "no ownership rule covers '" + Name + "', whose parameters or "
                "result are pointers to pointers or a function that takes one; "
                "call it from a function annotated '__unsafe'");
  if (Callee) {
    lockCall(Callee, Name, Op.getArgOperands());
    if (Failed())
      return;
  }
  // A builtin (wcslen) given a contract by a types file is read the same way.
  // '_Until_next_call' changes only what its result is: its arguments are
  // checked as any call's are.
  const bool ThreadVariable = safec::threadVariable(Callee);
  const bool Ours =
      (Through || ours(Callee) || Contracted) && !ThreadVariable;
  const bool UntilNext = FileRules::untilNextCall(Callee);
  Lib K0 = Ours             ? Lib::None
           : ThreadVariable ? Lib::Static
                            : libraryContract(Name);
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
      if (V && V->Of && node(V->Of))
        takenFrom(V->Of);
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
        return fail(SafeCRule::ViewUse, "a '_View' is passed only to functions of this program");
  for (auto [I, A] : llvm::enumerate(Args)) {
    if (!isPtr(A.getType()))
      continue;
    Val *V = val(A);
    if (!V)
      return fail(SafeCRule::NoOwnershipRule, "this argument has no ownership rule");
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
      return fail(SafeCRule::OwnerOutArgument,
                  "'" + P +
                      "' is an owner out parameter, which is passed on only as "
                      "another owner out parameter; pass '*" +
                      P + "' to lend what it holds");
    }
    if (Ours && I < NumParams() && pointerKind(ParamType(I)) == "static") {
      if (!isStatic(A))
        return fail(SafeCRule::StaticOnly,
                    "this parameter is '_Static': a literal or the address of a "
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
        return fail(SafeCRule::NoOwnershipRule,
                    "this takes main's arguments, or a parameter of the same type");
    }
    // What the callee puts there is any pointer, so nothing else may be there.
    if (Ours && I < NumParams() && FileRules::pointsToUnchecked(ParamType(I))) {
      auto L = A.getDefiningOp<cir::LoadOp>();
      auto P = L ? Vars.find(L.getAddr()) : Vars.end();
      bool HandedOn = P != Vars.end() && isa_and_nonnull<ParmVarDecl>(P->second.VD) &&
                      FileRules::pointsToUnchecked(P->second.VD->getType());
      if (V->K != Val::Null && !HandedOn &&
          !(V->K == Val::Local && Vars.lookup(V->Of).Pointer && markedUnchecked(V->Of)))
        return fail(SafeCRule::UncheckedPointer,
                    "this takes the address of an '_Unchecked' variable");
      if (V->K == Val::Local)
        continue;
    }
    if (V->K == Val::Local && Vars.lookup(V->Of).Pointer)
      return fail(SafeCRule::NoOwnershipRule,
                  "the address of a pointer variable is passed, which has no rule; "
                  "pass the struct that holds the pointer, or return the pointer");
    if (V->K == Val::Function || mlir::isa<cir::FuncType>(pointee(A.getType()))) {
      const FunctionProtoType *Formal =
          I < (Through || Callee ? NumParams() : 0)
              ? FileRules::pointedProto(ParamType(I))
              : nullptr;
      if (V->K == Val::Null && Formal)
        continue;
      if (!Formal || !(Ours || K0 == Lib::Callback || K0 == Lib::InsideSecond))
        return fail(SafeCRule::NoOwnershipRule, "a function passed here has no ownership rule");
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
      O.Made = &Makers.try_emplace(Name.str(), Maker{Name.str(), Closers, familyOf(Closers)})
                    .first->second;
    else if (Through || Callee)
      O.Made = declaredMaker(Through ? Through->getReturnType() : Callee->getReturnType());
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
      return fail(SafeCRule::UncheckedCall, "'" + Name +
                                                "' has no ownership contract; call it from a small "
                                                "function annotated '__unsafe' whose parameters say "
                                                "what it frees");
    if (K == Lib::Static) {
      Vals[Res] = mk(Val::Static);
      Vals[Res].ThreadLocal = ThreadVariable;
      return;
    }
    if (K == Lib::Frees) {
      if (FreeArg >= Args.size())
        return fail(SafeCRule::NoOwnershipRule, "'" + Name + "' frees an argument it is not given");
      // What one library makes, another's free may not free.
      if (madeForAnother(Args[FreeArg], FreeFamily, Name))
        return;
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
            return fail(SafeCRule::MayLeak,
                        "this frees a struct whose fields may still own memory; free "
                        "what they own first, in a function of its own (as in "
                        "'node_free(_Take(...))')");
          if (auto Full = fullField(Pl->first, {}))
            return fail(SafeCRule::MayLeak,
                        nameOf(Pl->first) + " is freed while " + pathName(Pl->first, *Full) +
                            " may still own memory; free that first (free(_Take(...)))");
        }
      }
      takeOwner(Args[FreeArg], Name == "free" ? "freed" : "closed");
      return;
    }
    if (K == Lib::Reallocs) {
      if (madeForAnother(Args[0], "free", Name))
        return;
      const Val *X = val(Args[0]);
      Value Old = X && X->K == Val::OwnerOf ? X->Of : Args[0];
      const Node *ON = node(Old);
      const bool Owner = ON && ON->K == Node::Own;
      const bool Holds = Owner && !ON->Null;
      const Maker *Before = ON ? ON->Made : nullptr;
      takeOwner(Args[0], "passed to 'realloc' (which may free it)");
      if (Failed())
        return;
      // The last time round a loop: that call's result is not this one's.
      for (auto &KV : S->N) {
        if (KV.second->Grew == Res)
          KV.second.edit().Grew = Value();
        if (KV.second->Awaits == Res)
          KV.second.edit().Awaits = Value();
      }
      NewOwner(false, false);
      // Only realloc's own null means that the block was left alone: it is
      // emitted with a size of at least 1 (CGExpr.cpp), since glibc's frees
      // the block and returns null for 0.
      if (Owner && Name == "realloc") {
        S->N[Res].edit().Grew = Res;
        Node &D = S->N[Old].edit();
        D.Leaky = Holds;
        D.Awaits = Res;
        D.Before = Before;
      }
      return;
    }
    for (auto [I, A] : llvm::enumerate(Args)) {
      if (!isPtr(A.getType()) || int(I) == OutArg ||
          mlir::isa<cir::FuncType>(pointee(A.getType())))
        continue;
      if (!base(A, "passed to '" + Name + "'"))
        return;
      if (ownersIn(pointee(A.getType())) && !libraryRecord(pointee(A.getType())))
        return fail(SafeCRule::CopiesOwner, "'" + Name + "' works on bytes, and these hold owners");
      if (val(A)->K == Val::Owner)
        return fail(SafeCRule::MayLeak, "this owner would be lost");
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
        return fail(SafeCRule::NoOwnershipRule, "the result of '" + Name + "' has no rule");
      if (val(Args[OutArg])->K == Val::Null)
        return;
      Value A = val(Args[OutArg])->Of;
      Var X = Vars.lookup(A);
      if (!X.Pointer)
        return fail(SafeCRule::NoOwnershipRule, "this is not a pointer variable");
      if (K == Lib::OwnerOut) {
        if (!X.Owned)
          return fail(SafeCRule::NotTheOwner,
                      "'" + Name + "' makes a new owner; declare " + nameOf(A) + " '_Owned'");
        // A failed call may leave it as it was.
        const Node *N = node(A);
        if (!N || N->K != Node::Own)
          return fail(SafeCRule::ReadBeforeSet, "a failed '" + Name + "' may leave " + nameOf(A) +
                                                    " as it was; set it to NULL first");
        killDescendants(A, "'" + Name + "' gave its owner another value" + here());
        return;
      }
      if (X.Owned)
        return fail(SafeCRule::NotTheOwner, "'" + Name + "' makes " + nameOf(A) +
                                                " point into its first "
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
        return fail(SafeCRule::NoOwnershipRule, "the result of '" + Name + "' has no rule");
      return;
    }
  }
  // '...' is read by an '__unsafe' function's body, which frees and keeps none
  // of it.
  for (unsigned I = NumParams(); I < Args.size(); ++I) {
    if (Through || !R.trusted(Callee))
      return fail(SafeCRule::NoOwnershipRule,
                  "a function with '...' has no ownership rule unless it is "
                  "'__unsafe'");
    Value A = Args[I];
    if (!isPtr(A.getType())) {
      if (ownersIn(A.getType()))
        return fail(SafeCRule::NoOwnershipRule,
                    "a struct that holds pointers is not passed to '...'");
      continue;
    }
    if (!base(A, "passed to '" + Name + "'"))
      return;
    if (ownersIn(pointee(A.getType())) || val(A)->K == Val::Owner)
      return fail(SafeCRule::CopiesOwner, "what owns memory is not passed to '...'");
  }
  struct Use {
    Value Base;
    bool Changes;
    unsigned Index;
    bool OwnerOut = false;
  };
  SmallVector<Use, 4> Uses;
  SmallVector<Value, 2> Changed;
  // 'f(cb, user)' declared 'callback(cb, user)': the call may run 'cb' with
  // '*user', which may change it, so the call changes what the user owns.
  std::optional<safec::CallbackPair> Pair = Through ? std::nullopt : callbackOf(Op);
  std::string CalledBack;
  for (unsigned I = 0; I < Args.size() && I < NumParams(); ++I) {
    QualType PT = ParamType(I);
    if (Pair && I == Pair->User && isPtr(Args[I].getType())) {
      Value Orig = Args[I];
      for (auto C = Orig.getDefiningOp<cir::CastOp>();
           C && C.getKind() == cir::CastKind::bitcast;
           C = Orig.getDefiningOp<cir::CastOp>())
        Orig = C.getSrc();
      std::optional<Value> B = base(Args[I], "passed to '" + Name + "'");
      if (!B)
        return;
      // Safe C keeps no borrow past a call, so what a callback may get later
      // must last as long as the program: not a '_Thread_local', which ends
      // with its thread while the library may call back from another.
      if (Pair->Later && (!isStaticBase(B) || threadLocalValue(Orig)))
        return fail(SafeCRule::OutlivesReferent,
                    "'" + Name +
                        "' may call its callback after it returns, when "
                        "what its 'void *' points to may be gone; pass a global that "
                        "is not '_Thread_local', or declare the callback parameter "
                        "'_Noescape' if '" +
                        Name + "' calls it only before returning");
      if (isStaticBase(B))
        continue;
      if (const FunctionDecl *Cb = Pair->Callback < Args.size()
                                       ? namedFunction(Args[Pair->Callback])
                                       : nullptr)
        CalledBack = "'" + Cb->getNameAsString() + "', which '" + Name.str() +
                     "' calls back,";
      // (A 'void *' from an '__unsafe' helper hides its type: anything.)
      Uses.push_back({*B, mlir::isa<cir::VoidType>(pointee(Orig.getType())) ||
                              ownersIn(pointee(Orig.getType())),
                      I});
      continue;
    }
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
          return fail(SafeCRule::ViewUse, "copy this '_View' into a variable first");
      } else {
        Val *X = val(Args[I]);
        if (X && (X->K == Val::ViewAt ||
                  (X->K == Val::Local && Vars.lookup(X->Of).View)))
          Slot = X->Of;
        if (!Slot && Changes)
          return fail(SafeCRule::ViewUse, "a '_View' that is changed is a variable or a parameter");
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
          // (hasOwners, not changeFrees: the parts of a view share their
          // root, so a library's struct in one (inih's FILE) changing would
          // end every other part. A borrow out of such a part is not ended
          // here yet.)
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
    bool Owners = ownersIn(pointee(Args[I].getType())) || R.changeFrees(PT->getPointeeType());
    bool Const = PT->getPointeeType().isConstQualified();
    if (isStaticBase(B)) {
      // (A struct whose pointers are all '_Static' frees nothing when changed:
      // a ring buffer in a global, over a global array.)
      const RecordDecl *RD = recordOf(pointee(Args[I].getType()));
      if (RD && !R.canFree(R.Ctx.getCanonicalTagType(RD)))
        Owners = false;
      if (!Const && Owners && val(Args[I])->K == Val::Static)
        return fail(SafeCRule::SharedMutable,
                    "static data is passed to '" + Name + "', which may change it");
      continue;
    }
    // A block of a pool holds no owner and no borrow but '_In_pool' ones (H4):
    // a change through it frees nothing.
    if (R.poolStruct(PT->getPointeeType()) && !R.canFree(PT->getPointeeType()))
      Owners = false;
    Uses.push_back({*B, !Const && Owners, I, FileRules::ownerOut(PT)});
  }
  // '_In_pool_of(p)' parameters: each argument is a block of the pool passed
  // as 'p'. Names bind it, so a call through a pointer has no such rule.
  auto PoolOf = [&](int I) { return Callee ? poolParamOf(Callee, I) : -1; };
  for (unsigned I = 0; I < Args.size() && I < NumParams(); ++I) {
    if (Through && pointerKind(ParamType(I)) == "in_pool_of")
      return fail(SafeCRule::PoolLifetime,
                  "a function with an '_In_pool_of' parameter is called by "
                  "name, not through a function pointer, so the checker can "
                  "see which argument is the pool");
    int K = PoolOf(int(I));
    if (K < 0 || unsigned(K) >= Args.size())
      continue;
    Val *X = val(Args[I]);
    if (isNull(Args[I]))
      continue;
    bool BlockK = poolBlockParam(Callee, K, [&](QualType T) { return R.poolStruct(T); });
    // (A block names the pool it is in; an owner of a pool is in none.)
    Home H = homeOf(Args[I]), PH = BlockK ? homeOf(Args[K]) : handleHome(Args[K]);
    std::string P = Callee->getParamDecl(K)->getNameAsString();
    // 'P' is a block: this argument is in the pool the argument for 'P' is
    // in, which that argument's own check (or its caller) vouches for.
    bool InPool = H && (BlockK ? blockPointer(Args[I])
                               : X && X->K == Val::Pointer && inBlock(X->Of));
    if (BlockK && (!InPool || H != PH)) {
      std::string Arg = written(Args[I]).empty() ? "this pointer" : "'" + written(Args[I]) + "'";
      std::string Tag = "argument " + std::to_string(I + 1) + " of '" + Name.str() +
                        "' is '_In_pool_of(" + P + ")', so it must be in the pool of the "
                        "block passed as '" + P + "'";
      if (!PH)
        return fail(SafeCRule::PoolLifetime, Tag + ", and argument " + std::to_string(K + 1) +
                                                 " is not known to be in a "
                                                 "pool; pass a block of a pool for '" +
                                                 P + "'");
      if (!InPool)
        return fail(SafeCRule::PoolLifetime, Arg + " is not known to be in a pool, but " + Tag +
                                                 ", which is " + homeName(PH) +
                                                 "; allocate it from " + homeName(PH));
      return fail(SafeCRule::PoolLifetime, Arg + " is in " + homeName(H) + ", but " + Tag +
                                               ", which is " + homeName(PH) + "; " + homeName(H) +
                                               " may be freed first, so allocate " + Arg +
                                               " from " + homeName(PH));
    }
    if (!InPool || H != PH)
      return fail(SafeCRule::PoolLifetime,
                  "argument " + Twine(I + 1) + " of '" + Name +
                      "' must be a block of the pool "
                      "passed as '" +
                      P + "' (it is '_In_pool_of(" + P +
                      ")'), and "
                      "this pointer is not known to be one; pass a pointer from that "
                      "pool's allocator, or an '_In_pool' field of a block in it");
  }
  // A borrowed pool handle passed next to blocks of its own pool: a borrow
  // of a pool never ends a block (only its owner destroys or resets it, H1),
  // and nothing in a block can be freed but with the pool (H4). The callee
  // may change only what the pool owns, never a block.
  auto PoolAlias = [&](const Use &U, const Use &W) {
    return Callee && Ours && !U.OwnerOut && !W.OwnerOut && !W.Changes &&
           pointerKind(ParamType(U.Index)).empty() && PoolOf(int(W.Index)) == int(U.Index);
  };
  for (const Use &U : Uses)
    for (const Use &W : Uses)
      if (&U != &W && U.Changes && rootOf(*S, U.Base) == rootOf(*S, W.Base) &&
          !disjoint(U.Base, W.Base) && !PoolAlias(U, W)) {
        // (OUTARGS.md rule 9 for owner out arguments.)
        if (U.OwnerOut || W.OwnerOut)
          return fail(SafeCRule::SharedOwnerArguments,
                      "'" + Name +
                          "' may free or replace what its owner out argument "
                          "owns, so no other argument of the call may reach it; pass the "
                          "other argument after the call");
        return fail(SafeCRule::SharedOwnerArguments,
                    "two arguments of '" + Name +
                        "' reach the same owner and it "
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
  // A pool allocator changes the pool, but frees and moves no block of it.
  const bool Alloc = Ours && FileRules::poolAllocator(Callee);
  // A result '_In_pool_of(p)' is a block of the pool passed as 'p'.
  const int ResPool = PoolOf(-1);
  if (ResPool >= 0) {
    From = nullptr;
    for (const Use &U : Uses)
      if (int(U.Index) == ResPool)
        From = &U;
    if (!From)
      return fail(SafeCRule::PoolLifetime, "the result of '" + Name +
                                               "' is in the pool passed as '" +
                                               Callee->getParamDecl(ResPool)->getNameAsString() +
                                               "', but this call does not pass a pool for it");
  }
  // A borrowed handle of the pool a parameter or the result of a function
  // this program checks is '_In_pool_of': that function ends no block of the
  // pool, since its body may change the pool only through the allocator and
  // other such functions (mutate).
  auto KeepsBlocks = [&](const Use &U) {
    return (Alloc && &U == From) ||
           (Ours && Callee && pointerKind(ParamType(U.Index)).empty() &&
            namedPool(Callee, U.Index));
  };
  bool FromCap = From && capable(node(From->Base));
  for (unsigned I = 0; I < Args.size() && I < NumParams(); ++I) {
    QualType PT = ParamType(I);
    if (!PT->isPointerType() || !isOwned(PT))
      continue;
    // A library's free function, whose body this compiler never sees: it
    // frees only what its own allocator made. (One that no allocator names
    // may keep the block instead, so its maker says nothing.)
    if (Contracted && R.deallocs().contains(Callee->getCanonicalDecl()) &&
        madeForAnother(Args[I], Name, Name))
      return;
    if (Ours && !Contracted && forgetsMaker(Args[I], PT, "the parameter of '" + Name + "'"))
      return;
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
             Pair && U.Index == Pair->User && !CalledBack.empty() ? CalledBack
             // (Name is a phrase for a call through a pointer.)
             : PointerName.empty() ? ("'" + Name + "'").str() : std::string(Name),
             "the call", KeepsBlocks(U));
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
    // 'take(p, drop(&p))': p was read before the call freed or replaced it.
    // (mutate ends what p's object owns; here p itself has a new value.)
    killDescendants(Slot, "'" + Name + "' may have freed or replaced it" + here());
    Node *N = edit(Slot);
    if (!N)
      continue;
    // Null after this says nothing of an earlier 'realloc'.
    N->Grew = N->Awaits = Value();
    // What the call finds there it frees as the parameter says, and what it
    // leaves there the caller frees as the variable says.
    QualType Pointee = ParamType(U.Index)->getPointeeType();
    if (Ours && !Contracted) {
      QualType Decl = declaredType(ownerOutValue(Args[U.Index]) ? Args[U.Index] : Slot);
      if (!Decl.isNull() && safec::ownedBy(Decl) != safec::ownedBy(Pointee))
        return fail(SafeCRule::WrongDeallocator,
                    "'" + Name + "' takes an owner freed by '" + freedBy(Pointee) +
                        "', and this one is declared as freed by '" + freedBy(Decl) + "'");
      if (N->K == Node::Own && N->Made && !N->Null && N->Made->Family != freedBy(Pointee) &&
          !R.isLibraryRecord(Pointee))
        return fail(SafeCRule::WrongDeallocator,
                    "'" + Name + "' takes an owner freed by '" + freedBy(Pointee) +
                        "', and this one is not");
    }
    if (N->K == Node::Own && Empties) {
      if (!(Ours && !Contracted) && N->Made && !N->Made->Closers.empty() && !N->Null && !llvm::is_contained(N->Made->Closers, Name))
        return fail(SafeCRule::WrongDeallocator, "this was made by '" + N->Made->Name + "', so '" +
                                                     N->Made->Closers[0] + "' must free it, not '" +
                                                     Name + "'");
      N->Null = true;
      N->Made = nullptr;
      N->Untested = true;
      N->UntestedBy = "'" + Name.str() + "'" + here();
      continue;
    }
    if (N->K == Node::Own) {
      N->Null = false;
      N->Made = declaredMaker(Pointee);
    }
    if (MayBeNull) {
      N->Untested = true;
      N->UntestedBy = "'" + Name.str() + "'" + here();
    }
  }
  // A pool handed to a '_Resets_pool' parameter loses every block: it is the
  // pool's owner the caller holds, so its borrows are the blocks. An owning
  // field handed to an owner out parameter may come back emptied. Either way
  // the field's '_In_pool_of' fields are nulled next (F5).
  for (unsigned I = 0; I < Args.size() && I < NumParams(); ++I) {
    QualType PT = ParamType(I);
    Value A = Args[I];
    if (FileRules::ownerOut(PT) && A.getDefiningOp<cir::GetMemberOp>()) {
      dependentsNulled(Op, A, "the call to '" + Name + "' may have emptied");
      if (Failed())
        return;
    }
    if (!PT->isPointerType() || pointerKind(PT) != "resets_pool")
      continue;
    std::string Why = ("'" + Name + "' reset its pool" + here()).str();
    std::string Act = ("'" + Name + "'").str();
    Val *X = val(A);
    auto L = A.getDefiningOp<cir::LoadOp>();
    const FieldDecl *F = L ? fieldOf(L.getAddr()) : nullptr;
    if (X && X->K == Val::OwnerOf) {
      killDescendants(X->Of, Why);
    } else if (F && isOwned(F->getType()) && L.getAddr().getDefiningOp<cir::GetMemberOp>()) {
      std::optional<Value> B = base(L.getAddr(), "reset");
      if (!B)
        return;
      if (*B)
        mutate(*B, Why, Act, "the call");
      dependentsNulled(Op, L.getAddr(), "'" + Name + "' reset");
    } else {
      return fail(SafeCRule::PoolEnded,
                  "'" + Name +
                      "' resets the pool it is given, ending every "
                      "block of it; pass the pool's owner (an '_Owned' variable or "
                      "an owning field), not a borrow of it");
    }
    if (Failed())
      return;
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
      fail(SafeCRule::CopiesOwner, "a struct that owns memory is returned by value");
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
  if (UntilNext) {
    if (From && !live(From->Base, "the result"))
      return;
    setNode(Res, borrow(From ? From->Base : Value(), false));
    Temporaries.insert(Res);
    Vals[Res] = mk(Val::Pointer, Res);
    return;
  }
  if (!From) {
    if (First < 0)
      return fail(SafeCRule::ReturnedBorrow,
                  "'" + Name +
                      "' returns a borrow of nothing; if the caller frees "
                      "the result, annotate it '_Owned'; if it is a literal or a "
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
  if (Alloc && !ResView) {
    Home H = unsigned(First) < Args.size() ? handleHome(Args[First]) : Home();
    if (Node *N = edit(Res); N && N->K == Node::Borrow) {
      N->Block = true;
      N->H = H;
    }
    Vals[Res].Fresh = true;
    Vals[Res].Zeroed = FileRules::annotated(Callee, "safec_zeroed");
  } else if (ResPool >= 0 && !ResView) {
    if (Node *N = edit(Res); N && N->K == Node::Borrow) {
      N->Block = true;
      N->H = handleHome(Args[ResPool]);
    }
  }
}

void FunctionCheck::ret(cir::ReturnOp Op) {
  if (!LocksOff)
    if (const VarDecl *L = differ(S->Held, ExitHeld)) {
      std::string F = "'" + FD->getNameAsString() + "'";
      if (isHeld(S->Held, L))
        return fail(SafeCRule::LockNotHeld, lockName(L) + " is still held when " + F +
                                                " returns; call "
                                                "'mutex_unlock(&" +
                                                L->getNameAsString() +
                                                ")' first on every "
                                                "path, or annotate " +
                                                F + " '_Acquires(&" + L->getNameAsString() + ")'");
      return fail(SafeCRule::LockNotHeld,
                  lockName(L) + " is not held when " + F + " returns, and " + F +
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
        return fail(SafeCRule::ReturnedBorrow, "'" + P->getNameAsString() +
                                                   "' is left with a pointer that is "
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
        return fail(SafeCRule::ViewUse, "copy this '_View' into a variable first");
    }
    const Node *N = live(K, "returned");
    if (!N)
      return;
    if (N->K != Node::Static &&
        (FirstBorrow < 0 || rootOf(*S, K) != Fn.getArgument(FirstBorrow)))
      return fail(SafeCRule::ReturnedBorrow,
                  "the pointer of a returned '_View' comes from inside the first "
                  "parameter that is not '_Owned'");
  }
  if (V && isPtr(V.getType())) {
    Val *X = val(V);
    if (!X)
      return fail(SafeCRule::NoOwnershipRule, "the returned value has no ownership rule");
    if (isOwned(FD->getReturnType())) {
      // 'malloc(f, 1)' on the function names what frees the result.
      unsigned Unused = 0;
      std::string Family;
      SmallVector<std::string, 2> Says;
      R.attrContract(FD, Unused, Says, Family);
      if (forgetsMaker(V, FD->getReturnType(), "this function's result",
                       Says.empty() ? std::string() : familyOf(Says)))
        return;
      takeOwner(V, "returned");
    } else if (pointerKind(FD->getReturnType()) == "unchecked") {
      toUnchecked(V);
    } else if (pointerKind(FD->getReturnType()) == "static") {
      if (!isStatic(V))
        return fail(SafeCRule::StaticOnly,
                    "a '_Static' result is a literal or the address of a global");
    } else if (int K = poolParamOf(FD, -1); K >= 0) {
      // H3: a block of the pool of parameter 'p' leaves as one, which the
      // caller places in the pool it passed.
      std::string P = FD->getParamDecl(K)->getNameAsString();
      // Null and static data share a node: the slot may hold only null
      // (a literal or a global is in no pool the caller may store it in).
      auto OnlyNull = [&] {
        auto L = V.getDefiningOp<cir::LoadOp>();
        if (!L)
          return false;
        for (mlir::Operation *U : L.getAddr().getUsers())
          if (auto St = mlir::dyn_cast<cir::StoreOp>(U);
              St && St.getAddr() == L.getAddr()) {
            Val *SV = val(St.getValue());
            if (!SV || (SV->K != Val::Null && SV->K != Val::Pointer))
              return false;
            if (SV->K == Val::Pointer && node(SV->Of) && node(SV->Of)->K == Node::Static)
              return false;
          }
        return true;
      };
      bool Ok = X->K == Val::Null;
      if (!Ok && X->K == Val::Pointer) {
        const Node *N = node(X->Of);
        int Root = poolRootOf(FD, -1);
        Ok = N && N->K == Node::Static
                 ? OnlyNull()
                 : inBlock(X->Of) && homeOf(V) == Home{Fn.getArgument(Root), {}};
        // An '_In_pool' field of the root block itself ('return f->cur'):
        // in the pool that block is in.
        if (!Ok && N &&
            poolBlockParam(FD, Root, [&](QualType T) { return R.poolStruct(T); }))
          Ok = inPoolFieldOfParam(X->Of, Root);
      }
      if (!Ok)
        return fail(SafeCRule::PoolLifetime,
                    "this function's result is '_In_pool_of(" + P +
                        ")', so "
                        "it returns null or a block of the pool " +
                        (poolBlockParam(FD, K, [&](QualType T) { return R.poolStruct(T); })
                             ? "that '" + P + "' is in"
                             : "'" + P + "'") +
                        ", and this value is not known to be one");
    } else if (X->K != Val::Null && X->K != Val::Static) {
      // H3: a block of a pool this function is given as a pool leaves only
      // through a result '_In_pool_of' that pool.
      if (Home H = homeOf(V); H && H.Path.empty() && !H.Field && inBlock(X->Of))
        if (auto BA = mlir::dyn_cast<mlir::BlockArgument>(H.Root);
            BA && BA.getOwner()->getParentOp() == Fn.getOperation() &&
            BA.getArgNumber() < FD->getNumParams() &&
            namedPool(FD, BA.getArgNumber())) {
          std::string P = FD->getParamDecl(BA.getArgNumber())->getNameAsString();
          return fail(SafeCRule::PoolLifetime, "this returns a block of the pool '" + P +
                                                   "', which "
                                                   "dies with '" +
                                                   P + "'; declare the result '_In_pool_of(" + P +
                                                   ")' so callers know");
        }
      std::optional<Value> B = base(V, "returned");
      if (!B)
        return;
      if (!isStaticBase(B)) {
        Value Root = rootOf(*S, *B);
        if (FirstBorrow < 0 || Root != Fn.getArgument(FirstBorrow))
          return fail(SafeCRule::ReturnedBorrow,
                      "a borrow may only be returned from inside the first "
                      "parameter that is not '_Owned'; put the parameter it "
                      "borrows from first, or return an index into it; if "
                      "the caller frees it, annotate the result '_Owned'; if it "
                      "is a literal or a global, '_Static'");
      }
    }
    if (Failed())
      return;
  }
  for (auto &KV : Vars)
    if (lostElements(KV.first, "before the function returns"))
      return;
  // Struct variables end here: their owning fields hold nothing. An
  // '_Empties' parameter is left that way too.
  for (auto &KV : Vars) {
    const Var &X = KV.second;
    if (!X.VD && !X.Unnamed)
      continue;
    const bool Parm = isa_and_nonnull<ParmVarDecl>(X.VD);
    bool Empties = Parm && pointerKind(X.VD->getType()) == "empties";
    if (X.Pointer ? !Empties : Parm)
      continue;
    if (!X.Pointer && !placeRecord(KV.first, {}))
      continue;
    if (!node(KV.first)) // not declared on this path
      continue;
    if (auto Full = fullField(KV.first, {}))
      return fail(SafeCRule::MayLeak, pathName(KV.first, *Full) +
                                          " may still own memory when the function "
                                          "returns; " +
                                          (X.Unnamed ? "give the struct a name, so that the field "
                                                       "can be freed"
                                           : Empties ? "an '_Empties' parameter is left empty"
                                                   : "free it, or pass the struct to a function "
                                                     "whose parameter is '_Empties'"));
  }
  leaks();
}

/// The struct type behind T (through arrays) holds an '_Atomic' or a lock.
bool FunctionCheck::syncType(mlir::Type T) const {
  while (auto AT = mlir::dyn_cast<cir::ArrayType>(T))
    T = AT.getElementType();
  const RecordDecl *RD = recordOf(T);
  return RD && safec::holdsSync(R.Ctx, R.Ctx.getCanonicalTagType(RD));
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
      // (A pointer made from an integer has no earlier pointer type to look at.)
      for (unsigned I = 0; I < 8; ++I)
        if (auto C = Q.getDefiningOp<cir::CastOp>(); C && isPtr(C.getSrc().getType()))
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
      return fail(SafeCRule::AtomicBypassed,
                  "this copies, assigns or clears whole a struct that holds an "
                  "'_Atomic' or a lock, which touches them without the atomic "
                  "operations or the lock; use its fields one by one");
  }
  // A guarded global is used where its address is used: by a call, once every
  // argument is evaluated ('fill(hits, (mutex_unlock(&lock), 4))'). A struct
  // passed by value is copied then too.
  for (Value O : Op->getOperands()) {
    if (auto L = O.getDefiningOp<cir::LoadOp>();
        L && mlir::isa<cir::CallOp>(Op) && recordOf(O.getType()))
      O = L.getAddr();
    if (const VarDecl *D = globalUnder(O)) {
      guardedUse(D);
      if (Failed())
        return;
    }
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
        return fail(SafeCRule::LockUnknown, lockName(D) +
                                                " is a lock: its address goes only to a function "
                                                "that takes or gives back a lock ('mutex_lock(&" +
                                                D->getNameAsString() + ")')");
    }
  if (auto A = mlir::dyn_cast<cir::AllocaOp>(Op))
    return alloca_(A);
  if (auto C = mlir::dyn_cast<cir::CastOp>(Op); C && !emptyMemberCast(Op))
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
        return fail(SafeCRule::NoOwnershipRule, "a constant pointer has no ownership rule");
      Vals[Res] = mk(Val::Null);
      return;
    }
    if (mlir::isa<cir::RecordType, cir::ArrayType>(Res.getType()) &&
        ownersIn(Res.getType()) && !constantOk(C.getValue(), Res.getType()))
      return fail(SafeCRule::NoOwnershipRule,
                  "this initializer puts a pointer in a field that is not "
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
    // Nothing here knows an opaque struct's fields, so only its address is
    // used, and nothing is freed or changed through a pointer to 'const'.
    const bool OpaqueConst = D && D->getType().isConstQualified() &&
                             D->getType()->isIncompleteType() &&
                             !D->getType()->isArrayType();
    if (D && !Vals[Res].Table && !R.isShareable(D->getType()) && R.mine(D) &&
        !OpaqueConst && ownersIn(pointee(Res.getType())) &&
        !(FileRules::unsafeVariable(D) && inUnsafe()))
      fail(SafeCRule::NoOwnershipRule,
           FileRules::unsafeVariable(D)
               ? "this global is '__unsafe' and holds pointers; use it only "
                 "inside '__unsafe'"
               : "this global holds pointers");
    return;
  }
  if (mlir::isa<cir::GetMemberOp, cir::PtrStrideOp, cir::GetElementOp>(Op) ||
      emptyMemberCast(Op)) {
    if (auto M = mlir::dyn_cast<cir::GetMemberOp>(Op)) {
      guardedMember(M);
      if (Failed())
        return;
    }
    Value Src = Op->getOperand(0), Res = Op->getResult(0);
    Val *V = val(Src);
    if (!V)
      return fail(SafeCRule::NoOwnershipRule, "this value has no ownership rule");
    if (V->K == Val::ViewAt) {
      Value Of = V->Of;
      auto M = mlir::dyn_cast<cir::GetMemberOp>(Op);
      if (!M)
        return fail(SafeCRule::ViewUse, "a '_View' parameter points to one '_View'");
      for (const FieldDecl *F : viewPointers(viewIn(Of)))
        if (F == memberField(M)) {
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
      // The view's own storage, which is not what its pointer borrows: a
      // caller ends it with the view. (hunt 2026-12-23)
      setNode(Res, borrow(Value(), true));
      Vals[Res] = mk(Val::Address, Res);
      return;
    }
    if (V->K == Val::Local) {
      if (Vars.lookup(V->Of).Pointer)
        return fail(SafeCRule::NoOwnershipRule, "the address of a pointer variable has no rule");
      Value Of = V->Of;
      if (const RecordDecl *RD = Vars[Of].View)
        if (auto M = mlir::dyn_cast<cir::GetMemberOp>(Op))
          for (const FieldDecl *F : viewPointers(RD))
            if (F == memberField(M)) {
              Value K = viewField(Of, F);
              if (!K)
                return fail(SafeCRule::ViewUse, "this '_View' has no rule here");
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
    Home H = homeOf(Src); // (a part of a block is in its pool)
    // '&v->n' of a 'const' view parameter is the view's own storage too.
    // Its pointer field still leads to what the view borrows.
    auto M = mlir::dyn_cast<cir::GetMemberOp>(Op);
    const RecordDecl *In = M ? viewOf(pointee(Src.getType())) : nullptr;
    const bool InView = M && ofConstView(*B) &&
                        !(In && llvm::any_of(viewPointers(In), [&](const FieldDecl *F) {
                          return F == memberField(M);
                        }));
    setNode(Res, borrow(InView ? Value() : *B, Cap));
    markField(Res, Op);
    if (Node *N = edit(Res); N && N->K == Node::Borrow)
      N->H = H;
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
    auto T = nullTest(B.getCond(), Op);
    auto Edge = [&](bool Taken, mlir::Block *To, mlir::ValueRange Ops) {
      if (!T)
        return flow(To, Ops, *S);
      State E = *S;
      // Tested, and not null here. On the other branch it is null, so where
      // the two meet nothing is known: 'if (p) k++; memset(p, 0, 4);'.
      if (Taken != T->second) {
        // ('if (p)' tests p, not '*p'.)
        Value Of = Vars.count(T->first) ? (ownerOutVar(T->first) ? Value() : T->first)
                   : ownerOutValue(T->first)
                       ? T->first.getDefiningOp<cir::LoadOp>().getAddr()
                       : Value();
        if (auto It = Of ? E.N.find(Of) : E.N.end(); It != E.N.end())
          It->second.edit().Untested = false;
      }
      // A 'realloc' result that is tested: null, the old block is still there;
      // not null, it is gone.
      if (auto It = Vars.count(T->first) ? E.N.find(T->first) : E.N.end();
          It != E.N.end() && It->second->K == Node::Own && It->second->Grew) {
        Value Call = It->second->Grew;
        for (auto &KV : E.N) {
          if (KV.second->Grew != Call && KV.second->Awaits != Call)
            continue;
          Node &N = KV.second.edit();
          if (N.Grew == Call)
            N.Grew = Value();
          if (N.Awaits != Call || N.K != Node::Dead)
            continue;
          if (Taken != T->second) {
            N.Awaits = Value();
            N.Leaky = false;
          } else if (Vars.count(KV.first)) {
            const Maker *Before = N.Before;
            const bool Null = !N.Leaky;
            N = plain(Node::Own);
            N.Null = Null;
            N.Made = Before;
          }
        }
      }
      if (Taken == T->second) {
        if (Vars.count(T->first)) {
          if (auto It = E.N.find(T->first); It != E.N.end() && It->second->K == Node::Own)
            It->second.edit().Null = true;
        } else if (auto Pl = place(T->first)) {
          // 'if (!n->next)': on this branch the field holds nothing.
          E.F[Pl->first].edit().set(Pl->second, true);
        }
        // 'a[0] = malloc(n); if (!a[0]) return;': the one owner the array was
        // given is null here.
        // (Another field of the element says nothing about its owner.)
        const FieldDecl *Tested = fieldOf(T->first);
        Val *At = !Tested || isOwned(Tested->getType()) ? val(T->first) : nullptr;
        if (Value A = At && At->Of && node(At->Of) ? ownerArray(At->Of) : Value())
          if (auto It = E.Arrays.find(A); It != E.Arrays.end() && It->second == State::Once)
            E.Arrays.erase(It);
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
      return fail(SafeCRule::NoOwnershipRule, "this 'switch' has no ownership rule");
    for (mlir::Block *B : Sw->getSuccessors())
      flow(B, {}, *S);
    return;
  }
  if (auto C = mlir::dyn_cast<cir::CmpOp>(Op)) {
    Value L = C.getLhs(), Rh = C.getRhs();
    if (isPtr(L.getType())) {
      for (Value X : {L, Rh})
        if (!Failed() && !(val(X) && val(X)->K == Val::Raw) && !justStoredTo(X, Op))
          base(X, "compared");
    }
    return;
  }
  // Sema allowed it (whySafeAsmRefused): it computes integers from integers, or
  // with no instructions only looks at a pointer. Several results are a record.
  // In an '__unsafe' block it may use memory too, but not pointers that the
  // checks after the block rely on.
  if (auto A = mlir::dyn_cast<cir::InlineAsmOp>(Op);
      A && llvm::all_of(A->getResultTypes(),
                        [](mlir::Type T) {
                          auto R = mlir::dyn_cast<cir::RecordType>(T);
                          return mlir::isa<cir::IntType>(T) ||
                                 (R && llvm::all_of(R.getMembers(),
                                                    llvm::IsaPred<cir::IntType>));
                        }) &&
      (inUnsafe() || A.getAsmString().empty() ||
       llvm::none_of(A->getOperandTypes(), isPtr))) {
    for (auto [I, X] : llvm::enumerate(A->getOperands())) {
      if (A.isMemoryOperand(I) && !inUnsafe())
        return fail(SafeCRule::NoOwnershipRule,
                    "inline assembly that reads or writes memory has no "
                    "ownership rule");
      if (isPtr(X.getType()) && !A.getAsmString().empty() &&
          ownersIn(pointee(X.getType())))
        return fail(SafeCRule::NoOwnershipRule,
                    "inline assembly that is given memory which holds pointers "
                    "has no ownership rule; put it in a function annotated "
                    "'__unsafe'");
      if (!Failed() && isPtr(X.getType()) &&
          !(val(X) && val(X)->K == Val::Raw))
        base(X, "used");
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
        return fail(SafeCRule::NoOwnershipRule, "this value flows through '?:', which has no rule");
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
      return fail(SafeCRule::NoOwnershipRule, "this value flows through '?:', which has no rule");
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
          return fail(SafeCRule::ReadBeforeSet,
                      "'" + Vars[F].Name + "." + FD->getNameAsString() + "' may be unset here");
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
        const RecordDecl *RD = recordOf(T);
        return RD && R.isShareable(R.Ctx.getCanonicalTagType(RD));
      };
      if (N == "copy" && Op->getOperand(0).getType() == Op->getOperand(1).getType() &&
          Plain(pointee(A.getType()))) {
        if (!base(A, "copied"))
          return;
        continue;
      }
      if (ownersIn(pointee(A.getType())))
        return fail(SafeCRule::CopiesOwner,
                    "this copies bytes that hold owners; move them one by one");
      if (V && V->K == Val::Local && Vars.lookup(V->Of).Pointer)
        return fail(SafeCRule::NoOwnershipRule, "the address of a pointer variable has no rule");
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
        return fail(SafeCRule::NoOwnershipRule,
                    "an atomic pointer has no ownership rule; keep an index, or an "
                    "'_Atomic' number");
    for (mlir::Type T : Op->getResultTypes())
      if (isPtr(T))
        return fail(SafeCRule::NoOwnershipRule,
                    "an atomic pointer has no ownership rule; keep an index, or an "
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
    return fail(SafeCRule::NoOwnershipRule, "the operation '" + N + "' has no ownership rule");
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

/// Makes a member access for each pointer of the view at A, a struct of type RT.
bool FunctionCheck::nameViewPointers(mlir::OpBuilder &B, mlir::Location Loc, Value A,
                                     cir::RecordType RT, const RecordDecl *View) {
  for (const FieldDecl *F : viewPointers(View)) {
    unsigned I = F->getFieldIndex();
    if (!RT || I >= RT.getMembers().size() || !isPtr(RT.getMembers()[I])) {
      fail(SafeCRule::ViewUse, "the layout of this '_View' has no rule");
      return false;
    }
    auto M = cir::GetMemberOp::create(B, Loc, cir::PointerType::get(RT.getMembers()[I]),
                                      A, F->getName(), I);
    M->setAttr("safec.field", B.getI64IntegerAttr(I)); // read by memberField
  }
  return true;
}

std::optional<Rejected> FunctionCheck::run() {
  Locals = R.body(FD);
  StmtExprs = R.StmtExprs;
  // Name every pointer of every view, used or not.
  SmallVector<cir::AllocaOp, 4> Views;
  Fn.walk([&](cir::AllocaOp A) {
    if (viewOf(A.getAllocaType()))
      Views.push_back(A);
  });
  NamedViews = !Views.empty();
  if (Fn.getNumArguments() == FD->getNumParams())
    for (const ParmVarDecl *P : FD->parameters())
      if (R.changesView(P->getType())) {
        NamedViews = true;
        Value A = Fn.getArgument(P->getFunctionScopeIndex());
        auto RT = isPtr(A.getType())
                      ? mlir::dyn_cast<cir::RecordType>(pointee(A.getType()))
                      : cir::RecordType();
        mlir::OpBuilder B(Fn.getContext());
        B.setInsertionPointToStart(&Fn.getBody().front());
        if (!nameViewPointers(B, Fn.getLoc(), A, RT,
                              R.view(P->getType()->getPointeeType())))
          return Failure;
      }
  for (cir::AllocaOp A : Views) {
    auto RT = mlir::cast<cir::RecordType>(A.getAllocaType());
    mlir::OpBuilder B(A->getContext());
    B.setInsertionPointAfter(A);
    if (!nameViewPointers(B, A.getLoc(), A.getResult(), RT, viewOf(RT)))
      return Failure;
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
      fail(SafeCRule::LockNotHeld,
           "'" + FD->getNameAsString() +
               "' is called by no function of the "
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
      fail(SafeCRule::NoOwnershipRule, "this function's parameters have no ownership rule");
      return Failure;
    }
    Value A = Entry.getArgument(I);
    if (R.changesView(T)) {
      if (Fn.getNumArguments() != FD->getNumParams()) {
        fail(SafeCRule::NoOwnershipRule, "this function's parameters have no ownership rule");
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
        fail(SafeCRule::NoOwnershipRule, "this function's parameters have no ownership rule");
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
      St.N[A].edit().Made = declaredMaker(T);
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
      fail(SafeCRule::NoOwnershipRule, "this function is too tangled to check; split it");
      break;
    }
    block(Work.pop_back_val());
    // Not yet what every path into the block agrees on: a block that fails goes
    // no further, and is run again if what reaches it changes.
    Failure.reset();
    SplitAt = nullptr;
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
      fail(SafeCRule::NoOwnershipRule, "this function is too tangled to check; split it");
      break;
    }
  }
  return Failure;
}

//===----------------------------------------------------------------------===//
// Paths checked apart
//===----------------------------------------------------------------------===//

/// Give every edge into Join but the first a copy of all that can run after it,
/// so what follows is checked once per path. The function does the same as
/// before (safe-c-lean/SafeC/CoreSplit.lean, split_sound), so if the copy
/// passes, the function is safe. False if Join is in a loop, or if the function
/// would grow past Limit blocks.
bool splitPaths(cir::FuncOp Fn, mlir::Block *Join, unsigned Limit) {
  llvm::SetVector<mlir::Block *> After;
  After.insert(Join);
  for (unsigned I = 0; I != After.size(); ++I)
    for (mlir::Block *To : After[I]->getSuccessors()) {
      if (To == Join)
        return false;
      After.insert(To);
    }
  // A label's address or a jump table would still name the first copy.
  for (mlir::Block *B : After)
    for (mlir::Operation &Op : *B)
      if (Op.getNumRegions() || mlir::isa<cir::LabelOp, cir::IndirectBrOp>(Op))
        return false;
  SmallVector<std::pair<mlir::Operation *, unsigned>, 4> Edges;
  for (auto P = Join->pred_begin(), E = Join->pred_end(); P != E; ++P)
    Edges.push_back({(*P)->getTerminator(), P.getSuccessorIndex()});
  mlir::Region &Body = Fn.getBody();
  if (Edges.size() < 2 ||
      Body.getBlocks().size() + (Edges.size() - 1) * After.size() > Limit)
    return false;
  auto OnePath = [](mlir::Block *B, mlir::Operation *Br, unsigned Succ) {
    mlir::SuccessorOperands Args =
        mlir::cast<mlir::BranchOpInterface>(Br).getSuccessorOperands(Succ);
    for (unsigned I = B->getNumArguments(); I--;) {
      if (!Args[I])
        continue;
      B->getArgument(I).replaceAllUsesWith(Args[I]);
      B->eraseArgument(I);
      Args.erase(I);
    }
  };
  for (auto [Br, Succ] : Edges)
    if (!mlir::isa<mlir::BranchOpInterface>(Br))
      return false;
  for (auto [Br, Succ] : llvm::drop_begin(Edges)) {
    mlir::IRMapping Map;
    for (mlir::Block *B : After) {
      auto *Copy = new mlir::Block;
      for (mlir::BlockArgument A : B->getArguments())
        Map.map(A, Copy->addArgument(A.getType(), A.getLoc()));
      Body.push_back(Copy);
      Map.map(B, Copy);
    }
    // A use can come before its definition in this order: clone, then rename.
    SmallVector<mlir::Operation *, 32> Copies;
    for (mlir::Block *B : After)
      for (mlir::Operation &Op : *B) {
        mlir::Operation *C = Op.clone(Map);
        Map.lookup(B)->push_back(C);
        Copies.push_back(C);
      }
    for (mlir::Operation *C : Copies) {
      for (mlir::OpOperand &O : C->getOpOperands())
        O.set(Map.lookupOrDefault(O.get()));
      for (mlir::BlockOperand &B : C->getBlockOperands())
        B.set(Map.lookupOrDefault(B.get()));
    }
    Br->setSuccessor(Map.lookup(Join), Succ);
    OnePath(Map.lookup(Join), Br, Succ);
  }
  OnePath(Join, Edges.front().first, Edges.front().second);
  return true;
}

//===----------------------------------------------------------------------===//
// The whole file
//===----------------------------------------------------------------------===//

/// Check one function. If the only thing wrong is that a pointer means
/// different things on different paths, check the paths apart. An error that
/// this does not clear is reported as the first check worded it.
std::optional<Rejected> checkPaths(FileRules &R, cir::CIRGenerator &Gen,
                                   cir::FuncOp F, const FunctionDecl *Def,
                                   const RecordMap &Records) {
  std::optional<Rejected> First;
  const unsigned Limit = F.getBody().getBlocks().size() * 4 + 64;
  for (unsigned Splits = 0;; ++Splits) {
    FunctionCheck Check(R, Gen, F, Def, Records);
    std::optional<Rejected> Bad = Check.run();
    if (!Bad)
      return std::nullopt;
    if (!First)
      First = Bad;
    if (Splits == 8 || !Check.SplitAt || Check.NamedViews || !splitPaths(F, Check.SplitAt, Limit))
      return First;
  }
}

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
  if (Diags.hasFatalErrorOccurred())
    return;
  // ClangIR is not built from an AST with errors: even Safe C's own safety
  // errors (a bounds error) can leave nodes it asserts on. So an error from
  // Sema skips the check, and says so (issue 351: it was skipped silently, and
  // a file looked cleaner than it was). A bound or a null
  // pointer that is not proven is an error in an AST that is whole.
  if (unsigned N = Diags.getNumErrors() - CI.getSema().NumUnprovenErrors) {
    // (A note is dropped with the diagnostic before it, if that was.)
    Diags.setLastDiagnosticIgnored(false);
    Diags.Report(Diags.getCustomDiagID(
        DiagnosticsEngine::Note,
        "%0 %plural{1:error|:errors}0 above stopped the ownership check "
        "(double frees, use after free, leaks); fix %plural{1:it|:them}0 to "
        "see those errors"))
        << N;
    return;
  }
  FileRules R(CI.getSema(), CI.getHeaderSearchOpts().ResourceDir);
  R.BuiltInContract = [](StringRef N) { return libraryContract(N) != Lib::None; };
  // Every struct definition, and later each by the name of its CIR type. Not
  // by its own name: two functions can each define a different 'struct A',
  // and CIR calls the second "A.0".
  RecordMap Records;
  SmallVector<const RecordDecl *, 32> Defs;
  SmallVector<const FunctionDecl *, 32> Functions;
  // '__unsafe' functions: not checked, but each is run through the checks once
  // to see whether it needed them off.
  SmallVector<const FunctionDecl *, 32> UnsafeFunctions;
  // Functions a library's header defines (<arm_acle.h>'s __crc32d): believed.
  SmallVector<const FunctionDecl *, 32> Library;
  // Structs declared but defined nowhere in this file. One from a library
  // (glibc's 'struct _IO_FILE', which is FILE) holds the library's pointers;
  // one of the program's own may hold owners, defined in another file.
  SmallVector<const RecordDecl *, 8> Opaque;
  // Block-scope extern declarations: globals like the file-scope ones, but
  // not in a top-level declaration group.
  SmallVector<const VarDecl *, 4> LocalExterns;
  struct Collect : RecursiveASTVisitor<Collect> {
    SmallVectorImpl<const RecordDecl *> &Defs, &Opaque;
    SmallVectorImpl<const VarDecl *> &LocalExterns;
    Collect(SmallVectorImpl<const RecordDecl *> &D,
            SmallVectorImpl<const RecordDecl *> &O,
            SmallVectorImpl<const VarDecl *> &L)
        : Defs(D), Opaque(O), LocalExterns(L) {}
    bool VisitVarDecl(VarDecl *VD) {
      if (VD->isLocalVarDecl() && VD->hasExternalStorage())
        LocalExterns.push_back(VD);
      return true;
    }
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
  } C(Defs, Opaque, LocalExterns);
  C.TraverseDecl(Ctx.getTranslationUnitDecl());

  for (DeclGroupRef G : Groups)
    for (Decl *D : G) {
      if (!R.mine(D)) {
        if (auto *FD = dyn_cast<FunctionDecl>(D);
            FD && FD->isThisDeclarationADefinition())
          Library.push_back(FD);
        continue;
      }
      if (auto *FD = dyn_cast<FunctionDecl>(D)) {
        if (!FD->isImplicit())
          R.function(FD);
        if (FD->isThisDeclarationADefinition())
          (R.trusted(FD) ? UnsafeFunctions : Functions).push_back(FD);
      } else if (auto *VD = dyn_cast<VarDecl>(D)) {
        R.global(VD);
      }
    }
  for (const VarDecl *VD : LocalExterns)
    if (R.mine(VD))
      R.global(VD);
  for (const RecordDecl *RD : Defs)
    if (R.mine(RD))
      for (const FieldDecl *F : RD->fields())
        R.field(F);

  // Unoptimized, whatever the program is compiled with: lifetime markers merge
  // the paths that leave a block.
  CodeGenOptions Opts = CI.getCodeGenOpts();
  Opts.OptimizationLevel = 0;
  Opts.DisableLifetimeMarkers = true;
  // The declaration rules' errors above (a global two threads could race on)
  // leave the AST as it was and every table filled in, so they do not stop
  // the function checks. ClangIR stops at any error already reported, so it
  // gets an engine of its own that prints to the same place.
  std::optional<DiagnosticsEngine> Fresh;
  DiagnosticsEngine *GenDiags = &Diags;
  if (Diags.hasErrorOccurred()) {
    Fresh.emplace(Diags.getDiagnosticIDs(), Diags.getDiagnosticOptions(),
                  Diags.getClient(), /*ShouldOwnClient=*/false);
    Fresh->setSourceManager(&Diags.getSourceManager());
    ProcessWarningOptions(*Fresh, Diags.getDiagnosticOptions(),
                          CI.getVirtualFileSystem(), /*ReportDiags=*/false);
    GenDiags = &*Fresh;
  }
  cir::CIRGenerator Gen(*GenDiags, &CI.getVirtualFileSystem(), Opts);
  Gen.Initialize(Ctx);
  // An '__unsafe' function's body is only tried, to see whether it needs its
  // '__unsafe'. One that ClangIR cannot lower does.
  // A library function's body is not checked at all.
  Gen.allowMissingBodies(UnsafeFunctions);
  Gen.allowMissingBodies(Library);
  for (DeclGroupRef G : Groups)
    Gen.HandleTopLevelDecl(G);
  for (VarDecl *VD : Tentative)
    Gen.CompleteTentativeDefinition(VD);
  // Nothing calls an unused static function, but it is checked all the same.
  Gen.emitEvenIfUnused(Functions);
  Gen.emitEvenIfUnused(UnsafeFunctions);
  Gen.HandleTranslationUnit(Ctx);
  if ((Fresh ? *Fresh : Diags).hasErrorOccurred() || !Gen.getModule())
    return;
  for (const RecordDecl *RD : Defs)
    if (cir::RecordType T = Gen.getRecordType(RD))
      Records[T] = RD;
  // A library's undefined struct is known as the library's (no owners of the
  // program's in it); the program's own stays unknown, which counts as owners.
  for (const RecordDecl *RD : Opaque)
    if (!R.mine(RD))
      if (cir::RecordType T = Gen.getRecordType(RD))
        Records.try_emplace(T, RD);
  mlir::PassManager PM(&Gen.getMLIRContext());
  // A jump past a declaration leaves uses its slot does not dominate, which the
  // verifier rejects. Here such a variable is one that may be unset.
  PM.enableVerifier(false);
  PM.addPass(mlir::createCIRFlattenCFGPass());
  PM.addPass(mlir::createGotoSolverPass());
  if (mlir::failed(PM.run(Gen.getModule()))) {
    R.error(SourceLocation(), SafeCRule::NoOwnershipRule,
            "this file's ownership could not be checked");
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
  // '= {0}' fills a struct inside another with zeros, as a 'u8 *' then a
  // 'void *', or (newer ClangIR) straight as a 'void *'. (Zeros are null
  // owners, so nothing can be freed twice or used after it.)
  Gen.getModule().walk([](cir::MemSetOp Op) {
    auto C = Op.getVal().getDefiningOp<cir::ConstantOp>();
    auto Zero = C ? mlir::dyn_cast<cir::IntAttr>(C.getValue()) : cir::IntAttr();
    auto ToVoid = Op.getDst().getDefiningOp<cir::CastOp>();
    // A compound literal '(struct tm){0}' is zero-filled the same way, on its
    // own local.
    if (Zero && Zero.getValue().isZero() && ToVoid && ToVoid->hasOneUse() &&
        (ToVoid.getSrc().getDefiningOp<cir::GetMemberOp>() ||
         ToVoid.getSrc().getDefiningOp<cir::AllocaOp>())) {
      auto From = mlir::dyn_cast<cir::PointerType>(ToVoid.getSrc().getType());
      auto To = mlir::dyn_cast<cir::PointerType>(ToVoid.getType());
      if (From && To && mlir::isa<cir::RecordType>(From.getPointee()) &&
          mlir::isa<cir::VoidType>(To.getPointee())) {
        Op.erase();
        ToVoid.erase();
        return;
      }
    }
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
    if (std::optional<Rejected> Bad = checkPaths(R, Gen, F, Def, Records)) {
      SourceLocation L = sourceOf(Ctx, Bad->Loc, Def);
      for (mlir::Location A : Bad->Around)
        if (L.isInvalid())
          L = sourceOf(Ctx, A, Def);
      L = L.isValid() ? L : Def->getLocation();
      R.error(L, Bad->Rule, Bad->Message);
      for (const auto &[At, Text] : Bad->Notes) {
        SourceLocation NL = At ? sourceOf(Ctx, At, Def) : L;
        if (NL.isValid())
          R.note(NL, Text);
      }
    }
  }
  for (const FunctionDecl *FD : Functions)
    if (!Seen.contains(FD))
      R.error(FD->getLocation(), SafeCRule::NoOwnershipRule,
              "'" + FD->getNameAsString() + "' was not checked: it has no CIR");

  // A function's '__unsafe' turns its ownership checks off. One whose body
  // would pass them anyway gets a warning, so a function that only needed a cast
  // does not silently lose them for every later edit. The trials run after
  // every checked function, which may rely on an '__unsafe' callee. As for a
  // block's '__unsafe', an unproven error means no warning.
  if (CI.getSema().NumUnprovenErrors)
    Trials.clear();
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
    // A definition of a library function has to be '__unsafe' (SC0047).
    bool IsLibrary = Def->isExternC() && Def->getIdentifier() &&
                     (safec::isTrustedLibraryName(Def->getName()) ||
                      safec::compilerCalls(Def->getName()));
    if (!Clean || IsLibrary || FileRules::signatureNeedsUnsafe(Def) ||
        !R.noRuleIn(Def).empty() || R.ReliesOnUnsafe.contains(Def))
      continue;
    R.S.Diag(Def->getLocation(), diag::warn_safe_c_unneeded_unsafe_function)
        << Def;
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

std::unique_ptr<ASTConsumer>
cir::createSafeCOwnershipConsumer(CompilerInstance &CI) {
  return std::make_unique<Consumer>(CI);
}
