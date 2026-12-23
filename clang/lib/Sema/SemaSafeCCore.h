//===--- SemaSafeCCore.h - Safe C core language -----------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// The core language the bounds prover reads (safe-c-notes/core-language.md):
// one flat address space, frame slots, registers, blocks ending in br, cond_br
// or ret. Every fact the prover may assume is an assume with its source, and
// every obligation is a check with its kind and the expression CodeGen keys
// the check on. The lowering from the Clang CFG is the one place that reads C
// syntax.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_LIB_SEMA_SEMASAFECCORE_H
#define LLVM_CLANG_LIB_SEMA_SEMASAFECCORE_H

#include "clang/AST/Type.h"
#include "llvm/ADT/APSInt.h"
#include "llvm/ADT/PointerUnion.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringRef.h"
#include <cstdint>
#include <optional>
#include <string>
#include <variant>
#include <vector>

namespace clang {
class AnalysisDeclContext;
class ASTContext;
class Decl;
class Expr;
class FunctionDecl;
class Sema;
class Stmt;
class ValueDecl;

namespace safec::core {

/// A register: holds the result of an instruction.
struct Reg {
  unsigned Id;
};

/// A register or an integer constant.
using Operand = std::variant<Reg, llvm::APSInt>;

/// Integer and pointer arithmetic, wrapping at the width of the type.
enum class Arith { Add, Sub, Mul, Div, Rem, Shl, Shr, And, Or, Xor };

/// A comparison of two values; 1 if it holds, else 0.
enum class Cmp { Lt, Le, Gt, Ge, Eq, Ne };

/// LHS Kind RHS, compared at Type.
struct Compare {
  Cmp Kind;
  QualType Type;
  Operand LHS, RHS;
};

/// [Pointer, Pointer + Size) lies inside Pointer's bounds (Size in bytes).
struct InBounds {
  Operand Pointer;
  Operand Size;
};

/// Pointer is null, or [Pointer, Pointer + Size) lies inside its bounds
/// (Lean's Cond.boundsOrNull).
struct InBoundsOrNull {
  Operand Pointer;
  Operand Size;
};

/// Size bytes fit between Pointer and its upper bound (Lean's Cond.room): what
/// a counted argument's run-time check says, so null has room for 0 bytes.
struct HasRoom {
  Operand Pointer;
  Operand Size;
};

/// Pointer is null, or not below its lower bound (Lean's Cond.notBelow).
struct NotBelow {
  Operand Pointer;
};

/// Some byte from Pointer up to its upper bound is 0: Pointer is a terminated
/// string of 1-byte elements (Lean's Cond.terminated).
struct Terminated {
  Operand Pointer;
};

/// Pointer is null, or LHS <= RHS (Lean's Cond.leOrNull): a count's range
/// that holds where its pointer is not null.
struct LeOrNull {
  Operand Pointer;
  Operand LHS, RHS;
};

/// Result Unless 0 holds, or Pointer is Terminated: what snprintf promises its
/// buffer unless its result is below 0 (Lt, Lean's Cond.terminatedOrNeg), and
/// what a postcondition 'return == 0 || _Terminated(p)' says (Eq, Lean's
/// Cond.terminatedOrZero).
struct TerminatedUnless {
  Operand Pointer;
  Cmp Unless;
  Operand Result;
};

/// P and Q point into no common object (Lean's Cond.apart).
struct Apart {
  Operand P, Q;
};

using Cond = std::variant<Compare, InBounds, InBoundsOrNull, HasRoom, NotBelow,
                          Terminated, LeOrNull, TerminatedUnless, Apart>;

/// The obligation a check stands for.
enum class CheckKind {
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
  Pre,
  Post,
  InvWrite,
  InvInit,
  LoopInv,
  Restrict,
};

/// Why an assume may be believed.
enum class AssumeSource {
  TypeRange,
  CountAnnotation,
  PreAtEntry,
  PostAfterCall,
  StructInvariant,
  LoopInvariant,
  LibraryFact,
  Unsafe,
  Single,
  StringLiteral,
  StringLength,
  ConstTable,
  ArraySize,
};

/// What a register, a slot or a global lowers.
using Source = llvm::PointerUnion<const Decl *, const Stmt *>;

/// r := global g: the address of a global variable, a function, or a string
/// or compound literal with static storage.
struct GlobalAddr {
  Reg Result;
  Source Of;
};

/// r := op(a, b).
struct Op {
  Reg Result;
  std::variant<Arith, Cmp> Kind;
  QualType Type;
  Operand LHS, RHS;
};

/// r := narrow(p, n): [p, p + n), an obligation that it lies inside p's
/// bounds; a null p gives null.
struct Narrow {
  Reg Result;
  Operand Pointer;
  Operand Size;
};

/// r := lower p or upper p: the address p's bounds start or end at; a null p
/// gives null.
enum class BoundOf { Lower, Upper };
struct Bound {
  Reg Result;
  BoundOf Which;
  Operand Pointer;
};

/// r := load τ a.
struct Load {
  Reg Result;
  QualType Type;
  Operand Address;
};

/// store τ a v, which writes within an object of type Within: the struct
/// whose member the store's lvalue names, else the lvalue's type; void in an
/// __unsafe region and where no lvalue is written.
struct Store {
  Store(QualType Type, Operand Address, Operand Value, QualType Within)
      : Type(Type), Address(std::move(Address)), Value(std::move(Value)),
        Within(Within) {}
  QualType Type;
  Operand Address;
  Operand Value;
  QualType Within;
};

/// r := slot s: the address of frame slot s.
struct SlotAddr {
  Reg Result;
  unsigned Slot;
};

/// r := havoc τ: a value the analysis may not know.
struct Havoc {
  Reg Result;
  QualType Type;
};

/// r := length p: the number of bytes before the terminator of the
/// null-terminated byte string p points to.
struct Length {
  Reg Result;
  Operand Pointer;
};

/// A function with a body in the translation unit, or one with none.
struct Direct {
  const FunctionDecl *Callee;
};

/// A function with no body, declared with the contract of the function
/// pointer type it is called through.
struct Indirect {
  QualType PointerType;
};

/// The function with no body and no contract that stands for a construct the
/// lowering does not classify: a statement, a parameter whose value has no
/// scalar objects to hold it, or null for a CFG element that is not a
/// statement (an implicit destructor, a scope end).
struct Unknown {
  Source Construct;
};

using Callee = std::variant<Direct, Indirect, Unknown>;

/// Whether checked code may hold errno's address: Safe C's ownership rules
/// refuse keeping it and passing it to a call, so errno is a region of its
/// own, and with them off Sema accepts `&errno` and `__error()`.
enum class ErrnoAddress { Refused, Accepted };

/// What a call writes besides the callee's own state: nothing, not even that
/// state (a forge, which only gives its pointer bounds), any memory, only errno
/// (a _Writes that names nothing), or only what the arguments its _Writes
/// names point to, as the types written there; the last two believed for Why.
struct WritesNothing {};
struct WritesAny {};
struct WritesErrno {
  ErrnoAddress Address;
  AssumeSource Why;
};
struct WritesArgs {
  llvm::SmallVector<QualType, 2> Types;
  AssumeSource Why;
  bool NamesGlobal = false;
};
/// The object at Address, or only if its address escapes. C runs the values of
/// an initializer list between the stores to the object, and the core runs them
/// first: a value that calls or writes may change what a store left there.
enum class ObjectWrite { Always, IfEscaped };
struct WritesObject {
  Operand Address;
  ObjectWrite When;
};
using CallWrites = std::variant<WritesAny, WritesNothing, WritesErrno,
                                WritesArgs, WritesObject>;

/// What a call stores through a pointer argument, and whether a store may go
/// through the address after the call returns: through any copy of it, only
/// through the result, or through none, where a pointer to const may still be
/// a copy (ReadOnly) or no copy is left (Dropped).
enum class ArgStores { None, Zeros, Any };
enum class ArgAddress { Kept, Returned, ReadOnly, Dropped };
struct ArgUse {
  ArgStores Stores = ArgStores::Any;
  ArgAddress Address = ArgAddress::Kept;
};

/// r := call f(args), each argument used as Uses says, or in any way where
/// Uses has no entry for it.
struct Call {
  Reg Result;
  Callee Target;
  llvm::SmallVector<Operand, 4> Args;
  CallWrites Writes = WritesAny{};
  llvm::SmallVector<ArgUse, 4> Uses = {};
};

/// The condition holds here, believed for Why.
struct Assume {
  Cond Fact;
  AssumeSource Why;
};

/// An obligation: the condition must hold here. Atom is the conjunct of a
/// contract it comes from, and Element the initializer whose value an atom
/// over 'field[]' is checked of (null where the list leaves it 0). A 'restrict'
/// check of the call E has the argument for the 'restrict' parameter as Atom
/// and the other one as Element. A _Post checked with no returned value has
/// Atom as E, and as Exit the return, or the body whose end is reached.
struct Check {
  Cond Fact;
  CheckKind Kind;
  const Expr *E;
  const Expr *Atom = nullptr;
  const Expr *Element = nullptr;
  const Stmt *Exit = nullptr;
};

using Instruction = std::variant<GlobalAddr, Op, Narrow, Bound, Load, Store,
                                 SlotAddr, Havoc, Length, Call, Assume, Check>;

struct Br {
  unsigned Target;
};

struct CondBr {
  Compare Condition;
  unsigned Then, Else;
};

/// Returns from the function; no value for a void function.
struct Ret {
  std::optional<Operand> Value;
};

using Terminator = std::variant<Br, CondBr, Ret>;

struct Block {
  std::vector<Instruction> Insts;
  Terminator Term;
};

/// A slot's size in bytes, known before the run.
struct FixedSize {
  uint64_t Bytes;
};

/// A slot's size in bytes, in a register when the declaration is reached (a
/// variable length array).
struct ComputedSize {
  Reg Bytes;
};

/// Storage C names: a local, a parameter, a compound literal, or the result
/// of '&&', '||' or '?:' that reaches the block where it joins.
struct Slot {
  Source Of;
  QualType Type;
  std::variant<FixedSize, ComputedSize> Size;
};

/// A register: the source it computes, and, when it is the address of a
/// field, the struct the field is a member of and whether an _Invariant of
/// that struct names the field.
struct RegInfo {
  Source Of;
  const RecordDecl *Parent = nullptr;
  bool Invariant = false;
};

/// A function or block body. Registers 0 to NumParams - 1 hold the arguments
/// at entry; Blocks[0] is the entry.
struct Function {
  const Decl *D;
  unsigned NumParams;
  std::vector<RegInfo> Regs;
  std::vector<Slot> Slots;
  std::vector<Block> Blocks;
};

/// What became of a check. An access is Unproven where its pointer has no
/// known bounds; else the end it may pass is named: below the lower end, past
/// the upper, or both. An equality names the inequality not proven the same
/// way: its left side may be below its right (LowerFails), or above it.
enum class Outcome { Proven, Unproven, LowerFails, UpperFails, BothFail };

/// A verdict on one obligation: its kind, the expression CodeGen keys it on,
/// what became of it, and Check's Atom and Element.
struct Verdict {
  CheckKind Kind;
  const Expr *E;
  Outcome How;
  const Expr *Atom = nullptr;
  const Expr *Element = nullptr;
  const Stmt *Exit = nullptr;
};

/// K is checked at compile time only: a contract's kind (_Pre, _Post, a
/// struct's _Invariant, a loop's), or what 'restrict' says of a call.
bool isContract(CheckKind K);

/// Whether some check in F is a contract's.
bool hasContractCheck(const Function &F);

/// K as the printer writes it.
llvm::StringRef name(CheckKind K);

/// St's source text where its macros expand, on one line.
std::string sourceText(const Stmt *St, const ASTContext &Ctx);

} // namespace safec::core

/// Whether D uses something whose declaration had an error: a value of a
/// struct, a pointer to one or an array of them, which has no layout, or an
/// expression that has no value because of the error. D cannot be lowered.
bool usesInvalidDecl(const Decl *D);

/// Lowers D's body to the core language; none when it has no CFG. Errno says
/// what a call that writes only errno may change.
std::optional<safec::core::Function>
lowerSafeCCore(Sema &S, const Decl *D, AnalysisDeclContext &AC,
               safec::core::ErrnoAddress Errno);

/// Writes F to OS in the form of safe-c-notes/core-language.md.
void printSafeCCore(const safec::core::Function &F, ASTContext &Ctx,
                    llvm::raw_ostream &OS);

/// One verdict per check in F, whose construct S places in __unsafe code or
/// not.
std::vector<safec::core::Verdict> proveSafeCCore(const safec::core::Function &F,
                                                 const Sema &S);
} // namespace clang

#endif
