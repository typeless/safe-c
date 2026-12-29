//===- SafeCTypes.h - what a Safe C type promises ---------------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
#ifndef LLVM_CLANG_AST_SAFECTYPES_H
#define LLVM_CLANG_AST_SAFECTYPES_H

#include "clang/AST/Type.h"
#include "llvm/ADT/SmallVector.h"
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace clang {

/// No object holds more bytes: the bounds proofs' premise for each count, and
/// what the size of a variable length array is tested against. No 64-bit
/// processor gives a program more address space.
constexpr uint64_t SafeCLargestObjectBytes = uint64_t(1) << 56;
class ASTContext;
class CallExpr;
class Decl;
class Expr;
class FieldDecl;
class FunctionDecl;
class FunctionProtoType;
class ParmVarDecl;
class ValueDecl;
class VarDecl;
namespace safec {

/// The mark written on a pointer, without its "safec_": "owned", "static",
/// "unchecked"... Empty if there is none.
llvm::StringRef pointerKind(QualType T);
/// The function that frees what an owner of type T points to, when that is not
/// 'free': "f" for '_Owned_by(f)', empty for a plain '_Owned'.
llvm::StringRef ownedBy(QualType T);
/// pointerKind, and for '_Owned_by(f)' the function too: two types promise the
/// same only if these are equal.
std::string pointerMark(QualType T);

/// A variable any thread can change, with nothing to order the changes: a
/// data race waiting to happen, as Rust's 'static mut' is. Not one that is
/// '_Atomic', guarded by a lock, a lock itself, one per thread, or const.
/// (Unless the declaration is '__unsafe', or whatever it is if IgnoreUnsafe.)
bool sharedGlobal(const VarDecl *VD, bool IgnoreUnsafe = false);

/// Reading the pointer in the lvalue E traps if it is null: a non-null field,
/// element or global may not have been set yet. Not in '__unsafe' code.
bool readIsNullChecked(const ASTContext &Ctx, const Expr *E);

/// Where F's initializer is in its struct's InitListExpr, which has no entry
/// for a bit-field with no name ('unsigned : 0;'), as getFieldIndex counts.
unsigned initIndex(const FieldDecl *F);

/// A global that names a CPU register ('register long sp asm("rsp");').
bool isRegisterVariable(const VarDecl *VD);

/// T (or its element type) is a struct or union holding an '_Atomic' or a
/// lock, at any depth: copying, assigning or clearing it whole touches those
/// without the atomic operations or the lock.
bool holdsSync(const ASTContext &Ctx, QualType T);
/// A struct (or array of them) with an '_Unchecked' pointer field: state a
/// library or an '__unsafe' function manages, which a copy would share.
bool holdsUnchecked(const ASTContext &Ctx, QualType T);

/// What a pointer type promises beyond its C type: its mark and its bounds.
std::string promise(const ASTContext &Ctx, QualType T);

/// A contract condition in the form the cross-file signature uses.
std::string conditionKey(const Expr *Cond);

/// Everything two files must agree on about a symbol they share.
/// With \p Opaque, a variable as a file that only declares its struct sees it.
std::string signature(const ValueDecl *VD, bool Opaque = false);

/// The structs an interface points to whose contents this file sees, as
/// name and contents.
std::vector<std::pair<std::string, std::string>>
pointedStructs(const ValueDecl *VD);

/// A named struct or union an interface reaches, by pointer or by value,
/// through function types and the fields of the ones this file defines.
struct ReachedTag {
  std::string Name;
  /// Its contents, as pointedStructs gives them; empty if Opaque.
  std::string Contents;
  /// This file sees only a declaration of it.
  bool Opaque;
  /// Declared in a system header, which is trusted.
  bool System;
};
std::vector<ReachedTag> reachedTags(const ValueDecl *VD);

/// E without parentheses, implicit casts and the opaque values bounds safety
/// wraps call arguments in.
const Expr *peel(const Expr *E);
/// What an argument is under every cast and every node bounds safety wraps
/// around it (promotions, checks, terminator conversions, the opaque values a
/// counted call evaluates once).
const Expr *peelBounds(const Expr *E);

/// A function whose bounds are proven at compile time (safec.h marks it
/// with 'annotate("safec_bounds_proven")'):
/// every access in its body is proven in bounds or is an error, and CodeGen
/// emits no run-time bounds check for a proven one (SemaSafeCCore.cpp in C,
/// SemaSafeCBounds.cpp in C++).
bool boundsProven(const Decl *D);

/// The local a place is reached from ('l' in 'l->head->next'), or null.
const VarDecl *rootVar(const Expr *E);

/// Two definitions of one struct (C23 lets a struct be defined again in
/// another scope): the same fields, each written the same way, with every
/// mark ('_Owned', '__counted_by', nullability) and bit-field width. Clang's
/// own compatibility check ignores the marks.
bool sameStructWritten(const RecordDecl *A, const RecordDecl *B);

enum class Lib {
  None,
  Frees,        // takes the owner in the first argument
  Owner,        // returns a new owner
  ZeroedOwner,  // the same, zero-filled
  Reads,        // accesses memory during the call only, returns no pointer
  InsideFirst,  // the same, and the result is null or inside the first argument
  InsideSecond, // the same, the second
  Callback,     // reads, and calls the function it is given during the call or,
                // when that takes no pointer, at any time
  EndOut,       // reads, and sets *arg 2 to null or inside the first argument
  OwnerOut,     // reads, and sets *arg 1 to a new owner, or null, or not at all
  Reallocs,     // takes the owner in the first argument, returns a new one
  Stops,        // never returns
  Static, // returns a pointer to storage that lives as long as the program
  UntilNextCall // returns a pointer into storage a later call may change
};

/// D itself is written by the library: it is in a system or legacy header, or
/// it is a types file's declaration the compiler marked. A mark a later
/// declaration inherited from an earlier one does not count, and clang's
/// implicit declaration of a builtin counts by where clang made it: a
/// header's, or the program's own line.
bool isWrittenByLibrary(const ASTContext &Ctx, const ValueDecl *D);

/// D is the C library's, not the program's: clang's implicit declaration of a
/// C library builtin, or a declaration written by the library
/// (isWrittenByLibrary).
bool isLibraryDeclaration(const ASTContext &Ctx, const ValueDecl *D);

/// FD is a library function: one of its declarations is the library's
/// (isLibraryDeclaration), whichever of them a call names. A rule that only
/// adds errors asks this; one that believes a library fact or grants an
/// exemption asks isWrittenByLibrary of one declaration: the one the call
/// names, or the first.
bool isLibraryFunction(const ASTContext &Ctx, const FunctionDecl *FD);

/// A C library name without its builtin or fortified spelling
/// ("__builtin___memcpy_chk" is memcpy).
llvm::StringRef libName(llvm::StringRef N);

/// D is a '_Thread_variable', a number or struct each thread has its own copy
/// of and code uses only by name, or, in a types file, a function that returns
/// the address of a number like that, as errno's does. No checked pointer
/// reaches it, so a '_Writes' does not list it and the prover keeps no fact
/// about it.
bool threadVariable(const ValueDecl *D);

/// What a C library function does with pointers (SafeCTypes.cpp has the
/// table); Lib::None for one Safe C has no rule for.
Lib libraryContract(llvm::StringRef N);

/// A C library function whose behavior some check relies on, so a program may
/// not replace it: the table above, and those the bounds proofs know results or
/// writes of (libcWrites and libraryPost in SemaSafeCBounds.cpp).
bool isTrustedLibraryName(llvm::StringRef N);

/// A C library function that checks or struct initializers call by symbol name.
bool compilerCalls(llvm::StringRef N);

/// A call to F returns memory the caller owns: F's result is '_Owned' in some
/// declaration (the program's, or a types file's), F is a C library function
/// the table says allocates, or a declaration names its free function
/// (GCC's 'malloc(dealloc, 1)', Clang's 'ownership_returns').
bool returnsOwner(const FunctionDecl *F);

/// What '__attribute__((callback(cb, user)))' pairs on F: the function pointer
/// parameter, the one 'void *' parameter handed to it, and the position of the
/// callback's parameter that receives it. Later: 'cb' is not '_Noescape', so F
/// may keep it and call it after F returns.
struct CallbackPair {
  unsigned Callback = 0, User = 0, Position = 0;
  bool Later = true;
};
/// F's pair, if F has a callback attribute of that shape (any other shape is
/// an error at the end of the translation unit).
std::optional<CallbackPair> callbackPair(const FunctionDecl *F);
/// The 'void *' parameter of a callback whose every use Sema checked pairs it
/// with one type, so turning it back into that type is no guess.
bool checkedCallbackUser(const ParmVarDecl *P);
inline constexpr llvm::StringLiteral CheckedCallbackUser = "safec_callback_user";

/// Whether \p A is '__unsafe' in C, [[clang::suppress("safe-c")]].
bool isUnsafeAttr(const Attr *A);

/// The type whose contract a call of FD is checked against: FD's first
/// declaration's, onto which every later declaration's contract is merged.
const FunctionProtoType *contractType(const FunctionDecl *FD);
/// The type whose contract CE is checked against: its direct callee's, or the
/// pointed-to function type's when that carries a contract; null otherwise.
const FunctionProtoType *contractType(const CallExpr *CE);

/// Whether E is one _Writes(...) of a contract.
bool isWritesAtom(const Expr *E);
/// Whether FPT's contract has a _Writes, and none that names anything.
bool writesNothing(const FunctionProtoType *FPT);
/// The elements 'a[lo ... hi]' of a contract: those of Array, as At writes it,
/// from the index Lo to the index Hi.
struct ElementRange {
  const ArraySubscriptExpr *At;
  const Expr *Array;
  const Expr *Lo, *Hi;
};
/// The range of elements E is, if it is one.
std::optional<ElementRange> elementRange(const Expr *E);
/// The field and the pointer parameter of a range written 'p->f[lo ... hi]' or
/// an element written 'p->f[i]': its array and the parameter it starts from.
/// Functions of one type share its contract, which names the parameters of one
/// of them, so a parameter counts by its position.
struct ParamField {
  const ParmVarDecl *Param;
  const FieldDecl *Field;
  bool operator==(const ParamField &O) const;
};
std::optional<ParamField> elementOfParam(const Expr *E);

/// One effect of a call: it may write what Pointer points to, with nothing but
/// zeros where Zeros says so. Pointer is the call's argument at the index
/// Argument, or a global or a globalObject its contract names. With Range, it
/// may write only those elements of a field of what Pointer points to.
struct CallEffect {
  const Expr *Pointer;
  std::optional<unsigned> Argument;
  bool Zeros;
  std::optional<ElementRange> Range = std::nullopt;
};
/// The effects of CE besides those on the callee's own state, as the _Writes of
/// FPT's contract say, null pointer constants left out: nullopt, any effect,
/// when there is no _Writes, or when one names something other than a
/// parameter, a global or a globalObject.
std::optional<llvm::SmallVector<CallEffect, 2>>
callEffects(const CallExpr *CE, const FunctionProtoType *FPT, ASTContext &Ctx);
/// A global variable, or a field inside it: Path from the variable's own field
/// to the innermost one, no field of a union.
struct GlobalObject {
  const VarDecl *Root;
  llvm::SmallVector<const FieldDecl *, 2> Path;
};
/// The object E is the address of, as '&count' or '&state.inner.n'.
std::optional<GlobalObject> globalObject(const Expr *E);
/// What a call writes through an argument written as \p AsWritten: the pointee
/// or element type, without 'const', or null when the argument is neither a
/// pointer nor an array. The address of a field inside a struct with an
/// _Invariant gives that struct, whose invariant the write must keep.
QualType writtenPointee(const Expr *AsWritten);

/// Whether any bytes are a valid \p T: no pointers (bytes would forge one) and
/// no _Bool (only 0 and 1 are valid, and code relies on it). An incomplete
/// struct or enum may be either. \p VoidIsPlain: treat void (unknown memory) as
/// plain.
bool isPlainData(const ASTContext &Ctx, QualType T, bool VoidIsPlain = false);

/// A store of type T may write a struct RD: T is or holds RD, or says
/// nothing of what it writes (void, incomplete).
bool mayHold(const ASTContext &Ctx, QualType T, const RecordDecl *RD);

/// Whether a write of a \p Written object may change a pointer place that is
/// a field of \p Parent, or, when \p Parent is null, one that may sit in any
/// object. Objects never partly overlap, so a write changes a place only when
/// the written object is the place or holds it, plain data writes no pointer,
/// and a void object or one of an incomplete struct may be anything (an
/// array of unknown size has complete elements).
bool mayWrite(const ASTContext &Ctx, QualType Written,
              const RecordDecl *Parent);

} // namespace safec
} // namespace clang

#endif
