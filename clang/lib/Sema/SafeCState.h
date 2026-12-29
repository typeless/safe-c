//===--- SafeCState.h - Safe C (-fsafe-c) per-TU state ----------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// State Safe C keeps for a translation unit. Sema holds it through a pointer,
// so Safe C can grow without editing Sema.h (which nearly every file in Clang
// includes, so each edit there rebuilds most of the compiler).
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_LIB_SEMA_SAFECSTATE_H
#define LLVM_CLANG_LIB_SEMA_SAFECSTATE_H

#include "clang/AST/Type.h"
#include "clang/Basic/SourceLocation.h"
#include "llvm/ADT/APSInt.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/STLFunctionalExtras.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/ADT/StringSet.h"

namespace clang {
class DiagnosticsEngine;
/// Makes the safety diagnostics errors -w and -Wno-* cannot turn off.
void safeCMarkSafetyDiagsUnsilenceable(DiagnosticsEngine &Diags);
/// Safe C++: the warnings for certain undefined behavior, made errors the same
/// way.
void safeCXXMarkPromotedWarningsUnsilenceable(DiagnosticsEngine &Diags);

class ASTContext;
class CallExpr;
class Expr;
class ParmVarDecl;

/// The Safe C kind of a pointer type (from its [[clang::annotate_type]]
/// sugar): "owned", "static", "unchecked"..., or "" for a plain borrow. Arrays
/// give their elements' kind.
llvm::StringRef safeCPointerKind(QualType T);
class Decl;
class Sema;
class Stmt;

/// Sema for __builtin_safec_take(lvalue): moves an owned pointer out of a
/// field or global, leaving null (and a zero count). Returns true on error.
bool checkSafeCTakeBuiltin(Sema &S, CallExpr *TheCall);

/// A 'void *' parameter converted to \p To: true if it is kept for the end of
/// the translation unit, where it is allowed if its function is a checked
/// callback (SemaSafeCCallback.cpp).
bool deferSafeCCallbackCast(Sema &S, const Expr *Src, QualType To,
                            SourceLocation Loc);
/// The callback attributes, the callbacks their calls pair with a 'void *',
/// and the conversions deferSafeCCallbackCast kept (end of translation unit).
void checkSafeCCallbacks(Sema &S);
/// A 'void *' argument a checked callback receives: its type is checked at
/// the end of the translation unit instead of as bytes.
bool isSafeCCallbackUserArg(const CallExpr *Call, unsigned Arg);

/// Sema for __builtin_safec_terminated(p), the _Terminated contract atom: p
/// is a pointer to bytes. Returns true on error.
bool checkSafeCTerminatedBuiltin(Sema &S, CallExpr *TheCall);
/// Sema for __builtin_safec_writes(p, ...) and __builtin_safec_writes_zero(p,
/// ...), the _Writes and _WritesZero contract atoms: each p is a pointer.
/// Returns true on error.
bool checkSafeCWritesBuiltin(Sema &S, CallExpr *TheCall);
/// Sema for __builtin_safec_range(lo, hi), the index 'lo ... hi' of a contract:
/// both are integers. Returns true on error.
bool checkSafeCRangeBuiltin(Sema &S, CallExpr *TheCall);

/// A library function with no safe use: an error that says what to use.
class FunctionDecl;
bool checkSafeCUnsafeFunction(Sema &S, const FunctionDecl *F, SourceLocation Loc,
                              llvm::ArrayRef<Expr *> Args);

/// A types file's copy of a struct of a library or of the program ('struct pkt
/// { uint8_t *__counted_by(size) data; int size; };' after the definition):
/// when it differs only in annotations, and not in a field's size, those
/// annotations go on the first definition and true is returned. The types
/// file's may come first: the program's definition is then checked against it.
class RecordDecl;
bool mergeSafeCTypesRecord(Sema &S, RecordDecl *Prev, RecordDecl *New);

/// New redeclares Old, a static function a types file declared first: a
/// parameter or result New writes with no annotation takes Old's. Returns
/// whether New's type changed.
bool takeSafeCTypesDeclaration(Sema &S, FunctionDecl *New,
                               const FunctionDecl *Old);

/// What a function pointer promises must be what the function promises.
void checkSafeCFunctionConversion(Sema &S, QualType Dst, const Expr *Src);
/// The fields of a struct or union.
void checkSafeCPointerStorage(Sema &S, Decl *D);
/// An annotation on a pointer ('_Owned', '_Static', ...) that nothing would
/// read: it is not on a pointer, or the pointer already has one.
void checkSafeCTypeAnnotation(Sema &S, StringRef Name, QualType T,
                              SourceLocation Loc);

/// Every expression of a function body or a global's initializer.
void checkSafeCPointerKindsIn(Sema &S, Stmt *Body);
void checkSafeCPointerKindsIn(Sema &S, Decl *GlobalVar);

/// A member of a tagged union is read or written only where the
/// tag is known to name it (after `if (s->kind == V)`, in `case V:`, or after
/// `s->kind = V`).
void checkSafeCTaggedAccess(Sema &S, Decl *Fn, Stmt *Body);
/// Kinds of declarations and types without rules (end of translation unit).
void checkSafeCDeclarations(Sema &S);
/// Marks a types file's restatement of a library function as its contract,
/// when it is declared, so that every call after it reads the mark.
void markSafeCTypesDeclaration(Sema &S, FunctionDecl *FD);
/// A declaration in a types file that is neither safec.h nor a system header:
/// one of a function no header declared before it (neither the compiler's
/// implicit builtin nor safec.h's declaration counts) declares nothing.
bool isSafeCTypesFileDeclaration(Sema &S, SourceLocation Loc);
/// A location in the compiler's own safec.h, which the driver includes by
/// full path, so it is not a system header.
bool isSafeCResourceHeader(Sema &S, SourceLocation Loc);
/// A library function that is not the C library's and that no types file
/// restates: nothing says what it needs from its arguments.
bool isSafeCUndescribedLibrary(Sema &S, const FunctionDecl *FD);

/// FD is a C library function: a header of the C library declares it, or it
/// has the name of one the compiler knows.
bool isSafeCLibcFunction(Sema &S, const FunctionDecl *FD);

class ParsedAttr;
/// Safe C++: refuses a type attribute that has no rule (a calling convention,
/// an address space, a vector type, 'noderef'), wherever it is written, once
/// per place. True when it is refused.
bool refuseSafeCXXTypeAttrWithoutRule(Sema &S, const ParsedAttr &AL);

class SafeCState {
public:
  /// Where refuseSafeCXXTypeAttrWithoutRule already reported: one attribute is
  /// seen both as part of the declaration and as part of its type.
  llvm::DenseSet<unsigned> RefusedTypeAttrLocs;
  /// An `__unsafe` region (a statement or function carrying
  /// [[clang::suppress("safe-c")]]) and whether a safety diagnostic was
  /// suppressed in it; an unused one is reported at the end of the TU.
  struct Region {
    SourceRange Range;
    bool IsFunction = false;
    bool Used = false;
  };

  /// The function whose body the analysis-based warnings are being issued
  /// for. They run after its DeclContext is popped, so Safe C++ cannot tell
  /// from CurContext whether a warning came from an `__unsafe` function.
  const Decl *AnalyzedBody = nullptr;

  /// Error counts (all, Safe C safety errors) when each function body began.
  llvm::DenseMap<const Decl *, std::pair<unsigned, unsigned>> BodyErrorMarks;
  /// Functions whose own body had an error that is not a Safe C safety error
  /// (those leave the AST valid), or that Sema marked invalid. Their bodies
  /// are not flow-checked; every other function's is, whatever errors the
  /// rest of the file has.
  llvm::SmallPtrSet<const Decl *, 8> BodiesNotFlowChecked;
  /// Whether D's body gets the flow checks (nullable pointers, locks,
  /// lifetimes) although the file has an error elsewhere.
  bool flowChecked(const Sema &S, const Decl *D);

  /// Parameters the Safe C++ lifetime checker marked lifetimebound from their
  /// function's body (its inferred return contract). -Wdangling does not
  /// follow these: plain C++ sees no attribute there, and whether it saw one
  /// depended on whether the body was checked before the call.
  llvm::SmallPtrSet<const Decl *, 8> SafeCXXInferredLifetimeBound;
  /// Safe C++ refusals already reported, by location, rule and text: one
  /// written parameter pack is many parameters, and one template body many
  /// instantiations.
  llvm::StringSet<> SafeCXXRefused;
  /// The function whose body Safe C++ is checking, and the refusals (rule,
  /// text and fix) it has explained there: a repeat is reported without its
  /// reason and fix.
  const Decl *SafeCXXBody = nullptr;
  llvm::StringSet<> SafeCXXExplained;

  /// Calls already reported as having no safe use.
  llvm::SmallVector<SourceLocation, 4> UnsafeCalls;
  /// Regions being parsed: diagnostics raised now are inside them.
  unsigned Depth = 0;
  /// Every region seen, for diagnostics raised after parsing (end-of-function
  /// and end-of-TU analyses).
  llvm::SmallVector<Region, 4> Regions;
  /// Indices into Regions of the regions being parsed, innermost last.
  llvm::SmallVector<unsigned, 4> Open;
  /// Uses noted before their region was known (an attribute of a function
  /// marked '__unsafe', processed before the function's region exists);
  /// matched to regions when unused ones are reported.
  llvm::SmallVector<SourceLocation, 2> EarlyUses;

  /// A 'void *' parameter turned back into a typed pointer outside
  /// '__unsafe'. Allowed only if its function is a callback every use of
  /// which pairs it with that type (SemaSafeCCallback.cpp, end of the TU);
  /// otherwise the conversion's error is issued then.
  struct CallbackCast {
    const ParmVarDecl *Param;
    const Expr *Ref;
    QualType From, To;
    SourceLocation Loc;
    SourceRange Range;
  };
  llvm::SmallVector<CallbackCast, 2> CallbackCasts;

  /// Functions and global variables used in code Safe C checks, by their
  /// canonical declaration: a use outside system headers, or inside a function
  /// defined outside them. A contract or a '_Thread_variable' added after such
  /// a use is late, one added after a use in a system header's own code is not.
  llvm::DenseSet<const Decl *> CheckedUses;
};

class AnnotateAttr;
class ASTContext;
class FieldDecl;
class RecordDecl;
/// Shared by SemaSafeC.cpp and SemaSafeCTags.cpp.
namespace safec {
const AnnotateAttr *getSafeCAnnotation(const Decl *D, llvm::StringRef Name);
/// The tag field name of a tagged union, or "".
llvm::StringRef taggedByName(const RecordDecl *U);
llvm::StringRef taggedByName(QualType T);
/// The tag values of each member of tagged union \p U, as written in _When.
void whenValues(
    const ASTContext &Ctx, const RecordDecl *U,
    llvm::function_ref<void(const FieldDecl *, llvm::APSInt, SourceLocation)>
        Each);
/// A tag field: an integer field whose struct has a union tagged by it.
bool isTagField(const FieldDecl *F);
} // namespace safec

} // namespace clang

#endif // LLVM_CLANG_LIB_SEMA_SAFECSTATE_H
