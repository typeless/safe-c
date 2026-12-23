//===- NullabilitySafety.h - Nullability safety analysis --------*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// This file defines APIs for invoking flow-sensitive nullability analysis
// that detects dereferences of nullable pointers.
//
//===----------------------------------------------------------------------===//

#ifndef LLVM_CLANG_ANALYSIS_ANALYSES_NULLABILITYSAFETY_H
#define LLVM_CLANG_ANALYSIS_ANALYSES_NULLABILITYSAFETY_H

#include "clang/AST/Type.h"
#include "clang/Basic/SourceLocation.h"
#include "clang/Basic/Specifiers.h"
#include "llvm/ADT/STLFunctionalExtras.h"
#include "llvm/ADT/SmallPtrSet.h"

namespace clang {

class AnalysisDeclContext;
class CallExpr;
class Decl;
class Expr;
class FieldDecl;
class FunctionDecl;
class LangOptions;
class ParmVarDecl;
class TranslationUnitDecl;
class VarDecl;

enum class NullabilityEvidence { Nonnull, Nullable, MaybeNull, Unknown };

/// Receives the diagnostics and evidence produced by
/// runNullabilitySafetyAnalysis. Only handleNullableDereference is required;
/// the rest default to no-ops. Evidence feeds the NullabilitySafety SSAF
/// summary extractor.
class NullabilitySafetyHandler {
public:
  virtual ~NullabilitySafetyHandler();
  /// A pointer that may be null is dereferenced (*p, p->f, p[i], or a smart
  /// pointer's operator* / operator->).
  virtual void handleNullableDereference(const Expr *DerefExpr,
                                         QualType PtrType) = 0;
  /// A pointer that may be null is used in arithmetic (p + i, p++, p += i).
  /// \p VD identifies which pointer is at fault; `a - b` reports both operands
  /// at the same location, so the type alone cannot tell them apart.
  virtual void handleNullableArithmetic(const Expr *ArithExpr, QualType PtrType,
                                        const VarDecl *VD) {}
  /// A function with a _Nonnull return type returns a value that may be null.
  virtual void handleNullableReturn(const Expr *ReturnExpr) {}
  /// A _Nonnull variable is initialized or assigned a value that may be null.
  virtual void handleNullableAssignment(const Expr *AssignExpr,
                                        const VarDecl *LHSVar) {}
  /// A _Nonnull field is assigned or aggregate-initialized with a value that
  /// may be null.
  virtual void handleNullableMemberAssignment(const Expr *AssignExpr,
                                              const FieldDecl *Member) {}
  /// A value that may be null is passed to a _Nonnull (or
  /// __attribute__((nonnull))) parameter.
  virtual void handleNullableArgument(const Expr *ArgExpr,
                                      const ParmVarDecl *Param) {}

  /// Like handleNullableArgument, for a call through a function pointer:
  /// there is no parameter declaration, only its position (0-based).
  virtual void handleNullableArgumentByIndex(const Expr *ArgExpr,
                                             unsigned ParamIndex) {}

  /// A possibly-null pointer stored into `*Base` (IsElement false) or
  /// `Base[i]` (IsElement true) whose type is nonnull.
  virtual void handleNullableSlotAssignment(const Expr *RHS, const Expr *Base,
                                            bool IsElement) {}

  /// `&Var` passed where the parameter's pointee is nonnull, while Var may be
  /// null: the callee reads `*param` as non-null.
  virtual void handleNullableAddressArgument(const Expr *ArgExpr,
                                             const VarDecl *Var) {}

  /// A _Nonnull smart pointer member of this object is null on every path
  /// to the end of a method (reset, released, or moved from).
  virtual void handleNullableMemberAtExit(SourceLocation Loc,
                                          const FieldDecl *Member) {}

  /// Evidence for annotation inference: a pointer member is assigned, a
  /// function returns a pointer, or a pointer argument is passed.
  virtual void handleMemberAssignEvidence(const Expr *AssignExpr,
                                          const FieldDecl *Member,
                                          NullabilityEvidence Kind) {}
  virtual void handleReturnEvidence(const Expr *RetExpr,
                                    const FunctionDecl *Func,
                                    NullabilityEvidence Kind) {}
  virtual void handleParameterEvidence(const Expr *ArgExpr,
                                       const ParmVarDecl *Param,
                                       const FunctionDecl *Func,
                                       NullabilityEvidence Kind) {}

  /// Called after the fixpoint when every return in the function yields a
  /// provably non-null value (&x, this, new, a narrowed variable, ...), so
  /// callers can treat the result as implicitly _Nonnull.
  virtual void handleAllReturnsNonnull(const FunctionDecl *Func) {}

  /// Func's body shows that it never returns.
  virtual void handleNeverReturns(const FunctionDecl *Func) {}

  /// Called before and after the callbacks for each function that
  /// runNullabilitySafetyOnTU analyzes.
  virtual void startFunction(const Decl *Def) {}
  virtual void finishFunction(const Decl *Def) {}
};

/// Facts about other functions, consulted while analyzing one function.
class NullabilitySafetySummaries {
public:
  virtual ~NullabilitySafetySummaries();
  /// Whether every return of \p Func is known to be non-null. Used to narrow
  /// the result of a call to \p Func.
  virtual bool isKnownAllReturnsNonnull(const FunctionDecl *Func) const = 0;

  /// Whether Func, which was analyzed, never returns.
  virtual bool isKnownNeverReturns(const FunctionDecl *Func) const = 0;
  /// Whether the body of \p Def (a definition) tests its parameter \p Index
  /// against null. The default computes it each time; a TU driver caches it.
  virtual bool definitionNullTestsParam(const FunctionDecl *Def,
                                        unsigned Index) const;
};

/// Whether the body of \p Def tests its parameter \p Index against null
/// (if (p), !p, p == NULL, p ? a : b, ...): the function accepts null there.
bool functionNullTestsParam(const FunctionDecl *Def, unsigned Index);

struct NullabilitySafetyOptions {
  /// How an unannotated (_Null_unspecified) pointer is treated.
  NullabilityKind DefaultNullability = NullabilityKind::Unspecified;
  /// Enables the built-in list of C library functions that return null on
  /// failure (malloc, fopen, ...).
  bool LibcNullableReturns = true;
  /// Enables the built-in list of C library and POSIX pointer parameters that
  /// must not be null (strlen, fclose, ...).
  bool LibcNonnullParams = true;
  /// -fsafe-c: also apply the rules that are sound but too strict for
  /// gradual adoption (e.g. out-parameters must declare a _Nullable pointee).
  bool SafeC = false;
  /// -fsafe-cxx: smart pointer members are Safe C++'s own check
  /// (SemaSafeCXX.cpp), which refuses emptying a non-null one where it
  /// happens, so the end-of-method report would repeat it.
  bool SafeCXX = false;
  /// Definitions whose body began inside a `#pragma clang assume_nonnull`
  /// region (recorded by Sema; the pragma state is gone by the time the TU is
  /// analyzed). May be null.
  const llvm::SmallPtrSetImpl<const Decl *> *AssumeNonnullDefs = nullptr;
  /// -fsafe-c: whether a location is inside an __unsafe region (recorded by
  /// Sema). Its casts can hide what an argument points to, so a call there is
  /// not read by the types of the arguments its _Writes names. May be null.
  llvm::function_ref<bool(SourceLocation)> InUnsafeRegion;

  static NullabilitySafetyOptions fromLangOptions(const LangOptions &LO);
};

/// Run the flow-sensitive nullability analysis over the CFG of the function
/// in \p AC, reporting through \p Handler. \p Summaries may be null.
void runNullabilitySafetyAnalysis(AnalysisDeclContext &AC,
                                  NullabilitySafetyHandler &Handler,
                                  const NullabilitySafetyOptions &Options,
                                  const NullabilitySafetySummaries *Summaries);

bool hasExplicitNullabilityAnnotations(const Decl *D);

/// Whether \p D is checked: every function when a default nullability is
/// set. Otherwise a function is checked when its own signature carries
/// nullability, when it was defined inside `#pragma clang assume_nonnull`
/// (see NullabilitySafetyOptions::AssumeNonnullDefs), or when its body
/// references a declaration or type that carries explicit nullability, so an
/// annotated API is checked in its unannotated callers.
bool isNullabilitySafetyOptedIn(const Decl *D,
                                const NullabilitySafetyOptions &Options);

/// Whether \p Ty is explicitly _Nonnull.
bool isNonnullType(QualType Ty);

/// Whether the nonnull default holds the callers of \p Callee to pass a
/// non-null pointer for its unannotated parameter \p Index: the default is
/// nonnull, \p Callee is not a lambda's call operator and neither it nor its
/// canonical declaration is in a system header, the parameter has no null
/// default argument, and the definition, if this TU has it, does not test the
/// parameter against null. \p Summaries may be null.
bool paramNonnullByDefault(const FunctionDecl *Callee, unsigned Index,
                           const NullabilitySafetyOptions &Options,
                           const NullabilitySafetySummaries *Summaries);

/// Whether the unannotated pointer type \p Ty of the return or field \p D
/// means _Nonnull: the default is nonnull, \p D is outside system headers and
/// is not a lambda's call operator. Locals carry no declared nullability.
bool unannotatedMeansNonnull(QualType Ty, const Decl *D,
                             const NullabilitySafetyOptions &Options);

/// Whether \p CE calls a C library function that returns null on failure or
/// not-found (malloc, fopen, getenv, strchr, ...) and \p Options holds such
/// results nullable, whatever their declarations say.
bool libcReturnsNullable(const CallExpr *CE,
                         const NullabilitySafetyOptions &Options);

const Decl *getNullabilitySafetyDefinition(const Decl *D);

/// Analyze every opted-in function definition in \p TU that \p Filter
/// accepts, callees before callers, so a caller sees which callees return
/// non-null on every path. No inference happens inside recursive cycles.
void runNullabilitySafetyOnTU(TranslationUnitDecl *TU,
                              NullabilitySafetyHandler &Handler,
                              const NullabilitySafetyOptions &Options,
                              llvm::function_ref<bool(const Decl *)> Filter,
                              bool SkipSystemHeaders = false);

/// Whether \p TU starts from a precompiled header (or module) that declares
/// nothing outside system headers. A check that ignores library code can then
/// walk only this file's own declarations; walking all of them would read the
/// whole library back from disk. Building a precompiled header runs none of the
/// end-of-file checks, so one with user code in it must still be walked.
bool isPrecompiledPartLibraryOnly(const TranslationUnitDecl *TU);

} // namespace clang

#endif // LLVM_CLANG_ANALYSIS_ANALYSES_NULLABILITYSAFETY_H
