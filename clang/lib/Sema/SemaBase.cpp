#include "clang/Sema/SemaBase.h"
#include "SafeCState.h"
#include "SemaSafeCXX.h"
#include "clang/Basic/DiagnosticSema.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Sema/SafeCRules.h"
#include "clang/Sema/SafeCXXCode.h"
#include "clang/Sema/Sema.h"
#include "clang/Sema/SemaCUDA.h"

namespace clang {

SemaBase::SemaBase(Sema &S) : SemaRef(S) {}

ASTContext &SemaBase::getASTContext() const { return SemaRef.Context; }
DiagnosticsEngine &SemaBase::getDiagnostics() const { return SemaRef.Diags; }
const LangOptions &SemaBase::getLangOpts() const { return SemaRef.LangOpts; }
DeclContext *SemaBase::getCurContext() const { return SemaRef.CurContext; }

SemaBase::ImmediateDiagBuilder::~ImmediateDiagBuilder() {
  // If we aren't active, there is nothing to do.
  if (!isActive())
    return;

  // Otherwise, we need to emit the diagnostic. First clear the diagnostic
  // builder itself so it won't emit the diagnostic in its own destructor.
  //
  // This seems wasteful, in that as written the DiagnosticBuilder dtor will
  // do its own needless checks to see if the diagnostic needs to be
  // emitted. However, because we take care to ensure that the builder
  // objects never escape, a sufficiently smart compiler will be able to
  // eliminate that code.
  Clear();

  // Dispatch to Sema to emit the diagnostic.
  SemaRef.EmitDiagnostic(DiagID, *this);
}

PartialDiagnostic SemaBase::PDiag(unsigned DiagID) {
  return PartialDiagnostic(DiagID, SemaRef.Context.getDiagAllocator());
}

const SemaBase::SemaDiagnosticBuilder &
operator<<(const SemaBase::SemaDiagnosticBuilder &Diag,
           const PartialDiagnostic &PD) {
  if (Diag.ImmediateDiag)
    PD.Emit(*Diag.ImmediateDiag);
  else if (Diag.PartialDiagId)
    Diag.S.DeviceDeferredDiags[Diag.Fn][*Diag.PartialDiagId].second = PD;
  return Diag;
}

void SemaBase::SemaDiagnosticBuilder::AddFixItHint(
    const FixItHint &Hint) const {
  if (ImmediateDiag)
    ImmediateDiag->AddFixItHint(Hint);
  else if (PartialDiagId)
    S.DeviceDeferredDiags[Fn][*PartialDiagId].second.AddFixItHint(Hint);
}

llvm::DenseMap<CanonicalDeclPtr<const FunctionDecl>,
               std::vector<PartialDiagnosticAt>> &
SemaBase::SemaDiagnosticBuilder::getDeviceDeferredDiags() const {
  return S.DeviceDeferredDiags;
}

/// Under -fsafe-c, a safety warning is re-issued as an error with the same
/// text. The error is a custom diagnostic with no warning group, so no -Wno-*,
/// -Wno-error=* or diagnostic pragma can lower it. Safety warnings are the
/// nullability-safety groups, and the bounds-safety warnings that default to
/// error (Apple's "this is an error, but you may downgrade it" class).
/// System headers keep the original warning: they are not Safe C code.
static bool isSafeCSafetyDiag(DiagnosticIDs &IDs, unsigned DiagID);

void safeCMarkSafetyDiagsUnsilenceable(DiagnosticsEngine &Diags) {
  DiagnosticIDs &IDs = *Diags.getDiagnosticIDs();
  std::vector<diag::kind> All;
  DiagnosticIDs::getAllDiagnostics(diag::Flavor::WarningOrError, All);
  for (diag::kind ID : All)
    if (isSafeCSafetyDiag(IDs, ID)) {
      assert(!safeCDiagCode(IDs, ID).empty() &&
             "every Safe C error needs a code (SafeCErrors.def)");
      Diags.setUnsilenceable(ID);
    }
}

// Warnings, shared by Safe C and Safe C++, that name an operation certain to
// trap at run time under the modes' sanitizers, or certain to be undefined.
static bool isCertainUBWarning(unsigned DiagID, StringRef Group) {
  // Rust rejects a division by a constant zero and a shift by a constant too
  // large for the type (unconditional_panic, arithmetic_overflow); here they
  // would only trap when run.
  // A null pointer constant dereferenced: clang deletes the access rather
  // than trapping.
  // Converting a floating constant outside the integer type's range has no
  // sanitizer in these modes and gives an arbitrary value. Not the rest of
  // literal-conversion, which only drops a fraction.
  return Group == "division-by-zero" || Group == "shift-count-overflow" ||
         Group == "null-dereference" ||
         DiagID == diag::warn_impcast_literal_float_to_integer_out_of_range;
}

static bool isSafeCXXPromotedWarning(DiagnosticIDs &IDs, unsigned DiagID) {
  if (!IDs.isWarningOrExtension(DiagID))
    return false;
  StringRef Group = IDs.getWarningOptionForDiag(DiagID);
  // Locals start zeroed under -fsafe-cxx, but a read before the first write
  // is still a bug, and the same code built without the flag reads garbage.
  // Same definite-initialization rule as Safe C.
  // Falling off the end of a non-void function, or returning from a
  // [[noreturn]] one, is undefined: the optimizer treats it as unreachable.
  // A pointer the nullability analysis finds may be null where it must not
  // be (the driver turns the analysis on under -fsafe-cxx).
  return Group.starts_with("nullability-safety") || Group == "uninitialized" ||
         Group == "sometimes-uninitialized" ||
         Group == "conditional-uninitialized" ||
         Group == "uninitialized-const-reference" || Group == "return-type" ||
         Group == "invalid-noreturn" || isCertainUBWarning(DiagID, Group);
}

void safeCXXMarkPromotedWarningsUnsilenceable(DiagnosticsEngine &Diags) {
  DiagnosticIDs &IDs = *Diags.getDiagnosticIDs();
  std::vector<diag::kind> All;
  DiagnosticIDs::getAllDiagnostics(diag::Flavor::WarningOrError, All);
  for (diag::kind ID : All)
    if (isSafeCXXPromotedWarning(IDs, ID)) {
      assert(!safeCXXDiagCode(IDs, ID).empty() &&
             "every Safe C++ error needs a code (SafeCXXErrors.def)");
      Diags.setUnsilenceable(ID);
    }
}

static bool isSafeCSafetyDiag(DiagnosticIDs &IDs, unsigned DiagID) {
  // A result that says whether it worked is used, or cast to (void): reading
  // what a failed call did not set is a memory error.
  if (DiagID == diag::warn_unused_result || DiagID == diag::warn_unused_return_type)
    return true;
  if (!IDs.isWarningOrExtension(DiagID))
    return false;
  StringRef Group = IDs.getWarningOptionForDiag(DiagID);
  if (isCertainUBWarning(DiagID, Group))
    return true;
  // A constant index outside an array would trap at run time; two
  // unsequenced writes to one object are undefined in C and no sanitizer
  // catches them. Not in Safe C++: C arrays are refused there, and since
  // C++17 the cases this warns on are only indeterminately sequenced.
  if (Group == "array-bounds" || Group == "unsequenced")
    return true;
  // Indexing a local that came from a single-element pointer traps unless the
  // index is 0: say so at compile time rather than at the trap.
  // Reading a variable that may not be initialized: Rust's definite
  // initialization rule, from clang's uninitialized-variables analysis.
  if (Group == "uninitialized" || Group == "sometimes-uninitialized" ||
      Group == "conditional-uninitialized" ||
      Group == "uninitialized-const-pointer")
    return true;
  // Falling off the end of a non-void function returns garbage the caller may
  // use as a pointer. Dropping const (a string literal is const under
  // -fsafe-c) would let code write memory that must not be written.
  // A noreturn function that returns runs off into whatever follows the
  // call, which the optimizer assumed unreachable.
  // free of a stack or global object corrupts the allocator.
  if (Group == "return-type" || Group == "invalid-noreturn" ||
      Group == "free-nonheap-object" ||
      Group == "incompatible-pointer-types-discards-qualifiers")
    return true;
  // A call through a pointer to a function of another type, or with another
  // contract, passes what the callee does not expect.
  if (Group == "incompatible-function-pointer-types")
    return true;
  // Variadic calls are checked only through their format string, so a format
  // the compiler cannot check, or one that does not match its arguments, is
  // an error; so is a call through a declaration without a prototype.
  if (Group == "format" || Group == "format-security" ||
      Group == "format-nonliteral" || Group == "format-insufficient-args" ||
      Group == "format-invalid-specifier" ||
      Group == "deprecated-non-prototype")
    return true;
  // M5: data reached without holding its lock, a lock released twice or held
  // at return, a function called without the lock it requires.
  if (llvm::is_contained({"thread-safety-analysis", "thread-safety-precise",
                          "thread-safety-reference", "thread-safety-pointer",
                          "thread-safety-reference-return"},
                         Group))
    return true;
  // Lifetime safety's findings (use after free or scope, dangling pointers,
  // broken lifetimebound/noescape/capture contracts); not its suggestions.
  if (llvm::is_contained(
          {"lifetime-safety-use-after-scope",
           "lifetime-safety-use-after-scope-moved",
           "lifetime-safety-use-after-free", "lifetime-safety-return-stack-addr",
           "lifetime-safety-return-stack-addr-moved",
           "lifetime-safety-dangling-field",
           "lifetime-safety-dangling-field-moved",
           "lifetime-safety-dangling-global",
           "lifetime-safety-dangling-global-moved",
           "lifetime-safety-lifetimebound-violation", "lifetime-safety-noescape",
           "lifetime-safety-capture-by-violation",
           "lifetime-safety-intra-tu-suggestions",
           "lifetime-safety-cross-tu-suggestions"},
          Group))
    return true;
  // Safe C's own rules (safe-c-unsafe is the -R report, not a rule).
  if (Group.starts_with("safe-c-") && Group != "safe-c-unsafe")
    return true;
  return Group.starts_with("nullability-safety") ||
         Group == "safe-c-void-cast" ||
         Group.starts_with(
             "bounds-safety-conversion-single-to-implicit-indexable") ||
         (Group.starts_with("bounds-safety") &&
          IDs.isDefaultMappingAsError(DiagID));
}

Sema::SemaDiagnosticBuilder SemaBase::Diag(SourceLocation Loc,
                                           unsigned DiagID) {
  if (getLangOpts().SafeCXX && isSafeCXXDiag(DiagID) &&
      !(Loc.isValid() && SemaRef.getSourceManager().isInSystemHeader(Loc)))
    ++SemaRef.NumSafeCSafetyErrors;
  if (getLangOpts().SafeCXX &&
      isSafeCXXPromotedWarning(*getDiagnostics().getDiagnosticIDs(), DiagID) &&
      !(Loc.isValid() && SemaRef.getSourceManager().isInSystemHeader(Loc))) {
    // Re-issued under a custom ID with no warning group, as Safe C does, so
    // no -Wno-* or pragma lowers it. An `__unsafe` function keeps the
    // warning: the programmer vouches for it, but the bug is still worth
    // seeing.
    const Decl *Ctx = SemaRef.safeC().AnalyzedBody;
    if (!Ctx)
      Ctx = dyn_cast<Decl>(SemaRef.CurContext);
    bool InUnsafe = SafeCXXIsUnsafeFunction(Ctx);
    DiagnosticIDs &IDs = *getDiagnostics().getDiagnosticIDs();
    std::string Code = InUnsafe ? "" : safeCXXDiagCode(IDs, DiagID);
    DiagID = IDs.getCustomDiagID(DiagnosticIDs::CustomDiagDesc(
        InUnsafe ? diag::Severity::Warning : diag::Severity::Error,
        IDs.getDescription(DiagID).str() +
            (Code.empty() ? "" : " [" + Code + "]"),
        InUnsafe ? DiagnosticIDs::CLASS_WARNING : DiagnosticIDs::CLASS_ERROR));
    if (!InUnsafe)
      ++SemaRef.NumSafeCSafetyErrors;
  }
  // A note attached to a Safe C error is not another error: counting it made
  // the count exceed the errors issued, or match them when another error was
  // not a safety one.
  if (getLangOpts().SafeC &&
      !getDiagnostics().getDiagnosticIDs()->isNote(DiagID)) {
    DiagnosticIDs &IDs = *getDiagnostics().getDiagnosticIDs();
    if (isSafeCSafetyDiag(IDs, DiagID) &&
        !(Loc.isValid() && SemaRef.getSourceManager().isInSystemHeader(Loc))) {
      // Inside __unsafe the programmer takes responsibility: issue nothing.
      // Elsewhere the error has no warning group, so nothing can lower it.
      bool InUnsafe =
          SemaRef.inSafeCUnsafeParse() || SemaRef.isInSafeCUnsafeRegion(Loc);
      DiagID = IDs.getCustomDiagID(DiagnosticIDs::CustomDiagDesc(
          InUnsafe ? diag::Severity::Ignored : diag::Severity::Error,
          IDs.getDescription(DiagID).str() + " [" + safeCDiagCode(IDs, DiagID) +
              "]",
          InUnsafe ? DiagnosticIDs::CLASS_WARNING
                   : DiagnosticIDs::CLASS_ERROR));
      if (!InUnsafe)
        ++SemaRef.NumSafeCSafetyErrors;
      else
        SemaRef.noteSafeCUnsafeRegionUsed(Loc);
    } else if (IDs.isDefaultMappingAsError(DiagID) &&
               DiagnosticIDs::getCategoryNameFromID(
                   DiagnosticIDs::getCategoryNumberForDiag(DiagID))
                   .starts_with("BoundsSafety")) {
      // Apple's bounds errors (a count that cannot fit its buffer) report a
      // bug in valid code; like Safe C's own errors they must not stop the
      // analyses that find the next bug.
      ++SemaRef.NumSafeCSafetyErrors;
    }
  }
  bool IsError =
      getDiagnostics().getDiagnosticIDs()->isDefaultMappingAsError(DiagID);
  bool ShouldDefer = getLangOpts().CUDA && getLangOpts().GPUDeferDiag &&
                     DiagnosticIDs::isDeferrable(DiagID) &&
                     (SemaRef.DeferDiags || !IsError);
  // Even without -fgpu-defer-diag, defer device-side errors inside an
  // implicit-H+D explicit instantiation so end-of-TU classification can
  // choose between surfacing them or emitting a trap body.
  if (!ShouldDefer && getLangOpts().CUDA && getLangOpts().CUDAIsDevice &&
      DiagnosticIDs::isDeferrable(DiagID) &&
      SemaCUDA::isImplicitHDExplicitInstantiation(
          SemaRef.getCurFunctionDecl(/*AllowLambda=*/true)))
    ShouldDefer = true;
  auto SetIsLastErrorImmediate = [&](bool Flag) {
    if (IsError)
      SemaRef.IsLastErrorImmediate = Flag;
  };
  if (!ShouldDefer) {
    SetIsLastErrorImmediate(true);
    return SemaDiagnosticBuilder(SemaDiagnosticBuilder::K_Immediate, Loc,
                                 DiagID, SemaRef.getCurFunctionDecl(), SemaRef);
  }

  SemaDiagnosticBuilder DB = getLangOpts().CUDAIsDevice
                                 ? SemaRef.CUDA().DiagIfDeviceCode(Loc, DiagID)
                                 : SemaRef.CUDA().DiagIfHostCode(Loc, DiagID);
  SetIsLastErrorImmediate(DB.isImmediate());
  return DB;
}

Sema::SemaDiagnosticBuilder SemaBase::Diag(SourceLocation Loc,
                                           const PartialDiagnostic &PD) {
  return Diag(Loc, PD.getDiagID()) << PD;
}

SemaBase::SemaDiagnosticBuilder SemaBase::DiagCompat(SourceLocation Loc,
                                                     unsigned CompatDiagId) {
  return Diag(Loc, DiagnosticIDs::getCompatDiagId(getLangOpts(), CompatDiagId));
}
} // namespace clang
