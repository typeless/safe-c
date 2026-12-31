//===--- SemaSafeC.cpp - Safe C (-fsafe-c) regions and diagnostics -------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
//
// `__unsafe` region tracking, and Safe C diagnostics registered at run time.
// New Safe C errors go in the table below rather than in
// DiagnosticSemaKinds.td: editing the .td regenerates tables most of Sema
// includes, while this file is compiled on its own.
//
//===----------------------------------------------------------------------===//

#include "SafeCState.h"
#include "SemaSafeCReport.h"
#include "SemaSafeCXX.h"
#include "TreeTransform.h"
#include "SemaSafeCBounds.h"
#include "clang/AST/Attr.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecordLayout.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/SafeCTypes.h"
#include "clang/Analysis/Analyses/MemberAccessPath.h"
#include "clang/Analysis/CFG.h"
#include "clang/Basic/Builtins.h"
#include "clang/Basic/DiagnosticLex.h"
#include "clang/Basic/DiagnosticSema.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Basic/TargetInfo.h"
#include "clang/Lex/HeaderSearch.h"
#include "clang/Lex/HeaderSearchOptions.h"
#include "clang/Lex/Lexer.h"
#include "clang/Lex/MacroInfo.h"
#include "clang/Lex/Preprocessor.h"
#include "clang/Sema/SafeCRules.h"
#include "clang/Sema/Sema.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/Path.h"
#include <functional>

using namespace clang;
using namespace clang::safec;

SafeCState &Sema::safeC() {
  if (!SafeC)
    SafeC = std::make_unique<SafeCState>();
  return *SafeC;
}

bool Sema::inSafeCUnsafeParse() const { return SafeC && SafeC->Depth > 0; }

/// Whether \p Loc is inside \p R. The locations are compared as they are, macro
/// expansions included: by their place in the file, everything one macro expands
/// to is at one point, so an __unsafe block in it would cover all of it.
static bool regionHolds(const SourceManager &SM, SourceRange R,
                        SourceLocation Loc) {
  return !SM.isBeforeInTranslationUnit(Loc, R.getBegin()) &&
         !SM.isBeforeInTranslationUnit(R.getEnd(), Loc);
}

bool Sema::isInSafeCUnsafeRegion(SourceLocation Loc) const {
  if (Loc.isInvalid() || !SafeC || SafeC->Regions.empty())
    return false;
  return llvm::any_of(SafeC->Regions, [&](const SafeCState::Region &R) {
    return regionHolds(SourceMgr, R.Range, Loc);
  });
}

void Sema::beginSafeCUnsafeRegion(SourceLocation Begin, bool IsFunction) {
  SafeCState &St = safeC();
  ++St.Depth;
  St.Open.push_back(St.Regions.size());
  St.Regions.push_back({SourceRange(Begin, Begin), IsFunction});
}

void Sema::endSafeCUnsafeRegion(SourceLocation End) {
  SafeCState &St = safeC();
  if (St.Depth == 0 || St.Open.empty())
    return;
  --St.Depth;
  SafeCState::Region &R = St.Regions[St.Open.pop_back_val()];
  R.Range.setEnd(End.isValid() ? End : R.Range.getBegin());
}

void Sema::noteSafeCUnsafeRegionUsed(SourceLocation Loc) {
  SafeCState &St = safeC();
  if (!St.Open.empty()) {
    St.Regions[St.Open.back()].Used = true;
    return;
  }
  // Raised after parsing: the innermost closed region holding Loc is the
  // latest-starting one that contains it.
  SafeCState::Region *Best = nullptr;
  for (SafeCState::Region &R : St.Regions)
    if (regionHolds(SourceMgr, R.Range, Loc) &&
        (!Best || SourceMgr.isBeforeInTranslationUnit(Best->Range.getBegin(),
                                                      R.Range.getBegin())))
      Best = &R;
  if (Best)
    Best->Used = true;
  else
    St.EarlyUses.push_back(Loc);
}

void Sema::emitSafeCUnusedUnsafeWarnings() {
  // An __unsafe region in which nothing was suppressed lifts checks for no
  // reason. Only regions spelled directly in the user's code are reported: one
  // inside another macro may be needed at its other uses. After an error,
  // some diagnostics were never issued, so say nothing.
  if (!getLangOpts().SafeC || !SafeC || getDiagnostics().hasErrorOccurred())
    return;
  llvm::SmallVector<SourceLocation, 2> Early;
  std::swap(Early, SafeC->EarlyUses);
  for (SourceLocation L : Early)
    noteSafeCUnsafeRegionUsed(L);
  for (const SafeCState::Region &R : SafeC->Regions) {
    SourceLocation B = R.Range.getBegin();
    if (R.Used || B.isInvalid() || SourceMgr.isInSystemHeader(B) ||
        (R.IsFunction && SafeCOwnershipReportsUnusedUnsafe) ||
        (B.isMacroID() && SourceMgr.getImmediateMacroCallerLoc(B).isMacroID()))
      continue;
    Diag(B, diag::warn_safe_c_unused_unsafe) << R.IsFunction;
  }
}

namespace {
/// A Safe C diagnostic registered at run time. Errors are issued as errors no
/// flag or pragma can lower, ignored inside `__unsafe` unless InUnsafeToo.
/// Notes attach to the preceding error.
struct SafeCDiagInfo {
  const char *Key;
  std::optional<SafeCRule> Rule; // none for a note
  const char *Text;
  bool InUnsafeToo = false;
};

// New Safe C diagnostics go here. Say why the code is unsafe and what to
// write instead; never suggest __unsafe first.
const SafeCDiagInfo SafeCDiagTable[] = {
    {"take-not-pointer", SafeCRule::TakeOperand,
     "'_Take' needs a pointer, not %0"},
    {"take-operand", SafeCRule::TakeOperand,
     "'_Take' moves a pointer out of a field or global and leaves "
     "null behind, so it needs a pointer that can be assigned, such as "
     "'_Take(n->next)'"},
    {"take-count-expr", SafeCRule::CountChanged,
     "'_Take' of this field would lose its bounds: its count is an "
     "expression the result cannot carry; count it with one field of the "
     "same struct, as in '__counted_by(n)'"},
    {"take-nonnull", SafeCRule::MayBeNull,
     "'_Take' leaves null behind, so '%0' must be declared "
     "'_Nullable'"},
    {"no-bounds-checks-needs-unsafe", SafeCRule::TurnsOffChecks,
     "%0 is '_No_bounds_checks', which compiles it without run-time bounds "
     "checks; that is a promise only an audited function can make, so annotate "
     "it '__unsafe' too (and say in a comment why every access is in bounds)"},
    // The escapes on a declaration, not an expression: '__unsafe' marks code,
    // and these change what a symbol is or what the optimizer believes about it
    // wherever it is used, so no marking contains them.
    {"escape-always", SafeCRule::TurnsOffChecks,
     "%0 can switch off Safe C's checks wherever the declaration is used, so "
     "'__unsafe' does not allow it; %1"},
    {"register-variable", SafeCRule::TurnsOffChecks,
     "%0 is a CPU register, which compiled code uses for its own purposes, so "
     "a write to it can corrupt any function; annotate its declaration and each "
     "use of it '__unsafe'"},
    {"constructor-needs-unsafe", SafeCRule::RunsBeforeMain,
     "a '%0' function runs before or after 'main', in an order the linker "
     "picks, so it can run before the program's startup checks (that every "
     "struct the files pass between them has one definition); annotate it "
     "'__unsafe', or call it from 'main'"},
    {"outparam-local-type", std::nullopt,
     "the callee stores a pointer without bounds into %0, but a local "
     "pointer carries them by default; declare it as '%1;'"},
    {"tag-field-missing", SafeCRule::UnionDeclaration,
     "the union is tagged by '%0', but the struct has no field of that name; "
     "name the field that holds the tag, as in '_Tagged_by(kind)'"},
    {"tag-field-type", SafeCRule::UnionDeclaration,
     "the tag '%0' must be an integer or enum field, so its value can say "
     "which member is live"},
    {"when-missing", SafeCRule::UnionDeclaration,
     "member %0 of a tagged union does not say when it is live; add "
     "'_When(VALUE)' with the tag values for which it holds data"},
    {"when-duplicate", SafeCRule::UnionDeclaration,
     "tag value %0 is claimed by both %1 and %2; each value must name one "
     "live member"},
    {"switch-not-exhaustive", SafeCRule::UnionMember,
     "this switch on '%0' does not handle %1, a tag value of the union it "
     "describes; add 'case %1:' (or 'default:')"},
    {"union-member-unchecked", SafeCRule::UnionMember,
     "%select{reading|writing}0 %1 needs the tag '%2' known to be %3 here, "
     "or the union's bytes could be another member's; check it first (as in "
     "%select{'if (x.%2 == %3)' or 'case %3:'|'if (x.%2)'|'if (!x.%2)'}4)"
     "%select{|, or set it ('x.%2 = %3;') before writing}0"},
    {"tagged-member-address", SafeCRule::UnionMember,
     "a pointer to %0 would outlive a change of the tag '%1', after which "
     "these bytes may be another member's (one that holds pointers); use the "
     "member by name, or copy its value out ('x = s.%2;')"},
    {"wide-copy-unchecked", SafeCRule::UncheckedCall,
     "%0 can write past the end of its destination, which nothing checks; "
     "use the size-bounded form, as in 'wcslcat(dst, src, N)' with N the "
     "destination's length in wide characters"},
    {"union-member-untracked", SafeCRule::UnionMember,
     "%0 is reached through something whose tag cannot be followed here (an "
     "array element or a call result); take a pointer to the struct first "
     "('struct T *e = &a[i];') and check 'e''s tag before using 'e->...'"},
    {"union-member-unwritten", SafeCRule::UnionMember,
     "the tag '%1' now names %0, but %0 has not been written since the tag "
     "changed, so the union still holds another member's bytes; write %0 "
     "first"},
    {"union-init-mismatch", SafeCRule::UnionMember,
     "this initializer sets the tag to %0 but fills %1, which is not live "
     "for that tag; initialize the member the tag names"},
    {"sort-size", SafeCRule::LengthUnknown,
     "the element size must be the size of %0 (write it with 'sizeof'): with "
     "any other size the sort would mix or overrun its elements"},
    {"void-over-pointers", SafeCRule::PointerCast,
     "%0 holds pointers, and as a 'void *' kept here its bytes could be "
     "overwritten (memcpy, memset, read), forging them; keep the pointer's "
     "own type, use 'const void *' if it is only read, or pass it "
     "directly in the call that needs 'void *'"},
    {"realloc-pointers", SafeCRule::NotZeroed,
     "%0 holds pointers, and the memory 'realloc' adds is not zeroed, so its "
     "pointers would be garbage; 'calloc' the larger array and move the "
     "elements over ('_Take' each owned pointer)"},
    {"alloc-pointers", SafeCRule::NotZeroed,
     "the memory %0 returns is not zeroed, and %1 holds pointers, which would "
     "be garbage; use 'calloc' (or 'malloc', which Safe C zeroes)"},
    {"printf-star", SafeCRule::Terminator,
     "nothing checks that this buffer holds as many characters as '%%.*s' is "
     "told to print; print it with 'fwrite(p, 1, n, file)', or pass a "
     "terminated string ('__null_terminated')"},
    {"scanf-size", SafeCRule::FormatString,
     "this conversion can store %0 characters here, so the argument must be an "
     "array of at least that size; lower the width, or enlarge the array"},
    {"scanf-arg", SafeCRule::FormatString,
     "scanf stores a whole value here unchecked; pass '&variable' of exactly "
     "the conversion's type, with no cast, that cannot be null"},
    {"builtin-unchecked", SafeCRule::UncheckedCall,
     "%0 is a compiler builtin that accesses memory without any check; call "
     "the library function it stands for ('memcpy', 'strlcpy', 'snprintf', or "
     "'<stdatomic.h>' operations on an '_Atomic' object)"},
    {"free-handle", SafeCRule::WrongDeallocator,
     "a %0 is closed, not freed, and only its own library makes one; use "
     "'fclose', 'pclose' or 'closedir'"},
    {"fn-promise", SafeCRule::FunctionType,
     "%0 of this function has different ownership or bounds annotations than "
     "in %1, so a call through the pointer would not be checked the same way; "
     "write the function's annotations in the pointer's type"},
    {"fn-null-param", SafeCRule::FunctionType,
     "parameter %0 of this function can't be null, but %1 lets a caller pass "
     "null; declare the function's parameter '_Nullable' and test it, or drop "
     "'_Nullable' from the pointer's type"},
    {"fn-null-result", SafeCRule::FunctionType,
     "this function may return null, but %0 says its result is never null; "
     "declare the result '_Nullable' in the pointer's type"},
    {"lock-field", SafeCRule::LockUnknown,
     "a lock's fields are used only by its lock and unlock functions (annotated "
     "'__unsafe'); a write here races with every thread that takes the lock"},
    {"guard-not-shared", SafeCRule::Guarded,
     "%0 is guarded by a lock each thread has its own copy of, or that is not "
     "a "
     "global, so holding it doesn't keep other threads out; guard it with a "
     "global "
     "lock"},
    {"global-shared", SafeCRule::SharedMutable,
     "%0 can be changed by any thread, so two threads could race on it; "
     "declare it '_Thread_local' (one per thread, the same as now in a program "
     "with one thread), '_Atomic', '_Guarded_by(lock)', 'const' if it never "
     "changes, or annotate it '__unsafe' if one thread sets it before the others "
     "start"},
    {"fn-library-pointer", SafeCRule::UncheckedCall,
     "%0 is checked only when called by name; call it inside a function of "
     "your own and use that one's address"},
    {"block", SafeCRule::OutlivesReferent,
     "blocks are not checked: what one captures may be gone when it runs; use "
     "a function and pass it what it needs"},
    {"tag-address", SafeCRule::UnionMember,
     "%0 is a tag: changing it through a pointer would leave the union holding "
     "another member's bytes; assign it by name, together with the member"},
    {"address-of-wide-local", SafeCRule::LengthUnknown,
     "the address of %0 is passed where a pointer to one element is stored, "
     "so %0 must be one too; declare it '__single' (as in 'T *__single "
     "_Owned _Nullable x')"},
    {"library-unchecked", SafeCRule::UncheckedCall,
     "nothing says how much memory %0 accesses or keeps, so this call cannot "
     "be checked; use a checked function ('snprintf', 'fread', 'strtol'), or "
     "write one wrapper for it that checks its sizes, with the call itself in "
     "'__unsafe'"},
    {"library-types-note", std::nullopt,
     "no types file declares %1; to check its calls, add "
     "'~/.safe-c/types/%0' that does '#include_next <%0>' and declares %1 "
     "again with its sizes (docs: Library types)"},
    {"library-undescribed", SafeCRule::UncheckedCall,
     "nothing says how much memory %0 accesses or keeps through what this "
     "call passes it, so the call cannot be checked; describe %0's "
     "parameters in a types file (a header that starts with '#pragma clang "
     "safe_c types' and includes %0's header)"},
    {"library-undescribed-function", SafeCRule::UncheckedCall,
     "no types file describes %0, so nothing says what it needs from its "
     "arguments; describe %0 in a types file (a header that starts with "
     "'#pragma clang safe_c types', includes the header that declares %0, and "
     "declares %0 again)"},
    {"library-unchecked-ncmp", SafeCRule::UncheckedCall,
     "%0 is checked only with strings ('__null_terminated'), and this "
     "argument is a buffer; to compare a prefix of a buffer use 'memcmp', "
     "which checks the length against both buffers"},
    {"builtin-unchecked-name", SafeCRule::UncheckedCall,
     "'%0' is a compiler builtin that accesses memory without any check; use "
     "'<stdatomic.h>' operations on an '_Atomic' object"},
    {"tag-init-unknown", SafeCRule::UnionMember,
     "the tag %0 is known only at run time, so the member initialized beside "
     "it may be the wrong one; set them together in a branch for each value"},
    {"printf-n", SafeCRule::FormatString,
     "'%%n' stores through a pointer nothing checks; use the value 'printf' "
     "returns"},
    {"valist", SafeCRule::FormatString,
     "nothing checks these arguments against the format; write one function "
     "annotated 'format(printf, ...)' that passes its own format and '...' on "
     "once, between 'va_start' and 'va_end'"},
    {"tagged-pointers", SafeCRule::UnionDeclaration,
     "a tag is not checked for a union that holds pointers or a '_Bool'; use a "
     "struct with one field per member and leave the others null"},
    {"alloca", SafeCRule::LengthUnknown,
     "'alloca' is checked only with a constant size and in a function with no "
     "variable-length array; use a fixed-size array, or 'malloc' and 'free'"},
    {"out-arg", SafeCRule::UncheckedCall,
     "%0 writes through this pointer unchecked; pass '&variable' of a plain "
     "local variable and copy the value where it belongs after the call"},
    {"over-aligned", SafeCRule::Misaligned,
     "%0 needs more alignment than 'malloc' gives, so this pointer may be "
     "misaligned; use a type with at most 16-byte alignment"},
    {"alloc-align", SafeCRule::Misaligned,
     "this block may not be aligned for %0, which needs %1 bytes; pass that "
     "type's '_Alignof' as the alignment"},
    {"aligned-typedef", SafeCRule::Misaligned,
     "an 'aligned' type alias changes what a pointer to it promises without "
     "a cast Safe C can check; put '_Alignas' on the variable or field"},
    {"vla-type-name", SafeCRule::LengthUnknown,
     "a run-time array length in a cast or compound literal's type is not "
     "checked; give the length to a local variable-length array, or use a "
     "pointer to the element"},
    {"vla-type-write", SafeCRule::KindNotChecked,
     "a write or a jump in an expression that a run-time array length's type "
     "evaluates is not checked; do it in a statement before it",
     /*InUnsafeToo=*/true},
    {"offsetof-index", SafeCRule::LengthUnknown,
     "'offsetof' with an index known only at run time is not supported; use "
     "a constant index, or add the element's offset times its size"},
    {"vla-pointer", SafeCRule::LengthUnknown,
     "the length in this pointer's type (%0) is not checked against what it "
     "points to; use a pointer to the element with '__counted_by(n)'"},
    {"flex-bytes", SafeCRule::CountChanged,
     "%0 keeps the length of its own array, so writing its bytes can make the "
     "length wrong; assign its fields by name"},
    {"unsafe-function", SafeCRule::UncheckedCall, "'%0' %1; use %2"},
    {"order", SafeCRule::OrderOfEvaluation,
     "C does not say which side of this runs first, and one reads a pointer "
     "from memory that the other may change or free; do it in two statements"},
    {"count-group-base", SafeCRule::CountChanged,
     "a pointer and its count are set together, through a plain variable "
     "('p->n', 's.n'); make a pointer to the element first"},
    {"count-group-between", SafeCRule::CountChanged,
     "a pointer and its count are set together, with nothing between them; "
     "move this before or after them, or use '_Set'"},
    {"count-behind", SafeCRule::CountChanged,
     "a count behind a pointer can be changed through another name; pass the "
     "count by value and return the new one"},
    {"take-shared-count", SafeCRule::CountChanged,
     "the count of %0 is also the count of another pointer, which '_Take' "
     "would "
     "change; give each its own count"},
    {"main-count", SafeCRule::LengthUnknown,
     "the only count 'main' is given is 'argc'"},
    {"printf-format", SafeCRule::FormatString,
     "the format is a string literal, so that what it prints can be checked; "
     "write it in the call ('\"%%s\"' prints a string)"},
    {"scanf-plain", SafeCRule::FormatString,
     "scanf writes whatever the address is; pass '&' of a local variable that "
     "is not a count, or the name of a local array, or read a line with "
     "'fgets' and convert it ('strtol')"},
    {"terminator-step", SafeCRule::Terminator,
     "this may overwrite the terminator of a string; assign a character "
     "instead"},
    {"string-alias", SafeCRule::Terminator,
     "this buffer is checked for its terminator before the call, and %0 could "
     "change it after that; pass a string ('__null_terminated'), or a local "
     "array that no other argument can reach"},
    {"string-result", SafeCRule::Terminator,
     "the result is a string inside a buffer that can still be changed; search "
     "a string ('__null_terminated'), or use 'str_find' (text.h)"},
    {"printf-single", SafeCRule::Terminator,
     "'%%s' reads until a zero byte, and nothing says this pointer has one; "
     "declare it '__null_terminated' (a 'const char *' already is)"},
    {"format-pointer", SafeCRule::FormatString,
     "only a function can check its arguments against a format, and this is "
     "not one; call the function by name"},
    {"range-designator", SafeCRule::PartlyReplaced,
     "'[a ... b] = x' runs 'x' once and copies the result into every "
     "element, so an owner or a call there would be shared by all of them; "
     "use a constant, or set the elements in a loop"},
    {"vla-pointers", SafeCRule::NotZeroed,
     "a variable-length array is not zeroed, and %0 holds pointers, which "
     "would be garbage; use a fixed size, or 'calloc'"},
    {"atomic-pointer", SafeCRule::AtomicBypassed,
     "this pointer's bounds are not checked by an atomic operation; pass "
     "'&variable' or '&s.field', or store it in a '__single' pointer first"},
    {"returns-one-char", SafeCRule::LengthUnknown,
     "this returns a pointer into a buffer as a pointer to one %0, so the "
     "caller can neither read it as a string nor index past it; return the "
     "index instead, or give the result a size ('__counted_by')"},
    {"alloc-size-differs", SafeCRule::TrustedPromise,
     "an earlier declaration of %0 gives 'alloc_size' different sizes, and "
     "its callers took their bounds from it; give every declaration the "
     "same 'alloc_size'"},
    {"alloc-size-redecl", SafeCRule::TrustedPromise,
     "%0 is already defined, and its body was checked against the "
     "'alloc_size' written there; put 'alloc_size' on the definition"},
    {"types-file-differs", SafeCRule::TrustedPromise,
     "a types file restates %0 with other fields, types or layout than its "
     "definition, so none of its annotations is used; write each field as the "
     "definition does"},
    {"types-file-late", SafeCRule::TrustedPromise,
     "a types file restates '%0' after the program uses it; what was checked "
     "before here did not know what the types file says, so include it before "
     "the first use"},
    {"types-file-note-late", std::nullopt, "'%0' is used here"},
    {"types-file-marked", SafeCRule::TrustedPromise,
     "%0 is annotated where the program defines it; restate it with the same "
     "annotations, or keep them only in the types file"},
    {"types-file-note-marked", std::nullopt, "%0 is defined here"},
    {"types-file-alone", SafeCRule::TrustedPromise,
     "a types file adds contracts to a system or legacy header's "
     "declarations; no such header declares %0 before here"},
    {"static-undefined", SafeCRule::TrustedPromise,
     "%0 is 'static' and used, but this file does not define it: another "
     "file's function would be called instead, unchecked against this "
     "declaration; define it, or remove 'static'"},
    {"library-definition", SafeCRule::TrustedPromise,
     "%0 is declared by a system or legacy header or a types file, so it is "
     "not compiled as Safe C; declare a Safe C function in a Safe C header",
     /*InUnsafeToo=*/true},
    {"library-note-declared", std::nullopt, "declared here"},
    {"thread-variable-address", SafeCRule::OutlivesReferent,
     "%0 %select{is|gives the address of}1 a '_Thread_variable', used only by "
     "name: a call may change it without saying so, so no pointer to it is "
     "made"},
    {"thread-variable-place", SafeCRule::TrustedPromise,
     "'_Thread_variable' goes on a number or a struct, or on a function that "
     "returns a pointer to a number"},
    {"thread-variable-invariant", SafeCRule::TrustedPromise,
     "the '_Invariant' of %0 cannot be kept in a '_Thread_variable': nothing "
     "is known of its value between two uses"},
    {"thread-variable-own", SafeCRule::TrustedPromise,
     "'_Thread_variable' goes on a 'static _Thread_local' variable: %0 would "
     "be shared by threads, or another file could declare it without the mark "
     "and make a pointer to it"},
    {"thread-variable-first", SafeCRule::TrustedPromise,
     "the first declaration of %0 says '_Thread_variable', so that every use "
     "after it knows a call may change it"},
    {"types-file", SafeCRule::TrustedPromise,
     "%0 here is believed as the library's contract, and nothing checks it; "
     "put it in a types file, a header that starts with '#pragma clang "
     "safe_c types' (types.md)"},
    {"types-file-order", SafeCRule::TrustedPromise,
     "'%0' is parameter %1 here and parameter %2 in the library's own "
     "declaration of '%3', so this types file describes the wrong parameter"},
    {"compiler-function", SafeCRule::TrustedPromise,
     "the compiler calls %0 itself, and a bounds check may depend on what it "
     "does; use another name, or in a program with no C library define it "
     "'__unsafe'"},
    {"library-function", SafeCRule::TrustedPromise,
     "%0 is the C library's or the C++ runtime's, and code that calls it "
     "relies on what theirs does; use another name, or define it '__unsafe'"},
    {"system-header-function", SafeCRule::TrustedPromise,
     "%0 is declared in a system header ('%1'), and code that calls it relies "
     "on what the library's does; use another name, define it '__unsafe', or, "
     "if the header is your own, include it with '-I' and put '#pragma clang "
     "safe_c legacy' at its top until it is ported"},
    {"redeclared", SafeCRule::TrustedPromise,
     "%0 is a library function; include its header, whose declaration says "
     "what it accesses"},
    {"cast-incomplete", SafeCRule::PointerCast,
     "%0 is not complete here, so nothing says what the memory holds; move "
     "this after its definition"},
    {"init-override", SafeCRule::PartlyReplaced,
     "this replaces part of a value given whole earlier in the same braces, "
     "and the rest may depend on it; assign it after the declaration"},
    {"count-address", SafeCRule::CountChanged,
     "%0 is the count of another field, and a write through its address would "
     "not be checked; use a local variable and assign '%0' from it"},
    {"flex-cast", SafeCRule::LengthUnknown,
     "nothing says the memory behind this pointer has the array that %0 ends "
     "with, or its length; allocate a %0 and fill it field by field"},
    {"flex-no-count", SafeCRule::LengthUnknown,
     "this array has no length, so every access to its elements fails at run "
     "time; give it one with '__counted_by(<field>)' on the member or "
     "declaration"},
    {"flex-no-count-unsafe", SafeCRule::LengthUnknown,
     "this array has no length, so this access fails at run time, in "
     "'__unsafe' too; declare it with its length, or index "
     "'__unsafe_forge_bidi_indexable(T *, array, bytes)'"},
    {"flex-nested", SafeCRule::LengthUnknown,
     "%0 ends in an array whose length is a field, and inside another struct "
     "that length is not checked; keep a pointer to it"},
    {"nested-count", SafeCRule::CountChanged,
     "%0 holds the count of another field, so replacing it whole would change "
     "that count unseen; assign its fields one by one"},
    {"vla-param", SafeCRule::LengthUnknown,
     "a parameter whose row length is another parameter is not checked; pass "
     "one row at a time, or a flat array with '__counted_by(rows * cols)'"},
    {"vector-index", SafeCRule::LengthUnknown,
     "the lane index of a vector is not checked; use a constant, or store the "
     "vector into an array first"},
    {"restrict", SafeCRule::Restrict,
     "'restrict' promises that nothing else reaches this memory, and nothing "
     "checks it; leave it out"},
    {"atomic-member", SafeCRule::AtomicBypassed,
     "a field of an '_Atomic' struct is accessed without synchronization; load "
     "or store the whole struct"},
    {"annotation-place", SafeCRule::TrustedPromise,
     "'%0' does nothing here; it goes on %1"},
    {"owned-by-unknown", SafeCRule::TrustedPromise,
     "'_Owned_by(%0)' names a function that is not declared; declare '%0', or "
     "include its header"},
    {"annotation-two", SafeCRule::TrustedPromise,
     "this pointer is already '%0', so '%1' does nothing; keep one of them"},
    {"bounds-modes", SafeCRule::TrustedPromise,
     "%0 has two bounds annotations, '%1' and '%2', and only '%2' would be "
     "used; keep one of them"},
    {"library-call-unknown", SafeCRule::UncheckedCall,
     "'%0' may use memory the whole program shares, and nothing says that any "
     "thread may call it; declare it in a types file (types.md), or call it "
     "from a small function annotated '__unsafe'"},
    {"open-mode", SafeCRule::UncheckedCall,
     "'%0' may create the file here and reads the mode from an argument that "
     "is not passed; add it ('0600'), or '0' if the file is never created"},
    {"strerror-shared", SafeCRule::SharedMutable,
     "'strerror' may write its text into one buffer every thread shares, so "
     "two threads calling it race; use 'perror', or print 'errno' as a "
     "number"},
    {"unchecked-copy", SafeCRule::CopiesOwner,
     "%0 holds state its library or an '__unsafe' function manages (an "
     "'_Unchecked' or library-private pointer), so a copy would share it and "
     "both could free it; pass a pointer to the one you have"},
    {"promise-redecl", SafeCRule::TrustedPromise,
     "%0 gains a promise (noreturn, pure, const, malloc, nonnull, alignment, "
     "restrict) its earlier declaration does not make; calls checked before "
     "here did not rely on it; put it on the first declaration"},
    {"malloc-attr", SafeCRule::TrustedPromise,
     "'malloc' promises fresh memory and nothing checks it; use "
     "'alloc_size', whose body Safe C checks returns only fresh memory"},
    {"lock-annot-redecl", SafeCRule::LockUnknown,
     "%0 gains a lock annotation its earlier declaration does not have; a "
     "pointer to it taken before here would skip the lock; put the "
     "annotation on the first declaration"},
    {"macro-protected", SafeCRule::TurnsOffChecks,
     "%select{redefining|undefining}0 %1 changes what %select{the system "
     "header|Safe C}2 defined, and nothing checks the new meaning; use a name "
     "of your own"},
    {"packed-member-addr", SafeCRule::Misaligned,
     "the address of %0 in packed %1 may not be aligned for its type; copy "
     "the field into a local, or take it as a 'char *' or 'void *'"},
    {"cast-alias", SafeCRule::PointerCast,
     "%0 and %1 pointers to the same memory: the optimizer takes them as never "
     "overlapping, so a read could miss a write; 'memcpy' the bytes into a "
     "variable of type %1"},
    {"union-alias", SafeCRule::PointerCast,
     "a pointer to %0, a member of a union whose members have different types: "
     "the optimizer takes pointers to two of them as never overlapping, so a "
     "read could miss a write; use the member through the union, or copy it "
     "into a variable"},
    {"cast-align", SafeCRule::Misaligned,
     "%0 needs stricter alignment than %1 has, and the address may not have "
     "it; 'memcpy' the bytes into a variable of type %0"},
    {"not-in-safe-c", SafeCRule::KindNotChecked,
     "Safe C has no rules for this ('%0'), so nothing would check it; write it "
     "with ordinary statements, expressions and casts"},
    {"pragma-not-in-safe-c", SafeCRule::TurnsOffChecks,
     "Safe C has no rules for '#pragma %0', which may change what names or "
     "memory mean; remove it"},
    {"type-not-in-safe-c", SafeCRule::KindNotChecked,
     "Safe C has no rules for this kind of type ('%0')"},
    {"attr-not-in-safe-c", SafeCRule::TurnsOffChecks,
     "Safe C has no rules for the attribute '%0', which may change what the "
     "compiler believes; remove it"},
    {"counted-by-here", std::nullopt, "declare the length here"},
    {"void-cast-fix", std::nullopt,
     "keep the typed pointer instead of 'void *', or convert in a small "
     "function annotated '__unsafe' that does only the cast (see 'void * "
     "callbacks' in adoption.md)"},
    {"void-param-holds-pointers", SafeCRule::PointerCast,
     "%0 holds pointers, and passing it as 'void *' lets %1 write any bytes "
     "into it, which can forge a pointer; pass a struct without pointers, "
     "give the parameter its real type, or convert in a small function annotated "
     "'__unsafe' that does only the cast (see 'void * callbacks' in "
     "adoption.md)"},
    {"callback-attr", SafeCRule::FunctionType,
     "Safe C reads 'callback' as 'callback(cb, user)': the function pointer "
     "parameter 'cb' is called with the 'void *' parameter 'user' as one of "
     "its arguments, where it takes a 'void *', and '__' for each of the "
     "others; name exactly one 'void *' parameter, '_Nullable' only if the "
     "callback's is"},
    {"callback-promise", SafeCRule::FunctionType,
     "%0 is declared to call %1 with %2, so %2 is only passed to %1, and %1 "
     "is only called with %2 or passed on with it to another function "
     "declared 'callback(...)'; or annotate %0 '__unsafe'"},
    {"callback-not-static", std::nullopt,
     "a 'void *' parameter is turned back into its type only in a 'static' "
     "callback, whose every use this file shows; make %0 'static'"},
    {"callback-two-types", std::nullopt, "%0 also turns it into %1 here"},
    {"callback-other-use", std::nullopt,
     "%0 uses its 'void *' parameter here for something other than turning "
     "it into %1"},
    {"callback-escapes", std::nullopt,
     "the address of %0 is used here other than as the callback of a call "
     "declared 'callback(...)', so it could be called with any pointer"},
    {"callback-wrong-user", std::nullopt, "here %0 is handed %1, not %2"},
    {"callback-wrong-position", std::nullopt,
     "here %0 is handed the 'void *' as another parameter than this one"},
    {"partial-pointer", SafeCRule::PointerCast,
     "%0 holds pointers, so it is copied or cleared only whole: the size must "
     "be 'n * sizeof' of it"},
    {"const-end", SafeCRule::ConstRemoved,
     "%0 would set a pointer that can write to text that must not change; pass "
     "NULL for the end, and use 'str_int' (text.h) to know where a number "
     "ends"},
    {"library-field", SafeCRule::PrivateField,
     "the fields of %0 belong to the library; use its functions"},
    {"library-redeclaration", SafeCRule::TrustedPromise,
     "%0 is a C library function of type %1; a Safe C declaration cannot "
     "give it another type"},
    {"cast-to-atomic", SafeCRule::AtomicBypassed,
     "a cast converts to the non-atomic type; cast to %0 instead of %1"},
    {"atomic-cast", SafeCRule::AtomicBypassed,
     "a pointer to an '_Atomic' object used as a plain pointer makes "
     "unsynchronized accesses; keep the '_Atomic' type"},
    {"private-field", SafeCRule::PrivateField,
     "%0 is a field of %1, which is '_Private': its fields are used only "
     "inside '__unsafe', by the functions that keep its promises; call them "
     "instead"},
    {"main-args-const", SafeCRule::SharedMutable,
     "the strings in %0 are read only, since any thread may be handed one; "
     "declare them 'const char', as in 'const char *__null_terminated _Static "
     "const *__counted_by(argc) argv', or write 'char **argv'"},
    {"library-global", SafeCRule::SharedMutable,
     "%0 is a variable of the C library that any thread may change, so two "
     "threads could race on it; use it only inside '__unsafe' while one thread "
     "runs (as 'getopt' and 'optind' are used before threads start)"},
    {"atomic-bool-math", SafeCRule::UncheckedCall,
     "%0 is a bool, and this can leave a value in it that is not 0 or 1; use "
     "'atomic_exchange' or 'atomic_store', or make it an 'atomic_int'"},
    {"atomic-init", SafeCRule::AtomicBypassed,
     "'atomic_init' is not an atomic operation, so another thread's atomic "
     "access races with it; assign it ('x = 0;' is atomic) or use "
     "'atomic_store'"},
    {"sync-copy", SafeCRule::AtomicBypassed,
     "%0 holds an '_Atomic' or a lock, and copying, assigning or clearing it "
     "whole touches them without the atomic operations or the lock; use its "
     "fields one by one with atomic operations"},
    {"guarded-released", SafeCRule::Guarded,
     "%0 is guarded by a lock that %1 gives back, so %1 could use this pointer "
     "after unlocking; pass a copy of the value, or keep the lock in the "
     "caller"},
    {"lock-init", SafeCRule::LockUnknown,
     "%0 is a lock, and a lock that is not initialized may lock nothing; "
     "initialize it, as in '= MUTEX_INIT'"},
    {"guarded-result", SafeCRule::Guarded,
     "%0 is guarded by a lock, and this call returns a pointer that may be "
     "into "
     "it, which could be used after the lock is given back; read what you need "
     "under the lock, or pass it to a function that returns a number"},
    {"guarded-address", SafeCRule::Guarded,
     "%0 is guarded by a lock, and a pointer to it kept here could be used "
     "without the lock; pass '&%0' directly to the function that needs it"},
    {"owned-in-union", SafeCRule::UnionDeclaration,
     "%0 is an '_Owned' member of a union, so another member could read and "
     "free the same pointer (a tag does not make a union of pointers checked); "
     "use a struct with one field per member and leave the others null"},
    {"wide-format", SafeCRule::FormatString,
     "%0 is not checked: nothing compares its arguments with its format (wide "
     "formats have no checking in the compiler); format with 'snprintf' and "
     "convert, or pass the text to 'fputws'"},
    {"compound-literal-store", SafeCRule::OutlivesReferent,
     "this compound literal's storage ends with the block it is written in, "
     "and the pointer assigned here may outlive it; declare it as a named "
     "variable in the block where the pointer is used (as in "
     "'int vals[] = {1, 2};'), or initialize a new pointer with it"},
    // Static bounds (SemaSafeCBounds.cpp), in a function whose bounds are
    // proven: an access the compiler cannot prove in bounds. No run-time check
    // is inserted there, so each is an error.
    {"bounds-subscript", SafeCRule::NotProven,
     "Safe C cannot prove '%0' for '%1'%2"},
    {"bounds-subscript-unknown", SafeCRule::NotProven,
     "Safe C cannot prove '%0' is in bounds: %select{it does not know the "
     "bounds of '%1' here|it does not know where '%1' points in its bounds "
     "here|it does not know that '%1' holds that much here|it may be before "
     "the start of what '%1' points to|it may be past the end of what '%1' "
     "points to|it may be before the start or past the end of what '%1' points "
     "to}2"},
    {"bounds-deref", SafeCRule::NotProven,
     "Safe C cannot prove '%0' is in bounds: %select{it does not know the "
     "bounds of '%1' here|'%1' may point outside its bounds here|it does not "
     "know that '%1' holds that much here}2"},
    {"bounds-member", SafeCRule::NotProven,
     "Safe C cannot prove '%0' is in bounds: %select{it does not know the "
     "bounds of '%1' here|'%1' may point outside its bounds here|it does not "
     "know that '%1' holds that much here}2"},
    {"bounds-single", SafeCRule::NotProven,
     "Safe C cannot prove '%0' points to a whole element, as a pointer "
     "without bounds must: %select{it does not know the bounds of '%1' "
     "here|'%1' may point outside its bounds here|it does not know that '%1' "
     "holds that much here}2"},
    {"bounds-indexable", SafeCRule::NotProven,
     "Safe C cannot prove '%0' does not move an '__indexable' pointer below "
     "its start or far past its end"},
    {"bounds-call", SafeCRule::NotProven,
     "Safe C cannot prove the buffer passed to %select{|the C library "
     "function }0'%1' holds as much as the size or count passed with it"},
    {"bounds-count-assign", SafeCRule::NotProven,
     "Safe C cannot prove the pointer assigned here holds as many elements as "
     "its count says"},
    {"bounds-count-wraps", SafeCRule::NotProven,
     "Safe C cannot prove '%0', which a buffer's size or count is made of, "
     "fits its type %1"},
    {"bounds-ctype", SafeCRule::NotProven,
     "Safe C cannot prove the argument of '%0' is EOF or an unsigned char's "
     "value (-1 to 255)"},
    {"bounds-flex", SafeCRule::NotProven,
     "Safe C cannot prove the count of the flexible array member fits the "
     "memory the pointer has"},
    {"bounds-term-step", SafeCRule::NotProven,
     "Safe C cannot prove '%0' does not step past the terminator"},
    {"bounds-term-assign", SafeCRule::NotProven,
     "Safe C cannot prove '%0' does not overwrite the terminator"},
    {"bounds-term-from", SafeCRule::NotProven,
     "Safe C cannot prove a terminator lies within the pointer's bounds; "
     "finding one would be a search at run time"},
    {"bounds-note-check", std::nullopt, "check it first, for example: %0"},
    {"bounds-note-hard-index", std::nullopt,
     "'%0' is %select{a mask|a division|a remainder|a shift}1 by a variable, "
     "which does not prove an index; store the index in a variable, and test "
     "it against the size right before the access"},
    // _Pre (SemaSafeCBounds.cpp).
    {"pre-unproven", SafeCRule::NotProven,
     "Safe C cannot prove '%0', which %1 requires of every caller"},
    {"pre-note", std::nullopt, "the '_Pre' is here"},
    {"bounds-note-param-pre", std::nullopt,
     "'%0' is a parameter: have every caller prove it with '_Pre(%2)' after "
     "the parameter list, or check it here, for example: %1"},
    {"bounds-note-param", std::nullopt,
     "'%0' is a parameter: check it first, for example: %1 or have the "
     "caller pass '&%2[%0]' instead of '%2' and '%0'"},
    {"bounds-note-unknown", std::nullopt,
     "Safe C knows the bounds of arrays, of '__counted_by' and '__sized_by' "
     "pointers, and of local pointers set from them at a known offset"},
    {"bounds-note-offset", std::nullopt,
     "index the object from its start ('v[i]') and check the index, as in "
     "'if (i >= n) return -1;'"},
    {"bounds-note-extent", std::nullopt,
     "declare '%0' with '__counted_by(n)' so that each caller states how much "
     "it holds, or compare with '__ptr_upper_bound(%0) - %0' first"},
    {"bounds-note-call", std::nullopt,
     "compare the size or count with the buffer's before the call (for an "
     "array, 'sizeof' gives it)"},
    {"bounds-note-count-assign", std::nullopt,
     "assign a count the pointer is known to hold, such as the count it came "
     "with"},
    {"bounds-note-count-wraps", std::nullopt,
     "test its operands first, for example 'b == 0 || a > MAX / b' for "
     "'a * b' and 'a > MAX - b' for 'a + b'"},
    {"bounds-note-ctype", std::nullopt,
     "pass '(unsigned char)%0', or check that it is between -1 and 255 first"},
    {"bounds-no-flow", SafeCRule::NotProven,
     "Safe C cannot check this body, as the compiler has no control flow "
     "graph of it"},
    {"bounds-note-field", std::nullopt,
     "check it before the access, for example: %0 or keep it true for every "
     "%1 with '_Invariant(%2)' after its closing brace"},
    {"bounds-note-result", std::nullopt,
     "check it before the access, for example: %0 or have %1 promise a bound "
     "on its result, as in '_Post(return < n)' for a parameter 'n'"},
    {"contract-cond", SafeCRule::ContractNotReadable,
     "'%0' cannot be in %select{a '_Pre'|a '_Post'|an '_Invariant'|a loop's "
     "'_Invariant'}1: it compares integer %select{parameters, '*p' or 'p->f' "
     "of a parameter 'p', and|parameters, '*p' or 'p->f' of a parameter 'p', "
     "'return' and|fields of the struct and|locals, parameters and fields "
     "reached from them, and}1 constants, added, subtracted or times a "
     "constant, joined by '&&'"},
    {"contract-type", SafeCRule::ContractNotReadable,
     "'%0' is not an integer: contracts compare integers"},
    {"contract-only", SafeCRule::ContractNotReadable,
     "%0 is a condition of a contract; use it in a '_Pre', '_Post' or "
     "'_Invariant'",
     /*InUnsafeToo=*/true},
    {"contract-terminated", SafeCRule::ContractNotReadable,
     "_Terminated takes a parameter or 'return' that points to bytes"},
    {"contract-writes", SafeCRule::ContractNotReadable,
     "%select{_Writes takes a pointer: a parameter, a global pointer or array, "
     "or '&' of a global variable or its field|_WritesZero takes pointer "
     "parameters}0"},
    {"contract-writes-thread", SafeCRule::ContractNotReadable,
     "any call may change a '_Thread_variable', so _Writes does not list one"},
    {"contract-writes-body", SafeCRule::ContractNotProven,
     "%0 may store through memory its _Writes does not list"},
    {"contract-writes-zero", SafeCRule::ContractNotProven,
     "%0 stores a value other than 0 through '%1', which _WritesZero lists"},
    {"restrict-indirect", SafeCRule::RestrictOverlap,
     "%0 has a 'restrict' parameter, which Safe C checks at each call; call "
     "it directly"},
    {"restrict-overlap", SafeCRule::RestrictOverlap,
     "Safe C cannot prove that '%0' and '%1' point into different objects, "
     "as 'restrict' on %2 requires"},
    {"contract-field", SafeCRule::ContractNotReadable,
     "'%0' cannot be in %select{a '_Pre'|a '_Post'|an '_Invariant'|an "
     "'_Invariant'}1: %select{it is a bit-field, which wraps when written|it "
     "is volatile or atomic, so it can change between reads|it is a flexible "
     "array member, whose length the struct does not fix|it is held under a "
     "lock, so another thread can change it once the lock is released|its "
     "pointer may be null}2"},
    {"contract-each", SafeCRule::ContractNotReadable,
     "'%0' bounds every element of '%1', so it may be compared only with "
     "integer constants"},
    {"contract-range", SafeCRule::ContractNotReadable,
     "'%0' %select{must take its elements from 'p->f' for a parameter 'p', "
     "where 'f' is an array of integers that the '_Invariant' of the struct "
     "bounds with 'f[]'|cannot be in a struct's '_Invariant': write 'f[]', "
     "which bounds every element|is one side of a comparison by itself, or "
     "an argument of _Writes|is the second range of that array in this "
     "_Writes: list one range that covers both}1"},
    {"contract-writes-range", SafeCRule::ContractNotProven,
     "Safe C cannot prove that each element this %select{store|call}0 may "
     "change is in '%1', which the _Writes of %2 lists"},
    {"contract-big", SafeCRule::ContractNotReadable,
     "'%0' is too large for a contract"},
    {"contract-unused", SafeCRule::ContractNotReadable,
     "this comparison names no %select{parameter|parameter or 'return'|field|"
     "local or parameter}0, so it says nothing about %select{a call|a call|the "
     "struct|the loop}0"},
    {"contract-loop", SafeCRule::ContractNotProven,
     "Safe C cannot prove '%0' on each arrival at this _Invariant: the first "
     "from the code before the loop, each other from the invariant and the "
     "pass before it"},
    {"contract-loop-place", SafeCRule::ContractNotReadable,
     "'_Invariant(cond);' goes at the top level of a loop body, in braces"},
    {"contract-loop-pass", SafeCRule::ContractNotReadable,
     "every pass of a loop goes through its _Invariant: %select{this "
     "'continue' skips it|a 'goto' to this label could skip it}0"},
    {"contract-return-type", SafeCRule::ContractNotReadable,
     "'return' in a _Post names the result of %0, which is not an integer"},
    {"contract-main", SafeCRule::ContractNotProven,
     "'main' cannot have a '_Pre': the system calls it without proving the "
     "condition"},
    {"call-no-prototype", SafeCRule::FunctionType,
     "a call through %0, a function type without a prototype, can pass the "
     "wrong number of arguments; give the pointer's type a parameter list"},
    {"contract-late", SafeCRule::ContractNotReadable,
     "%0 gets a contract after it is used or defined; what was checked before "
     "here did not use it; put it on a declaration before the first use"},
    {"contract-pre-unnamed", SafeCRule::ContractNotProven,
     "Safe C cannot prove '%0', which the type of the called pointer requires "
     "of every caller"},
    {"contract-note-pre-check", std::nullopt,
     "check it before the call, for example: %0"},
    {"contract-target", SafeCRule::ContractNotReadable,
     "_Pre and _Post apply to a function or a pointer to a function"},
    {"contract-pre-convert", SafeCRule::ContractNotProven,
     "this function has a _Pre, which a call through the converted pointer "
     "would not prove; call it directly, or declare the pointer with the same "
     "_Pre and _Post"},
    {"contract-post", SafeCRule::ContractNotProven,
     "Safe C cannot prove '%0' at this return from %1"},
    {"contract-note-post", std::nullopt, "the function promises it here"},
    {"contract-note-post-check", std::nullopt,
     "return here only after a check that rules out '%0'%select{|, of a "
     "variable that holds '%2' and is returned in its place}1"},
    {"contract-post-param", SafeCRule::ContractNotProven,
     "%0 is named in the _Post of %1, a promise about the value the caller "
     "passed, so the body may not %select{assign it|take its address}2"},
    {"contract-post-end", SafeCRule::ContractNotProven,
     "%0 can reach the end of its body without a return, where its _Post is "
     "not proven"},
    {"invariant-write", SafeCRule::ContractNotProven,
     "Safe C cannot prove '%0' after this write to '%1', as the invariant of "
     "%2 requires"},
    {"invariant-note", std::nullopt, "the invariant is written here"},
    {"invariant-note-check", std::nullopt,
     "check the new value first, for example: %0"},
    {"invariant-note-take", std::nullopt,
     "taking '%0' sets '%1' to 0; set %2 first"},
    {"invariant-init", SafeCRule::ContractNotProven,
     "Safe C cannot prove '%0' for this initializer of %1, as its invariant "
     "requires"},
    {"invariant-init-unknown", SafeCRule::ContractNotProven,
     "Safe C cannot read this initializer of %0 to prove its invariant; "
     "initialize each field by name"},
    {"invariant-zero", SafeCRule::ContractNotProven,
     "%0 starts as zero bytes here, which break its invariant '%1'; give it "
     "values that satisfy it"},
    {"invariant-uninit", SafeCRule::ContractNotProven,
     "'%0' holds %1, which has an invariant: give it an initializer that "
     "satisfies it"},
    {"invariant-self-init", SafeCRule::ContractNotProven,
     "'%0' is read in its own initializer, before it holds a value its "
     "invariant is true of"},
    {"invariant-set-again", SafeCRule::ContractNotProven,
     "a 'goto' back past this declaration sets '%0' again, and its "
     "initializer could read the old '%0' through a pointer while its "
     "invariant does not hold; compute the values before the declaration"},
    {"invariant-address", SafeCRule::ContractNotProven,
     "the address of '%0' would let it change without the check its struct's "
     "invariant needs; copy it to a local"},
    {"invariant-union", SafeCRule::ContractNotProven,
     "%0 holds %1, which has an invariant, so it cannot be in a union: a write "
     "to another member would change its fields without the check"},
    {"invariant-volatile", SafeCRule::ContractNotProven,
     "this copies %0, which holds an invariant, out of volatile memory, where "
     "its fields can change without the check; read the fields one by one "
     "into a struct whose invariant is then checked, or drop volatile"},
    {"invariant-note-bytes", std::nullopt,
     "%0 has an invariant (_Invariant), so its bytes change only through "
     "checked writes to its fields"},
    // Safe C++, in a __bounds_proven function.
    {"cxx-bounds-index", SafeCRule::NotProven,
     "Safe C++ cannot prove '%0' for '%1'"},
    {"cxx-bounds-unknown", SafeCRule::NotProven,
     "Safe C++ cannot prove '%0' in bounds: the size of '%1' is not known "
     "here"},
    {"cxx-bounds-iter", SafeCRule::NotProven,
     "Safe C++ cannot prove '%0' stays within its container"},
    {"cxx-bounds-no-size", SafeCRule::NotProven,
     "Safe C++ cannot prove '%0' in bounds: it does not follow the size of a "
     "'std::%1'; use a 'std::vector', or move this to a function without "
     "'__bounds_proven'"},
    {"cxx-bounds-default", SafeCRule::NotProven,
     "Safe C++ cannot prove '%0' in bounds: it is in a default value, where "
     "nothing can check it first; move it to the body of the function or "
     "constructor"},
    {"cxx-bounds-range-for", SafeCRule::NotProven,
     "Safe C++ cannot prove the range-for loop over '%0' stays within it"},
    {"cxx-bounds-note-check", std::nullopt, "add '%0' before it"},
    {"cxx-bounds-note-unknown", std::nullopt,
     "Safe C++ follows the size of a local container or parameter, of a "
     "std::array, and of views built from them; it forgets it at a call that "
     "may change it (a non-const member, or passing it by non-const "
     "reference), and does not follow one a reference, pointer or lambda "
     "capture can reach"},
    {"cxx-bounds-note-iter", std::nullopt,
     "index the container instead ('v[i]' after 'i < v.size()'), or loop over "
     "a standard container with 'for (int x : v)'"},
};
} // namespace

static const SafeCDiagInfo &safeCDiagInfo(StringRef Key) {
  static const llvm::StringMap<const SafeCDiagInfo *> Table = [] {
    llvm::StringMap<const SafeCDiagInfo *> M;
    for (const SafeCDiagInfo &D : SafeCDiagTable)
      M[D.Key] = &D;
    return M;
  }();
  auto It = Table.find(Key);
  assert(It != Table.end() && "unknown Safe C diagnostic key");
  return *It->second;
}

// -fbounds-safety's own errors have no warning group to look up, so their names
// decide. One that fits no other kind is about how a length was declared, so a
// bounds error added upstream gets a code too.
static std::optional<SafeCRule> boundsSafetyErrorRule(unsigned ID) {
  static const llvm::DenseMap<unsigned, SafeCRule> Rules = [] {
    static constexpr std::pair<unsigned, llvm::StringLiteral> Names[] = {
#define DIAG(ENUM, ...) {diag::ENUM, #ENUM},
#include "clang/Basic/DiagnosticSemaKinds.inc"
#undef DIAG
    };
    llvm::DenseMap<unsigned, SafeCRule> M;
    for (const auto &Entry : Names) {
      StringRef Name = Entry.second;
      if (!Name.starts_with("err_") ||
          !(Name.contains("bounds_safety") || Name.contains("counted_by")))
        continue;
      auto Has = [&](std::initializer_list<StringRef> Words) {
        return llvm::any_of(Words,
                            [&](StringRef W) { return Name.contains(W); });
      };
      M[Entry.first] = Has({"terminated_by"}) ? SafeCRule::Terminator
              : Has({"single_pointer_arithmetic", "safety_pointer_subscript"})
                  ? SafeCRule::LengthUnknown
              : Has({"arithmetic", "subscript", "negative", "bad_size",
                     "from_null", "wrong_count", "null_base"})
                  ? SafeCRule::OutOfBounds
              : Has({"side_effect", "dependent_var", "assignment", "_assign",
                     "increment", "read_only", "taking_address",
                     "unsynchronized", "bound_share"})
                  ? SafeCRule::CountChanged
                  : SafeCRule::LengthUnknown;
    }
    return M;
  }();
  auto It = Rules.find(ID);
  return It == Rules.end() ? std::nullopt : std::optional(It->second);
}

std::string clang::safeCDiagCode(DiagnosticIDs &IDs, unsigned ID) {
  auto Rule = [&]() -> std::optional<SafeCRule> {
    switch (ID) {
    case diag::warn_unused_result:
    case diag::warn_unused_return_type:
      return SafeCRule::IgnoredResult;
    case diag::warn_impcast_literal_float_to_integer_out_of_range:
      return SafeCRule::UndefinedArithmetic;
    case diag::warn_safe_c_alloc_size_body:
    case diag::warn_safe_c_pure_body:
      return SafeCRule::TrustedPromise;
    case diag::warn_safe_c_string_retained:
      return SafeCRule::Terminator;
    case diag::warn_safe_c_stack_escape:
      return SafeCRule::OutlivesReferent;
    case diag::warn_unlock_but_no_lock:
    case diag::warn_unlock_kind_mismatch:
    case diag::warn_double_lock:
    case diag::warn_no_unlock:
    case diag::warn_expecting_locked:
    case diag::warn_lock_some_predecessors:
    case diag::warn_expecting_lock_held_on_loop:
    case diag::warn_lock_exclusive_and_shared:
    case diag::warn_fun_excludes_mutex:
    case diag::warn_fun_requires_lock:
    case diag::warn_fun_requires_lock_precise:
      return SafeCRule::LockNotHeld;
    case diag::err_pp_safe_c_types_in_main_file:
      return SafeCRule::TrustedPromise;
    case diag::err_pp_safe_c_legacy_in_main_file:
    case diag::err_safe_c_file_scope_asm:
    case diag::err_safe_c_self_declared_system_header:
      return SafeCRule::TurnsOffChecks;
    }
    if (std::optional<SafeCRule> R = boundsSafetyErrorRule(ID))
      return R;
    StringRef G = IDs.getWarningOptionForDiag(ID);
    if (G.contains("uninitialized"))
      return SafeCRule::ReadBeforeSet;
    if (G == "null-dereference" || G.starts_with("nullability-safety"))
      return SafeCRule::MayBeNull;
    if (G == "division-by-zero" || G == "shift-count-overflow")
      return SafeCRule::UndefinedArithmetic;
    if (G == "array-bounds" || G.starts_with("bounds-safety"))
      return SafeCRule::OutOfBounds;
    if (G == "unsequenced")
      return SafeCRule::OrderOfEvaluation;
    if (G == "return-type" || G == "invalid-noreturn")
      return SafeCRule::MissingReturn;
    if (G == "free-nonheap-object")
      return SafeCRule::NotTheOwner;
    if (G == "incompatible-pointer-types-discards-qualifiers" ||
        G == "safe-c-const")
      return SafeCRule::ConstRemoved;
    if (G.starts_with("format") || G == "safe-c-format")
      return SafeCRule::FormatString;
    if (G == "deprecated-non-prototype" ||
        G == "incompatible-function-pointer-types")
      return SafeCRule::FunctionType;
    if (G.starts_with("thread-safety"))
      return SafeCRule::Guarded;
    if (G == "lifetime-safety-use-after-free")
      return SafeCRule::UseAfterEnd;
    if (G.starts_with("lifetime-safety-use-after-scope") ||
        G.starts_with("lifetime-safety-return-stack-addr") ||
        G.starts_with("lifetime-safety-dangling"))
      return SafeCRule::OutlivesReferent;
    if (G.starts_with("lifetime-safety"))
      return SafeCRule::ReturnedBorrow;
    if (G == "safe-c-escape")
      return SafeCRule::TurnsOffChecks;
    if (G == "safe-c-union")
      return SafeCRule::UnionMember;
    if (G == "safe-c-void-cast" || G == "safe-c-int-to-pointer" ||
        G == "safe-c-byte-write")
      return SafeCRule::PointerCast;
    if (G == "safe-c-unchecked-param")
      return SafeCRule::UncheckedCall;
    return std::nullopt;
  }();
  return Rule ? safeCCode(*Rule) : "";
}

// The text as printed: a code ends an error, and a note has none. The proofs
// of '__bounds_proven' are shared, and Safe C++ has its own code for them.
static std::string safeCDiagText(const Sema &S, const SafeCDiagInfo &D) {
  if (!D.Rule)
    return D.Text;
  return std::string(D.Text) + " [" +
         (S.getLangOpts().SafeCXX && *D.Rule == SafeCRule::NotProven
              ? safeCXXCode(SafeCXXRule::IndexNotProven)
              : safeCCode(*D.Rule)) +
         "]";
}

// An error '__unsafe' does not lift: the code is not valid at all, and code
// generation must not see it (issue 31: _Take of an int in an '__unsafe'
// function crashed CIRGen).
static Sema::SemaDiagnosticBuilder safeCHardError(Sema &S, SourceLocation Loc,
                                                  StringRef Key) {
  DiagnosticIDs &IDs = *S.getDiagnostics().getDiagnosticIDs();
  return S.Diag(Loc,
                IDs.getCustomDiagID(DiagnosticIDs::CustomDiagDesc(
                    diag::Severity::Error, safeCDiagText(S, safeCDiagInfo(Key)),
                    DiagnosticIDs::CLASS_ERROR)));
}

bool SafeCState::flowChecked(const Sema &S, const Decl *D) {
  if (!S.getLangOpts().SafeC && !S.getLangOpts().SafeCXX)
    return false;
  // After a fatal error (the error limit) nothing more is reported, so which
  // bodies are free of errors is not known.
  if (S.getDiagnostics().hasFatalErrorOccurred())
    return false;
  if (D->isInvalidDecl())
    BodiesNotFlowChecked.insert(D);
  return !BodiesNotFlowChecked.contains(D);
}

Sema::SemaDiagnosticBuilder Sema::SafeCDiag(SourceLocation Loc,
                                            StringRef Key) {
  const SafeCDiagInfo &D = safeCDiagInfo(Key);
  DiagnosticIDs &IDs = *getDiagnostics().getDiagnosticIDs();
  if (!D.Rule)
    return Diag(Loc,
                IDs.getCustomDiagID(DiagnosticIDs::CustomDiagDesc(
                    diag::Severity::Fatal, D.Text, DiagnosticIDs::CLASS_NOTE)));
  bool InUnsafe = !D.InUnsafeToo &&
                  (inSafeCUnsafeParse() || isInSafeCUnsafeRegion(Loc));
  if (InUnsafe)
    noteSafeCUnsafeRegionUsed(Loc);
  else
    ++NumSafeCSafetyErrors;
  return Diag(Loc,
              IDs.getCustomDiagID(DiagnosticIDs::CustomDiagDesc(
                  InUnsafe ? diag::Severity::Ignored : diag::Severity::Error,
                  safeCDiagText(*this, D),
                  InUnsafe ? DiagnosticIDs::CLASS_WARNING
                           : DiagnosticIDs::CLASS_ERROR,
                  /*ShowInSystemHeader=*/!InUnsafe)));
}

namespace {
struct UnsafeFunction {
  StringRef Name, Why, Instead;
};
} // namespace
/// Library functions with no safe use, or none that can be checked. Apple's
/// headers also mark gets, strcpy, strcat and sprintf unavailable; glibc's do
/// not, so they are listed here too.
/// open and openat with no mode read a missing argument if they create the
/// file. The flags' values differ by system, so they come from its header.
static bool mayCreateWithoutMode(Sema &S, const FunctionDecl *F,
                                 ArrayRef<Expr *> Args) {
  unsigned Flags = F->getName() == "open"     ? 1
                   : F->getName() == "openat" ? 2
                                              : 0;
  if (!Flags || !F->isVariadic() || Args.size() != Flags + 1)
    return false;
  Expr::EvalResult R;
  if (Args[Flags]->isValueDependent() ||
      !Args[Flags]->EvaluateAsInt(R, S.Context))
    return true;
  uint64_t Creates = 020000000; // Linux's __O_TMPFILE
  const MacroInfo *MI = S.PP.getMacroInfo(S.PP.getIdentifierInfo("O_CREAT"));
  if (!MI || MI->getNumTokens() != 1 ||
      MI->getReplacementToken(0).isNot(tok::numeric_constant))
    return true;
  uint64_t Bit;
  if (S.PP.getSpelling(MI->getReplacementToken(0)).empty() ||
      StringRef(S.PP.getSpelling(MI->getReplacementToken(0))).getAsInteger(0, Bit))
    return true;
  // O_CLOEXEC and others share Linux's __O_TMPFILE bit on Darwin.
  if (S.Context.getTargetInfo().getTriple().isOSDarwin())
    Creates = 0;
  return R.Val.getInt().getZExtValue() & (Creates | Bit);
}

/// Two parameters of one type that trade places in the library's header leave
/// a types file that still compiles, with each one's size said of the other:
/// only the names show it. A name that is merely different is no sign of that.
static void checkTypesFileOrder(Sema &S, const FunctionDecl *FD) {
  auto InTypesFile = [&](const FunctionDecl *F) {
    return S.getPreprocessor().isSafeCTypesFile(F->getLocation());
  };
  // The library's header may come before the types file or after it.
  const FunctionDecl *Other = nullptr;
  for (const FunctionDecl *R = FD->getPreviousDecl(); R && !Other;
       R = R->getPreviousDecl())
    if (!R->isImplicit() && InTypesFile(R) != InTypesFile(FD))
      Other = R;
  if (!Other || Other->getNumParams() != FD->getNumParams())
    return;
  const FunctionDecl *Types = InTypesFile(FD) ? FD : Other;
  const FunctionDecl *Library = Types == FD ? Other : FD;
  // glibc writes '__n' for 'n'.
  auto Name = [](const ParmVarDecl *P) { return P->getName().trim('_'); };
  for (const ParmVarDecl *P : Types->parameters()) {
    unsigned I = P->getFunctionScopeIndex();
    StringRef N = Name(P);
    if (N.empty() || Name(Library->getParamDecl(I)) == N)
      continue;
    for (const ParmVarDecl *L : Library->parameters())
      if (Name(L) == N) {
        S.SafeCDiag(P->getLocation(), "types-file-order")
            << P->getName() << std::to_string(I + 1)
            << std::to_string(L->getFunctionScopeIndex() + 1) << FD->getName();
        return;
      }
  }
}

/// A library function that shows no pointer in its type and whose effect on
/// shared memory nobody has read.
static bool isUnknownLibraryCall(const FunctionDecl *F) {
  static const llvm::StringSet<> Known = {
#define SAFE_C_LIBRARY_CALL(Name) Name,
#include "clang/Sema/SafeCLibraryCalls.def"
#undef SAFE_C_LIBRARY_CALL
  };
  auto Pointer = [](QualType T) {
    return T->isAnyPointerType() || T->isBlockPointerType();
  };
  // One with a pointer is judged by what it does with it (SafeCOwnership).
  return !F->getBuiltinID() && !F->isVariadic() &&
         // The header's own promise that it reads and writes no shared memory.
         !F->hasAttr<ConstAttr>() &&
         !Pointer(F->getReturnType()) &&
         llvm::none_of(F->parameters(),
                       [&](const ParmVarDecl *P) {
                         return Pointer(P->getType());
                       }) &&
         !Known.contains(F->getName()) &&
         // A types file declares it: the library's contract, as for a function
         // with pointers.
         llvm::none_of(F->redecls(), [](const FunctionDecl *R) {
           return getSafeCAnnotation(R, "safec_types");
         });
}

static const UnsafeFunction UnsafeFunctions[] = {
    {"gets", "writes a line of any length into the buffer it is given",
     "'fgets(buffer, sizeof buffer, stdin)'"},
    {"strcpy", "writes a string of any length into the buffer it is given",
     "'snprintf(buffer, sizeof buffer, \"%s\", s)'"},
    {"stpcpy", "writes a string of any length into the buffer it is given",
     "'snprintf(buffer, sizeof buffer, \"%s\", s)'"},
    {"strcat", "writes a string of any length into the buffer it is given",
     "'snprintf' at the end of what the buffer holds"},
    {"sprintf", "writes text of any length into the buffer it is given",
     "'snprintf(buffer, sizeof buffer, ...)'"},
    {"vsprintf", "writes text of any length into the buffer it is given",
     "'vsnprintf(buffer, sizeof buffer, ...)'"},
    {"strtok", "writes into the string and remembers it between calls",
     "'str_before' and 'str_after' (text.h), or 'strcspn' for where each "
     "word ends"},
    {"strtok_r", "writes into the string and remembers it between calls",
     "'str_before' and 'str_after' (text.h), or 'strcspn' for where each "
     "word ends"},
    {"strsep", "writes into the string and moves your pointer to it",
     "'str_before' and 'str_after' (text.h), or 'strcspn' for where each "
     "part ends"},
    {"realpath", "writes a path of any length into the buffer it is given",
     "'realpath(path, NULL)', and free the result"},
    {"getwd", "writes a path of any length", "'getcwd(buffer, sizeof buffer)'"},
    {"tmpnam", "names a file that another program may create first", "'mkstemp'"},
    {"tempnam", "names a file that another program may create first", "'mkstemp'"},
    {"mktemp", "names a file that another program may create first", "'mkstemp'"},
    {"asctime", "writes into one buffer the whole program shares", "'strftime'"},
    // Allowed with NULL for the address (checkSafeCUnsafeFunction).
    {"accept", "writes an address as long as '*len' says, past the end of a "
               "'struct sockaddr'",
     "'accept(s, NULL, NULL)', or a small function annotated '__unsafe' that "
     "passes a 'struct sockaddr_storage' and its size"},
    {"accept4", "writes an address as long as '*len' says, past the end of a "
                "'struct sockaddr'",
     "NULL for the address and its length, or a small function annotated "
     "'__unsafe' that passes a 'struct sockaddr_storage' and its size"},
    {"recvfrom", "writes an address as long as '*len' says, past the end of a "
                 "'struct sockaddr'",
     "'recv', or a small function annotated '__unsafe' that passes a 'struct "
     "sockaddr_storage' and its size"},
    // (blind attack 2026-11-29, g62: ctime returns asctime's buffer. glibc's
    // localtime and gmtime share one struct tm too.)
    {"ctime", "writes into one buffer the whole program shares",
     "'localtime_r' and 'strftime'"},
    {"localtime", "returns one struct the whole program shares", "'localtime_r'"},
    // (round 7: x97-x106; with a NULL locale it only reads, which is allowed.)
    {"setlocale", "changes the locale every thread is using",
     "a small function annotated '__unsafe' that sets it before threads start; "
     "'setlocale(category, NULL)' reads it"},
    {"setlogmask", "changes the log mask every thread uses",
     "a small function annotated '__unsafe' that sets it before threads start"},
    // (round 6: w40-w46, w60, w61: state the whole program shares.)
    {"mbtowc", "keeps a conversion state the whole program shares", "'mbrtowc' with a state of your own"},
    {"mblen", "keeps a conversion state the whole program shares", "'mbrlen' with a state of your own"},
    {"wctomb", "keeps a conversion state the whole program shares", "'wcrtomb' with a state of your own"},
    {"rand", "uses one generator the whole program shares", "'rand_r', or 'arc4random'"},
    {"srand", "seeds one generator the whole program shares", "'rand_r', or 'arc4random'"},
    {"random", "uses one generator the whole program shares", "'arc4random'"},
    {"srandom", "seeds one generator the whole program shares", "'arc4random'"},
    {"sranddev", "seeds one generator the whole program shares", "'arc4random'"},
    {"drand48", "uses one generator the whole program shares", "'erand48' with a state of your own"},
    {"lrand48", "uses one generator the whole program shares", "'nrand48' with a state of your own"},
    {"mrand48", "uses one generator the whole program shares", "'jrand48' with a state of your own"},
    {"srand48", "seeds one generator the whole program shares", "'erand48' with a state of your own"},
    {"lgamma", "writes 'signgam', which the whole program shares", "'lgamma_r'"},
    {"lgammaf", "writes 'signgam', which the whole program shares", "'lgammaf_r'"},
    {"lgammal", "writes 'signgam', which the whole program shares", "'lgammal_r'"},
    // (round 5: v90, v91.)
    {"hcreate", "makes the one hash table the whole program shares", "a map of your own (map.h)"},
    {"hsearch", "uses the one hash table the whole program shares", "a map of your own (map.h)"},
    {"hdestroy", "frees the one hash table the whole program shares", "a map of your own (map.h)"},
    {"gmtime", "returns one struct the whole program shares", "'gmtime_r'"},
    // (hunt 2026-12-23: two threads calling setusershell and endusershell free
    // one list twice.)
    {"setusershell", "frees and reads the one list of shells the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"endusershell", "frees the one list of shells the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"setttyent", "changes the one open tty file the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"endttyent", "closes the one open tty file the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"ttyslot", "reads the one open tty file the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"setfsent", "changes the one open fstab file the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"endfsent", "closes the one open fstab file the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"srandomdev", "seeds one generator the whole program shares", "'arc4random'"},
    {"setpwent", "rewinds the one user list the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"endpwent", "closes the one user list the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"setgrent", "rewinds the one group list the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"endgrent", "closes the one group list the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"sethostent", "rewinds the one host list the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"endhostent", "closes the one host list the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"setnetent", "rewinds the one network list the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"endnetent", "closes the one network list the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"setprotoent", "rewinds the one protocol list the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"endprotoent", "closes the one protocol list the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"setservent", "rewinds the one service list the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"endservent", "closes the one service list the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"setutxent", "rewinds the one login record file the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"endutxent", "closes the one login record file the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"setnetgrent", "rewinds the one network group list the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"endnetgrent", "closes the one network group list the whole program shares",
     "a small function annotated '__unsafe' that only one thread calls"},
    {"res_init", "changes the one resolver state the whole program shares",
     "a small function annotated '__unsafe' that calls it before threads start"},
    {"asctime_r", "writes a string of any length", "'strftime'"},
    {"ctime_r", "writes a string of any length", "'localtime_r' and 'strftime'"},
    {"putenv", "keeps the string it is given",
     "a small function annotated '__unsafe' that calls 'setenv', before any "
     "'getenv'"},
    {"setenv", "may free what 'getenv' returned",
     "a small function annotated '__unsafe' that calls it, before any 'getenv'"},
    {"unsetenv", "may free what 'getenv' returned",
     "a small function annotated '__unsafe' that calls it, before any 'getenv'"},
    {"strxfrm", "returns a length that may be more than it wrote", "'strcoll'"},
    {"setbuf", "does not know how big the buffer is", "the buffer the stream has"},
    {"setvbuf", "keeps the buffer it is given", "the buffer the stream has"},
    {"setbuffer", "keeps the buffer it is given", "the buffer the stream has"},
    {"gethostbyname", "returns memory the next call changes", "a small function annotated '__unsafe' that calls 'getaddrinfo'"},
    {"gethostbyaddr", "returns memory the next call changes", "a small function annotated '__unsafe' that calls 'getnameinfo'"},
    {"inet_ntoa", "returns memory the next call changes", "a small function annotated '__unsafe' that calls 'inet_ntop'"},
    {"getlogin", "returns memory the next call changes", "'getlogin_r'"},
    {"ttyname", "returns memory the next call changes", "'ttyname_r'"},
    {"ptsname", "returns memory the next call changes", "'ptsname_r'"},
    {"swab", "reads and writes a length it cannot check", "a loop"},
    {"valloc", "returns memory that is not zeroed", "'calloc'"},
    {"memccpy", "returns a pointer past what it wrote", "a loop"},
    {"vfork", "shares the parent's memory", "a small function annotated '__unsafe' that calls 'posix_spawn'"},
    {"brk", "takes memory away from under 'malloc'", "'malloc'"},
    {"sbrk", "takes memory away from under 'malloc'", "'malloc'"},
    {"freopen", "closes its stream even when it fails", "'fclose' and 'fopen'"},
    {"localeconv", "returns memory the next call changes",
     "a small function annotated '__unsafe' that copies what you need"},
    {"setjmp", "goes back past frees and checks", "a result that says what failed"},
    {"longjmp", "goes back past frees and checks", "a result that says what failed"},
    {"atoi", "is undefined for a number too big", "'strtol'"},
    {"atol", "is undefined for a number too big", "'strtol'"},
    {"atoll", "is undefined for a number too big", "'strtoll'"},
};

namespace {
/// Moves a field's type from the types file's struct to the library's: the
/// count in '__counted_by(size)' names the library's 'size'.
struct FieldRebinder : TreeTransform<FieldRebinder> {
  llvm::DenseMap<Decl *, Decl *> Map;
  FieldRebinder(Sema &S) : TreeTransform(S) {}
  bool AlwaysRebuild() { return true; }
  // A TypeSourceInfo made from a type has no attribute in its locations, so
  // the rebuilt type would drop a pointer's mark ('_In_pool'); the type has it.
  QualType TransformAttributedType(TypeLocBuilder &TLB, AttributedTypeLoc TL) {
    if (!TL.getAttr())
      TL.setAttr(TL.getTypePtr()->getAttr());
    return TreeTransform::TransformAttributedType(TLB, TL);
  }
  Decl *TransformDecl(SourceLocation, Decl *D) {
    auto It = Map.find(D);
    return It != Map.end() ? It->second : D;
  }
  // The count names a field, which C only does inside an attribute: refer to
  // the library's field directly rather than look the name up again.
  ExprResult TransformDeclRefExpr(DeclRefExpr *E) {
    auto It = Map.find(E->getDecl());
    if (It == Map.end())
      return E;
    auto *F = cast<ValueDecl>(It->second);
    return DeclRefExpr::Create(SemaRef.Context, E->getQualifierLoc(),
                               E->getTemplateKeywordLoc(), F,
                               E->refersToEnclosingVariableOrCapture(),
                               E->getLocation(), F->getType(), E->getValueKind());
  }
};

/// Finds where the program's code uses a struct: an expression that is its
/// value, a pointer to it, or a struct that holds it, or a variable of it.
struct RecordUse : DynamicRecursiveASTVisitor {
  const RecordDecl *RD;
  SourceLocation Found;
  RecordUse(const RecordDecl *RD) : RD(cast<RecordDecl>(RD->getCanonicalDecl())) {
    ShouldVisitImplicitCode = true;
  }
  bool holds(QualType T) const {
    T = T->getBaseElementTypeUnsafe()->getCanonicalTypeInternal();
    if (const auto *AT = T->getAs<AtomicType>())
      return holds(AT->getValueType());
    const RecordDecl *In = T->getAsRecordDecl();
    if (!In)
      return false;
    if (declaresSameEntity(In, RD))
      return true;
    In = In->getDefinition();
    return In && llvm::any_of(In->fields(), [&](const FieldDecl *F) {
             return holds(F->getType());
           });
  }
  bool VisitExpr(Expr *E) override {
    QualType T = E->getType();
    while (T->isAnyPointerType() || T->isArrayType())
      T = T->isArrayType() ? T->getAsArrayTypeUnsafe()->getElementType()
                           : T->getPointeeType();
    if (holds(T))
      Found = E->getBeginLoc();
    return Found.isInvalid();
  }
  bool VisitVarDecl(VarDecl *D) override {
    if (!isa<ParmVarDecl>(D) && D->isThisDeclarationADefinition() &&
        holds(D->getType()))
      Found = D->getLocation();
    return Found.isInvalid();
  }
};
} // namespace

/// T, or a type it is made of, is written with an annotation.
static bool isMarked(QualType T) {
  while (true) {
    if (T->getAs<BoundsAttributedType>() ||
        T->getAs<DynamicRangePointerType>() || T->getAs<ValueTerminatedType>())
      return true;
    for (const auto *A = T->getAs<AttributedType>(); A;
         A = A->getModifiedType()->getAs<AttributedType>())
      if (A->getAttrKind() != attr::PtrAutoAttr)
        return true;
    if (T->isArrayType())
      T = T->getAsArrayTypeUnsafe()->getElementType();
    else if (T->isAnyPointerType())
      T = T->getPointeeType();
    else if (const auto *FT = T->getAs<FunctionProtoType>();
             FT && llvm::any_of(FT->param_types(), isMarked))
      return true;
    else if (T->isFunctionType())
      T = T->castAs<FunctionType>()->getReturnType();
    else
      return false;
  }
}

/// B, a pointer or an array of the shape of A, points to a type with A's
/// qualifiers or more at each step.
static bool keepsQualifiers(QualType A, QualType B) {
  while ((A.getCVRQualifiers() & ~B.getCVRQualifiers()) == 0) {
    if (A->isArrayType() && B->isArrayType()) {
      A = A->getAsArrayTypeUnsafe()->getElementType();
      B = B->getAsArrayTypeUnsafe()->getElementType();
    } else if (A->isAnyPointerType() && B->isAnyPointerType()) {
      A = A->getPointeeType();
      B = B->getPointeeType();
    } else {
      return true;
    }
  }
  return false;
}

/// Two fields are written alike, but for spaces and for comments after the
/// name.
static bool sameText(Sema &S, const FieldDecl *A, const FieldDecl *B) {
  auto Text = [&](const FieldDecl *F) {
    const SourceManager &SM = S.getSourceManager();
    std::string T =
        Lexer::getSourceText(SM.getExpansionRange(F->getSourceRange()), SM,
                             S.getLangOpts())
            .str();
    if (T.empty())
      return T;
    // A pointer's range ends at its name; its attributes may follow.
    unsigned Depth = 0;
    SourceLocation At = SM.getExpansionRange(F->getSourceRange()).getEnd();
    while (std::optional<Token> Next =
               Lexer::findNextToken(At, SM, S.getLangOpts())) {
      if (Next->is(tok::l_paren))
        ++Depth;
      else if (Next->is(tok::r_paren) && Depth)
        --Depth;
      else if (Next->isOneOf(tok::semi, tok::r_brace, tok::eof) ||
               (Next->is(tok::comma) && !Depth))
        break;
      T += Lexer::getSpelling(*Next, SM, S.getLangOpts());
      At = Next->getLocation();
    }
    llvm::erase_if(T, isWhitespace);
    return T;
  };
  const std::string Is = Text(A);
  return !Is.empty() && Is == Text(B);
}

/// The program's first use of RD before here, which was checked without what
/// a types file says of RD now.
static SourceLocation firstUseInProgram(Sema &S, const RecordDecl *RD) {
  // The function being parsed has no body to look in yet.
  if (S.getCurFunctionDecl(/*AllowLambda=*/true))
    return RD->getLocation();
  RecordUse Use(RD);
  for (Decl *D : S.Context.getTranslationUnitDecl()->decls())
    if ((isa<FunctionDecl>(D) || isa<VarDecl>(D)) && !D->isInvalidDecl() &&
        !S.getSourceManager().isInSystemHeader(D->getLocation()) &&
        !Use.TraverseDecl(D))
      break;
  return Use.Found;
}

bool clang::isSafeCResourceHeader(Sema &S, SourceLocation Loc) {
  llvm::SmallString<128> H(S.getPreprocessor()
                               .getHeaderSearchInfo()
                               .getHeaderSearchOpts()
                               .ResourceDir);
  llvm::sys::path::append(H, "include", "safec.h");
  return S.getSourceManager().getFilename(
             S.getSourceManager().getExpansionLoc(Loc)) == H.str();
}

bool clang::mergeSafeCTypesRecord(Sema &S, RecordDecl *Prev, RecordDecl *New) {
  SourceManager &SM = S.getSourceManager();
  const bool InTypesFile =
      New && S.getPreprocessor().isSafeCTypesFile(New->getLocation());
  if (!S.getLangOpts().SafeC || !Prev || !New || Prev->isUnion() != New->isUnion())
    return false;
  if (Prev->isInvalidDecl() || New->isInvalidDecl())
    return true;
  const bool OfLibrary = SM.isInSystemHeader(Prev->getLocation());
  const bool Before = !InTypesFile && !OfLibrary &&
                      !SM.isInSystemHeader(New->getLocation()) &&
                      S.getPreprocessor().isSafeCTypesFile(Prev->getLocation());
  if (!InTypesFile && !Before &&
      (!OfLibrary || SM.isInSystemHeader(New->getLocation())))
    return false;
  // Believed only from a types file, which one line marks: elsewhere it
  // would let a program annotate a library's struct however it likes (blind
  // round 5: 'char *_Owned tm_zone', then free what gmtime_r set). Taken as
  // the library's own definition, so no second error follows.
  // An anonymous struct goes by its typedef's name.
  StringRef Name = New->getName();
  if (Name.empty())
    if (const auto *TD = New->getTypedefNameForAnonDecl())
      Name = TD->getName();
  if (!InTypesFile && !Before) {
    S.SafeCDiag(New->getLocation(), "types-file")
        << ("this restatement of '" + Name + "'").str();
    return true;
  }
  ASTContext &Ctx = S.Context;
  // Field for field: the same name, the same type but for what the pointers
  // are annotated with, and the same size, so the library's layout stands.
  auto Bare = [&](QualType T) {
    return T.getDesugaredType(Ctx).getCanonicalType().getUnqualifiedType();
  };
  // A count or a pointer kind of the same size changes nothing in memory; what
  // a pointer points to must be laid out the same all the way down.
  auto SameLayout = [&](QualType A, QualType B) {
    A = Ctx.getBaseElementType(A);
    B = Ctx.getBaseElementType(B);
    if (A->isPointerType() && B->isPointerType())
      return Ctx.getTypeSize(A) == Ctx.getTypeSize(B) &&
             Ctx.hasSameBoundsSafetyPointerLayout(A->getPointeeType(),
                                                  B->getPointeeType());
    return Ctx.hasSameBoundsSafetyPointerLayout(A, B);
  };
  // A struct or union with no name, written in the field: each definition has
  // its own, so its fields are matched too.
  auto Unnamed = [&](QualType T) -> RecordDecl * {
    RecordDecl *RD = Ctx.getBaseElementType(T)->getAsRecordDecl();
    return RD && !RD->getIdentifier() && !RD->getTypedefNameForAnonDecl()
               ? RD->getDefinition()
               : nullptr;
  };
  SmallVector<std::pair<FieldDecl *, FieldDecl *>, 8> Pairs;
  SmallVector<std::pair<RecordDecl *, RecordDecl *>, 2> Records = {{Prev, New}};
  for (unsigned I = 0; I < Records.size(); ++I) {
    auto [PR, NR] = Records[I];
    auto PI = PR->field_begin(), PE = PR->field_end();
    auto NI = NR->field_begin(), NE = NR->field_end();
    for (; PI != PE && NI != NE; ++PI, ++NI) {
      QualType PT = PI->getType(), NT = NI->getType();
      if (PI->getDeclName() != NI->getDeclName() ||
          PI->isBitField() != NI->isBitField() ||
          Ctx.getTypeSize(PT) != Ctx.getTypeSize(NT) ||
          PT.getLocalQualifiers() != NT.getLocalQualifiers())
        return false;
      if (PI->isBitField() && PI->getBitWidthValue() != NI->getBitWidthValue())
        return false;
      RecordDecl *PU = Unnamed(PT), *NU = Unnamed(NT);
      if (PU && NU && PU->isUnion() == NU->isUnion() &&
          Ctx.getTypeSize(Ctx.getCanonicalTagType(PU)) ==
              Ctx.getTypeSize(Ctx.getCanonicalTagType(NU)))
        Records.push_back({PU, NU});
      else if (!SameLayout(PT, NT) || !keepsQualifiers(PT, NT) ||
               (!OfLibrary && !keepsQualifiers(NT, PT)) ||
               !Ctx.hasSimilarType(Bare(PT), Bare(NT)))
        return false;
      Pairs.push_back({*PI, *NI});
    }
    if (PI != PE || NI != NE)
      return false;
  }
  if (Before) {
    auto Text = [&](const Attr *A) {
      std::string T;
      llvm::raw_string_ostream OS(T);
      if (const auto *Inv = dyn_cast<SafeCInvariantAttr>(A))
        Inv->getCond()->printPretty(OS, nullptr, Ctx.getPrintingPolicy());
      else
        A->printPretty(OS, Ctx.getPrintingPolicy());
      return T;
    };
    auto SaysMore = [&](const Decl *P, const Decl *N) {
      return llvm::any_of(N->attrs(), [&](const Attr *A) {
        return !A->isImplicit() && llvm::none_of(P->attrs(), [&](const Attr *B) {
                 return A->getKind() == B->getKind() && Text(A) == Text(B);
               });
      });
    };
    auto Marked = [&](const NamedDecl *P, const NamedDecl *N) {
      S.SafeCDiag(P->getLocation(), "types-file-marked") << P;
      S.SafeCDiag(N->getLocation(), "types-file-note-marked") << P;
    };
    for (auto [PR, NR] : Records) {
      const ASTRecordLayout &PL = Ctx.getASTRecordLayout(PR);
      const ASTRecordLayout &NL = Ctx.getASTRecordLayout(NR);
      if (PL.getSize() != NL.getSize() ||
          PL.getAlignment() != NL.getAlignment() ||
          !llvm::all_of(llvm::seq(PL.getFieldCount()), [&](unsigned I) {
            return PL.getFieldOffset(I) == NL.getFieldOffset(I);
          }))
        return false;
      if (SaysMore(PR, NR))
        Marked(PR, NR);
    }
    for (auto [P, N] : Pairs)
      if (Unnamed(N->getType())
              ? SaysMore(P, N)
              : (isMarked(S.DropAutoNullTerminated(N->getType())) ||
                 N->hasAttrs()) &&
                    !sameText(S, P, N))
        Marked(P, N);
    return true;
  }
  if (SourceLocation Use = firstUseInProgram(S, Prev); Use.isValid()) {
    S.SafeCDiag(New->getLocation(), "types-file-late") << Name.str();
    S.SafeCDiag(Use, "types-file-note-late") << Name.str();
    return true;
  }
  // A field the types file marks '_Unchecked' is state the library manages:
  // the struct is not copied (memory round 13, z_stream t = s).
  if (OfLibrary && llvm::any_of(Pairs, [](auto PN) {
        QualType T = PN.second->getType();
        return T->isAnyPointerType() && safec::pointerKind(T) == "unchecked";
      }))
    Prev->addAttr(AnnotateAttr::CreateImplicit(Ctx, "safec_nocopy", nullptr, 0));
  FieldRebinder R(S);
  for (auto [P, N] : Pairs)
    R.Map[N] = P;
  // What a declaration says beside its type: 'struct _View', '_Tagged_by',
  // '_When', '_Guarded_by', '_Invariant'.
  auto AddMarks = [&](Decl *P, const Decl *N) {
    for (const Attr *A : N->attrs()) {
      const auto *Note = dyn_cast<AnnotateAttr>(A);
      if ((Note && Note->getAnnotation().starts_with("safec_")) ||
          isa<CapabilityAttr>(A)) {
        P->addAttr(A->clone(Ctx));
      } else if (const auto *Inv = dyn_cast<SafeCInvariantAttr>(A)) {
        const ExprResult Cond = R.TransformExpr(Inv->getCond());
        if (Cond.isInvalid())
          return false;
        P->addAttr(::new (Ctx) SafeCInvariantAttr(Ctx, *A, Cond.get()));
      } else if (isa<GuardedByAttr, PtGuardedByAttr>(A)) {
        SmallVector<Expr *, 1> Locks;
        for (Expr *E : isa<GuardedByAttr>(A)
                           ? cast<GuardedByAttr>(A)->args()
                           : cast<PtGuardedByAttr>(A)->args()) {
          const ExprResult Lock = R.TransformExpr(E);
          if (Lock.isInvalid())
            return false;
          Locks.push_back(Lock.get());
        }
        if (isa<GuardedByAttr>(A))
          P->addAttr(::new (Ctx) GuardedByAttr(Ctx, *A, Locks.data(),
                                               Locks.size()));
        else
          P->addAttr(::new (Ctx) PtGuardedByAttr(Ctx, *A, Locks.data(),
                                                 Locks.size()));
      }
    }
    return true;
  };
  for (auto [P, N] : Pairs) {
    if (!AddMarks(P, N))
      return false;
    if (P->getType() == N->getType() || Unnamed(P->getType()))
      continue;
    // The program writes each field's annotations in one place.
    if (!OfLibrary && isMarked(P->getType()) &&
        !(isMarked(N->getType()) && sameText(S, P, N))) {
      S.SafeCDiag(N->getLocation(), "types-file-marked") << P;
      S.SafeCDiag(P->getLocation(), "types-file-note-marked") << P;
      continue;
    }
    // From the type, not its source info: the bounds attributes change a
    // field's type after its source info is made.
    TypeSourceInfo *TSI =
        R.TransformType(Ctx.getTrivialTypeSourceInfo(N->getType(), N->getLocation()));
    if (!TSI)
      return false;
    P->setType(TSI->getType());
    P->setTypeSourceInfo(TSI);
    if (const auto *CAT = TSI->getType()->getAs<CountAttributedType>())
      S.AttachDependerDeclsAttr(P, CAT, /*Level=*/0);
  }
  // Every field is described now, so the ownership checker reads its
  // pointers as it does the program's own structs'.
  if (OfLibrary)
    Prev->addAttr(AnnotateAttr::CreateImplicit(Ctx, "safec_types", nullptr, 0));
  if (!llvm::all_of(Records, [&](auto PN) {
        return AddMarks(PN.first, PN.second);
      }))
    return false;
  // The restatement was checked where it is written, but not in a system
  // header.
  if (SM.isInSystemHeader(New->getLocation()))
    for (const auto &Restated : Records)
      checkSafeCPointerStorage(S, Restated.first);
  // A struct or union that holds this one was checked where it was defined,
  // without what the types file says.
  SmallVector<DeclContext *, 4> Within{Ctx.getTranslationUnitDecl()};
  while (!Within.empty())
    for (Decl *D : Within.pop_back_val()->decls())
      if (auto *RD = dyn_cast<RecordDecl>(D);
          RD && RD->isCompleteDefinition() && RD != Prev && RD != New) {
        Within.push_back(RD);
        if (llvm::any_of(RD->fields(), [&](const FieldDecl *F) {
              return RecordUse(Prev).holds(F->getType());
            }))
          checkSafeCPointerStorage(S, RD);
      }
  return true;
}

bool clang::checkSafeCUnsafeFunction(Sema &S, const FunctionDecl *F,
                                     SourceLocation Loc, ArrayRef<Expr *> Args) {
  if (!S.getLangOpts().SafeC || !F || !F->getIdentifier() || !F->isExternC() ||
      S.getSourceManager().isInSystemHeader(Loc) ||
      !safec::isLibraryFunction(S.Context, F))
    return false;
  // The header already made naming it an error that says what to use instead;
  // the call's other checks skip it. The call itself is built as usual: a
  // failed one would reach code generation, which still runs after this
  // error (round 9: z33 crashed it).
  if (F->hasAttr<UnavailableAttr>())
    return false;
  for (const UnsafeFunction &U : UnsafeFunctions)
    if (F->getName() == U.Name) {
      // With no buffer it allocates one.
      if ((U.Name == "realpath" || U.Name == "setlocale") && Args.size() == 2 &&
          Args[1]->isNullPointerConstant(S.Context, Expr::NPC_ValueDependentIsNotNull))
        return false;
      unsigned Address = U.Name == "recvfrom" ? 4 : 1;
      if ((U.Name == "accept" || U.Name == "accept4" || U.Name == "recvfrom") &&
          Address < Args.size() &&
          Args[Address]->isNullPointerConstant(
              S.Context, Expr::NPC_ValueDependentIsNotNull))
        return false;
      S.SafeCDiag(Loc, "unsafe-function") << U.Name << U.Why << U.Instead;
      S.safeC().UnsafeCalls.push_back(Loc);
      return true;
    }
  if (mayCreateWithoutMode(S, F, Args))
    S.SafeCDiag(Loc, "open-mode") << F->getName();
  else if (isUnknownLibraryCall(F) &&
           !(safec::boundsProven(S.getCurFunctionDecl()) &&
             isSafeCUndescribedLibrary(S, F)))
    S.SafeCDiag(Loc, "library-call-unknown") << F->getName();
  return false;
}

StringRef clang::safeCPointerKind(QualType T) {
  return safec::pointerKind(T);
}

namespace clang::safec {

/// The annotation of \p D named \p Name, if any.
const AnnotateAttr *getSafeCAnnotation(const Decl *D, StringRef Name) {
  for (const auto *A : D->specific_attrs<AnnotateAttr>())
    if (A->getAnnotation() == Name)
      return A;
  return nullptr;
}

/// A struct that ends in an array counted by one of its own fields.
static bool flexRecord(const RecordDecl *RD) {
  RD = RD ? RD->getDefinition() : nullptr;
  if (!RD || !RD->hasFlexibleArrayMember())
    return false;
  const FieldDecl *Last = nullptr;
  for (const FieldDecl *F : RD->fields())
    Last = F;
  return Last && (Last->getType()->getAs<CountAttributedType>() ||
                  flexRecord(Last->getType()->getAsRecordDecl()));
}
static bool flexRecord(QualType T) { return flexRecord(T->getAsRecordDecl()); }
static bool flexRecord(const DeclContext *DC) {
  return flexRecord(dyn_cast<RecordDecl>(DC));
}

/// Whether every member of a union is any bytes, so that reading one while the
/// tag names another gives a wrong number, never a forged pointer or '_Bool'.
/// checkTaggedUnions refuses the tag on any other union.
static bool isTaggable(const RecordDecl *U) {
  ASTContext &Ctx = U->getASTContext();
  return safec::isPlainData(Ctx, Ctx.getCanonicalTagType(U),
                                /*VoidIsPlain=*/true);
}

/// The tag field name of a tagged union, or "" for one that is not taggable.
StringRef taggedByName(const RecordDecl *U) {
  if (!U || !U->isUnion() || !isTaggable(U))
    return "";
  const AnnotateAttr *A = getSafeCAnnotation(U, "safec_tagged_by");
  if (!A || A->args_size() == 0)
    return "";
  if (const auto *SL =
          dyn_cast<StringLiteral>(A->args_begin()[0]->IgnoreParenImpCasts()))
    return SL->getString();
  return "";
}
StringRef taggedByName(QualType T) {
  return taggedByName(T->getAsRecordDecl());
}

/// The tag values of each member of tagged union \p U, as written in _When.
void whenValues(
    const ASTContext &Ctx, const RecordDecl *U,
    llvm::function_ref<void(const FieldDecl *, llvm::APSInt, SourceLocation)>
        Each) {
  for (const FieldDecl *M : U->fields())
    if (const AnnotateAttr *A = getSafeCAnnotation(M, "safec_when"))
      for (const Expr *V : llvm::make_range(A->args_begin(), A->args_end()))
        if (std::optional<llvm::APSInt> I = V->getIntegerConstantExpr(Ctx))
          Each(M, *I, V->getExprLoc());
}

/// A tag field: an integer field whose struct has a union tagged by it.
bool isTagField(const FieldDecl *F) {
  // An unnamed field (an anonymous union) is never a tag; without this its
  // empty name would match the empty name of a non-union sibling.
  if (F->getName().empty())
    return false;
  for (const FieldDecl *Sib : F->getParent()->fields())
    if (taggedByName(Sib->getType()) == F->getName())
      return true;
  return false;
}

} // namespace clang::safec

/// M4: each tagged union member of \p RD names a sibling integer tag, and
/// each of its members says, with distinct values, when it is live.
static bool holdsOwner(QualType T) {
  if (T->isPointerType())
    return safeCPointerKind(T) == "owned";
  if (const ArrayType *AT = T->getAsArrayTypeUnsafe())
    return holdsOwner(AT->getElementType());
  const RecordDecl *RD = T->getAsRecordDecl();
  RD = RD ? RD->getDefinition() : nullptr;
  return RD && llvm::any_of(RD->fields(), [](const FieldDecl *F) {
    return holdsOwner(F->getType());
  });
}

static void checkTaggedUnions(Sema &S, const RecordDecl *RD) {
  for (const FieldDecl *FD : RD->fields()) {
    if (const RecordDecl *U = FD->getType()->getAsRecordDecl();
        U && U->isUnion() && getSafeCAnnotation(U, "safec_tagged_by") &&
        !isTaggable(U))
      S.SafeCDiag(FD->getLocation(), "tagged-pointers");
    StringRef Tag = taggedByName(FD->getType());
    if (Tag.empty())
      continue;
    const FieldDecl *TagField = nullptr;
    for (const FieldDecl *F : RD->fields())
      if (F->getName() == Tag)
        TagField = F;
    if (!TagField) {
      S.SafeCDiag(FD->getLocation(), "tag-field-missing") << Tag;
      continue;
    }
    if (!TagField->getType()->isIntegralOrEnumerationType())
      S.SafeCDiag(TagField->getLocation(), "tag-field-type") << Tag;
    const RecordDecl *U = FD->getType()->getAsRecordDecl();
    for (const FieldDecl *M : U->fields())
      if (!getSafeCAnnotation(M, "safec_when"))
        S.SafeCDiag(M->getLocation(), "when-missing") << M;
    llvm::SmallVector<std::pair<llvm::APSInt, const FieldDecl *>, 8> Seen;
    whenValues(S.Context, U,
               [&](const FieldDecl *M, llvm::APSInt V, SourceLocation L) {
                 for (auto &[W, Owner] : Seen)
                   if (llvm::APSInt::isSameValue(W, V) && Owner != M)
                     S.SafeCDiag(L, "when-duplicate")
                         << toString(V, 10) << Owner << M;
                 Seen.push_back({V, M});
               });
  }
}

/// A call through a pointer knows only the pointer's type, so a function may
/// be stored only in one that makes the same promises.
void clang::checkSafeCFunctionConversion(Sema &S, QualType Dst,
                                         const Expr *Src) {
  QualType ST = Src->getType();
  if (ST->isFunctionPointerType())
    ST = ST->getPointeeType();
  if (!Dst->isFunctionPointerType())
    return;
  const auto *DP = Dst->getPointeeType()->getAs<FunctionProtoType>();
  const auto *SP = ST->getAs<FunctionProtoType>();
  if (!DP || !SP || DP->getNumParams() != SP->getNumParams() ||
      S.getSourceManager().isInSystemHeader(Src->getExprLoc()))
    return;
  // What ends a string is part of what the callee does with it.
  auto Ends = [&](QualType T) {
    const auto *VT = T->getAs<ValueTerminatedType>();
    return VT ? toString(VT->getTerminatorValue(S.Context), 10) : std::string();
  };
  if (Ends(DP->getReturnType()) != Ends(SP->getReturnType())) {
    S.SafeCDiag(Src->getExprLoc(), "fn-promise") << "the result" << Dst;
    return;
  }
  for (unsigned I = 0, N = DP->getNumParams(); I != N; ++I)
    if (safec::promise(S.Context, DP->getParamType(I)) !=
            safec::promise(S.Context, SP->getParamType(I)) ||
        Ends(DP->getParamType(I)) != Ends(SP->getParamType(I))) {
      S.SafeCDiag(Src->getExprLoc(), "fn-promise")
          << ("parameter " + std::to_string(I + 1)) << Dst;
      return;
    }
  if (safec::promise(S.Context, DP->getReturnType()) !=
      safec::promise(S.Context, SP->getReturnType())) {
    S.SafeCDiag(Src->getExprLoc(), "fn-promise") << "the result" << Dst;
    return;
  }
  // A caller passes null where the pointer's type allows it, and tests a result
  // only where that type says it may be null.
  auto MayBeNull = [](QualType T) {
    return T->getNullability() == NullabilityKind::Nullable;
  };
  // The library functions that can be stored ('fn-library-pointer') take null,
  // and the allocators return it, whatever their header says.
  const auto *DRE = dyn_cast<DeclRefExpr>(Src->IgnoreParenCasts());
  const auto *FD = DRE ? dyn_cast<FunctionDecl>(DRE->getDecl()) : nullptr;
  bool Library =
      FD && S.getSourceManager().isInSystemHeader(FD->getLocation());
  for (unsigned I = 0, N = DP->getNumParams(); I != N && !Library; ++I)
    if (MayBeNull(DP->getParamType(I)) && !MayBeNull(SP->getParamType(I))) {
      S.SafeCDiag(Src->getExprLoc(), "fn-null-param")
          << std::to_string(I + 1) << Dst;
      return;
    }
  QualType Result = SP->getReturnType();
  if (Result->isAnyPointerType() && !MayBeNull(DP->getReturnType()) &&
      (Library || MayBeNull(Result)))
    S.SafeCDiag(Src->getExprLoc(), "fn-null-result") << Dst;
}

/// How the source spells it: 'safec_in_pool_of' is '_In_pool_of'.
static std::string annotationName(StringRef Name) {
  Name.consume_front("safec_");
  return "_" + Name.substr(0, 1).upper() + Name.drop_front().str();
}

void clang::checkSafeCTypeAnnotation(Sema &S, StringRef Name, QualType T,
                                     SourceLocation Loc) {
  if (T->isDependentType())
    return;
  if (!T->isAnyPointerType() && !T->isBlockPointerType()) {
    S.SafeCDiag(Loc, "annotation-place")
        << annotationName(Name) << "a pointer, right after its '*'";
    return;
  }
  // Only one is read (safec::pointerKind), and which one depends on the order.
  if (StringRef Has = safeCPointerKind(T); !Has.empty())
    S.SafeCDiag(Loc, "annotation-two") << annotationName(Has)
                                       << annotationName(Name);
}

/// The same for the annotations of declarations. Each is read in one place, so
/// anywhere else the author believes in a rule that is not checked.
static void checkAnnotationPlaces(Sema &S, const Decl *D) {
  // How a function's bounds are checked has one answer. Each of these would
  // drop the ones after it.
  if (const auto *FD = dyn_cast<FunctionDecl>(D);
      FD && !S.getSourceManager().isInSystemHeader(FD->getLocation())) {
    static constexpr std::pair<StringRef, StringRef> Modes[] = {
        {"safec_no_bounds_checks", "_No_bounds_checks"},
        {"safec_bounds_unproven", "__bounds_unproven"},
        {"safec_bounds_proven", "__bounds_proven"}};
    StringRef Used;
    for (const auto &[Annotation, Name] : Modes) {
      if (llvm::none_of(FD->specific_attrs<AnnotateAttr>(),
                        [&](const AnnotateAttr *A) {
                          return A->getAnnotation() == Annotation;
                        }))
        continue;
      if (Used.empty()) {
        Used = Name;
        continue;
      }
      // Not SafeCDiag: '_No_bounds_checks' comes with '__unsafe', which would
      // silence it, and '__unsafe' does not say which of the two is meant.
      S.Diag(FD->getLocation(),
             S.getDiagnostics().getDiagnosticIDs()->getCustomDiagID(
                 DiagnosticIDs::CustomDiagDesc(
                     diag::Severity::Error,
                     safeCDiagText(S, safeCDiagInfo("bounds-modes")),
                     DiagnosticIDs::CLASS_ERROR)))
          << FD << Name << Used;
      break;
    }
  }
  for (const auto *A : D->specific_attrs<AnnotateAttr>()) {
    StringRef N = A->getAnnotation();
    if (A->isImplicit() || !N.starts_with("safec_") ||
        S.getSourceManager().isInSystemHeader(A->getLocation()))
      continue;
    const auto *RD = dyn_cast<RecordDecl>(D);
    const auto *FD = dyn_cast<FunctionDecl>(D);
    const auto *Field = dyn_cast<FieldDecl>(D);
    StringRef Place;
    if (N == "safec_view" || N == "safec_private") {
      if (!RD || RD->isUnion())
        Place = "a struct";
    } else if (N == "safec_tagged_by") {
      if (!RD || !RD->isUnion())
        Place = "a union: 'union _Tagged_by(kind) { ... }'";
    } else if (N == "safec_when") {
      if (!Field || !getSafeCAnnotation(Field->getParent(), "safec_tagged_by"))
        Place = "a member of a '_Tagged_by' union";
    } else if (N == "safec_until_next_call" || N == "safec_zeroed") {
      if (!FD || !FD->getReturnType()->isAnyPointerType())
        Place = "a function that returns a pointer";
    } else if (N == "safec_send") {
      const auto *P = dyn_cast<ParmVarDecl>(D);
      // A pointer that is not '_Owned' is SentBorrow's, which says more.
      if (!P || !P->getType()->isAnyPointerType())
        Place = "an '_Owned' parameter";
    }
    if (!Place.empty())
      S.SafeCDiag(A->getLocation(), "annotation-place")
          << annotationName(N) << Place;
  }
  const auto *VD = dyn_cast<ValueDecl>(D);
  if (!VD || VD->isImplicit() || VD->getType().isNull() ||
      !(isa<FunctionDecl, VarDecl, FieldDecl>(VD)) ||
      S.getSourceManager().isInSystemHeader(VD->getLocation()))
    return;
  QualType T = isa<FunctionDecl>(VD) ? cast<FunctionDecl>(VD)->getReturnType()
                                     : VD->getType();
  if (StringRef K = safeCPointerKind(T);
      !isa<ParmVarDecl>(VD) && (K == "empties" || K == "resets_pool"))
    S.SafeCDiag(VD->getLocation(), "annotation-place")
        << annotationName(K) << "a parameter";
  if (StringRef By = safec::ownedBy(T);
      !By.empty() && S.Context.getTranslationUnitDecl()
                         ->lookup(&S.Context.Idents.get(By))
                         .empty())
    S.SafeCDiag(VD->getLocation(), "owned-by-unknown") << By;
}

void clang::checkSafeCPointerStorage(Sema &S, Decl *D) {
  auto *RD = dyn_cast<RecordDecl>(D);
  if (!RD || S.getSourceManager().isInSystemHeader(D->getLocation()))
    return;
  for (const FieldDecl *FD : RD->fields())
    if (flexRecord(S.Context.getBaseElementType(FD->getType())))
      S.SafeCDiag(FD->getLocation(), "flex-nested")
          << S.Context.getBaseElementType(FD->getType());
  checkTaggedUnions(S, RD);
  if (RD->isUnion() && std::distance(RD->field_begin(), RD->field_end()) > 1)
    for (const FieldDecl *FD : RD->fields()) {
      if (getSafeCAnnotation(FD, "safec_when") == nullptr &&
          holdsOwner(FD->getType()))
        S.SafeCDiag(FD->getLocation(), "owned-in-union") << FD;
      if (const RecordDecl *Inv = safeCInvariantIn(S.Context, FD->getType()))
        S.SafeCDiag(FD->getLocation(), "invariant-union")
            << FD << S.Context.getCanonicalTagType(Inv);
    }
}

/// The field or variable an lvalue names directly (x, s.f, p->f), if any.
static const ValueDecl *namedStorage(const Expr *E) {
  E = safec::peel(E);
  if (const auto *DRE = dyn_cast<DeclRefExpr>(E))
    return DRE->getDecl();
  if (const auto *ME = dyn_cast<MemberExpr>(E))
    return ME->getMemberDecl();
  return nullptr;
}

/// A member of a tagged union that holds pointers in some member, named by
/// \p E (a member access), or null. Its address must not be taken: a later
/// tag change would let the pointer read another member's bytes.
static const FieldDecl *pointerUnionMember(const ASTContext &Ctx,
                                           const Expr *E, StringRef &Tag) {
  const auto *ME = dyn_cast<MemberExpr>(E->IgnoreParens());
  const auto *F = ME ? dyn_cast<FieldDecl>(ME->getMemberDecl()) : nullptr;
  const RecordDecl *U = F ? F->getParent() : nullptr;
  if (!U)
    return nullptr;
  // `t.u.m.x`, `t.u.m[i].x`: part of member m.
  if (!U->isUnion() || taggedByName(U).empty()) {
    if (ME->isArrow())
      return nullptr;
    const Expr *B = ME->getBase()->IgnoreParenImpCasts();
    while (const auto *ASE = dyn_cast<ArraySubscriptExpr>(B))
      B = ASE->getBase()->IgnoreParenImpCasts();
    return pointerUnionMember(Ctx, B, Tag);
  }
  Tag = taggedByName(U);
  if (Tag.empty())
    return nullptr;
  for (const FieldDecl *M : U->fields())
    if (!safec::isPlainData(const_cast<ASTContext &>(Ctx), M->getType(),
                            /*VoidIsPlain=*/true))
      return F;
  return nullptr;
}

namespace {
class PointerKindChecker : public RecursiveASTVisitor<PointerKindChecker> {
  Sema &S;

  static bool isPrivateRecord(const RecordDecl *RD) {
    return llvm::any_of(RD->specific_attrs<AnnotateAttr>(),
                        [](const AnnotateAttr *A) {
                          return A->getAnnotation() == "safec_private";
                        });
  }

public:
  // The function body being checked, if any (null for global initializers).
  const Stmt *Body = nullptr;
  const FunctionDecl *Fn = nullptr; // the function whose body this is
  explicit PointerKindChecker(Sema &S, const Stmt *Body = nullptr)
      : S(S), Body(Body) {}

  /// A call that may free or change memory: one given a pointer it may write
  /// through, or an owner. (A global holds no pointer that can end.)
  static bool mayChange(const CallExpr *C) {
    const FunctionDecl *F = C->getDirectCallee();
    if (unsigned ID = C->getBuiltinCallee();
        ID == Builtin::BI__builtin_object_size ||
        ID == Builtin::BI__builtin_dynamic_object_size)
      return false; // evaluates nothing
    QualType CT = C->getCallee()->getType();
    const auto *FT = F ? F->getType()->getAs<FunctionProtoType>()
                     : CT->isFunctionPointerType()
                           ? CT->getPointeeType()->getAs<FunctionProtoType>()
                           : nullptr;
    if (!FT)
      return true;
    for (unsigned I = 0; I < C->getNumArgs(); ++I) {
      QualType T = I < FT->getNumParams() ? FT->getParamType(I)
                                          : C->getArg(I)->getType();
      if (T->isRecordType() ||
          (T->isAnyPointerType() && !T->getPointeeType().isConstQualified() &&
           !T->isFunctionPointerType()))
        return true;
    }
    return false;
  }
  struct Effects : RecursiveASTVisitor<Effects> {
    bool Call = false, PointerSet = false;
    bool VisitCallExpr(CallExpr *C) {
      Call |= mayChange(C);
      return true;
    }
    bool VisitBinaryOperator(BinaryOperator *B) {
      if (B->isAssignmentOp())
        PointerSet |= !B->getLHS()->getType()->isArithmeticType();
      return true;
    }
    bool VisitUnaryOperator(UnaryOperator *U) {
      if (U->isIncrementDecrementOp())
        PointerSet |= U->getType()->isAnyPointerType();
      return true;
    }
    bool VisitOpaqueValueExpr(OpaqueValueExpr *O) {
      return !O->getSourceExpr() || TraverseStmt(O->getSourceExpr());
    }
  };
  struct PointerReads : RecursiveASTVisitor<PointerReads> {
    bool Memory = false, Variable = false;
    bool VisitImplicitCastExpr(ImplicitCastExpr *C) {
      if (C->getCastKind() == CK_LValueToRValue && C->getType()->isAnyPointerType()) {
        const Expr *L = C->getSubExpr()->IgnoreParens();
        const auto *D = dyn_cast<DeclRefExpr>(L);
        const auto *V = D ? dyn_cast<VarDecl>(D->getDecl()) : nullptr;
        (V && V->hasLocalStorage() ? Variable : Memory) = true;
      }
      return true;
    }
    bool VisitOpaqueValueExpr(OpaqueValueExpr *O) {
      return !O->getSourceExpr() || TraverseStmt(O->getSourceExpr());
    }
  };
  /// E is an already-evaluated value bounds safety made, or a field of it.
  static bool onOpaqueValue(const Expr *E) {
    E = E->IgnoreParenCasts();
    while (const auto *ME = dyn_cast<MemberExpr>(E))
      E = ME->getBase()->IgnoreParenCasts();
    return isa<OpaqueValueExpr>(E);
  }
  /// A reads pointers; B must not change them.
  void checkOrder(const Expr *A, const Expr *B, SourceLocation L) {
    Effects E;
    E.TraverseStmt(const_cast<Expr *>(B));
    if (!E.Call && !E.PointerSet)
      return;
    PointerReads P;
    P.TraverseStmt(const_cast<Expr *>(A));
    if ((P.Memory && (E.Call || E.PointerSet)) || (P.Variable && E.PointerSet))
      S.SafeCDiag(L, "order");
  }

  /// The counted pointer or count an assignment sets, and the variable its
  /// struct is reached from.
  struct GroupPart {
    const ValueDecl *Set = nullptr;
    const VarDecl *Base = nullptr;
  };
  static bool countLinked(const ValueDecl *A, const ValueDecl *B) {
    for (int I = 0; I < 2; ++I, std::swap(A, B))
      if (const auto *CAT = A->getType()->getAs<CountAttributedType>())
        for (const TypeCoupledDeclRefInfo &D : CAT->getCoupledDecls())
          if (D.getDecl() == B)
            return true;
    return false;
  }
  static const Expr *assigned(const Stmt *St) {
    const auto *E = dyn_cast<Expr>(St);
    E = E ? E->IgnoreParenImpCasts() : nullptr;
    if (const auto *B = dyn_cast_or_null<BinaryOperator>(E))
      return B->isAssignmentOp() ? B->getLHS()->IgnoreParens() : nullptr;
    if (const auto *U = dyn_cast_or_null<UnaryOperator>(E))
      return U->isIncrementDecrementOp() ? U->getSubExpr()->IgnoreParens() : nullptr;
    return nullptr;
  }
  /// The statement as written, inside what bounds safety wraps a group in.
  static const Stmt *written(const Stmt *St) {
    while (true) {
      if (const auto *EC = dyn_cast<ExprWithCleanups>(St))
        St = EC->getSubExpr();
      else if (const auto *M = dyn_cast<MaterializeSequenceExpr>(St))
        St = M->getWrappedExpr();
      else if (const auto *B = dyn_cast<BoundsCheckExpr>(St))
        St = B->getGuardedExpr();
      else if (const auto *P = dyn_cast<ParenExpr>(St))
        St = P->getSubExpr();
      else
        return St;
    }
  }
  static GroupPart groupPart(const Stmt *St) {
    GroupPart G;
    const Expr *L = assigned(written(St));
    const auto *ME = dyn_cast_or_null<MemberExpr>(L);
    const auto *DRE = dyn_cast_or_null<DeclRefExpr>(L);
    const ValueDecl *D = ME ? ME->getMemberDecl() : DRE ? DRE->getDecl() : nullptr;
    if (!D || !(D->hasAttr<DependerDeclsAttr>() ||
                D->getType()->getAs<CountAttributedType>()))
      return G;
    G.Set = D;
    const Expr *B = L;
    while (const auto *M = dyn_cast<MemberExpr>(B))
      B = M->getBase()->IgnoreParenImpCasts();
    if (const auto *R = dyn_cast<DeclRefExpr>(B))
      G.Base = dyn_cast<VarDecl>(R->getDecl());
    return G;
  }
  static void flatten(const Stmt *St, SmallVectorImpl<const Stmt *> &Out) {
    const auto *E = dyn_cast_or_null<Expr>(written(St));
    if (const auto *B = E ? dyn_cast<BinaryOperator>(E->IgnoreParens()) : nullptr;
        B && B->getOpcode() == BO_Comma) {
      flatten(B->getLHS(), Out);
      flatten(B->getRHS(), Out);
    } else {
      Out.push_back(St);
    }
  }
  bool VisitCompoundStmt(CompoundStmt *CS) {
    SmallVector<const Stmt *, 8> Body;
    for (const Stmt *St : CS->body())
      flatten(St, Body);
    checkGroups(Body);
    return true;
  }
  llvm::DenseSet<SourceLocation> Between;
  void checkGroups(ArrayRef<const Stmt *> Body) {
    for (size_t I = 0; I < Body.size(); ++I) {
      GroupPart A = groupPart(Body[I]);
      if (!A.Set)
        continue;
      for (size_t J = I + 1; J < Body.size() && assigned(written(Body[J])); ++J) {
        GroupPart B = groupPart(Body[J]);
        if (!B.Set || !countLinked(A.Set, B.Set))
          continue;
        for (size_t K = I + 1; K < J; ++K) {
          if (groupPart(Body[K]).Set)
            continue;
          const Expr *L = assigned(written(Body[K]));
          if (Between.insert(L->getExprLoc()).second)
            S.SafeCDiag(L->getExprLoc(), "count-group-between");
        }
      }
    }
  }

  /// `s->h = z`, `&s->h`, where a count `__counted_by(h.n)` is inside h.
  void checkNestedCount(const Expr *E, bool Address = false) {
    const auto *ME = dyn_cast<MemberExpr>(E->IgnoreParens());
    if (Address && ME && ME->getType()->isIntegralOrEnumerationType() &&
        ME->getMemberDecl()->hasAttr<DependerDeclsAttr>())
      S.SafeCDiag(E->getExprLoc(), "count-address") << ME->getMemberDecl();
    // `s->h.n = k`, where the count is h.n.
    for (const auto *B = ME ? dyn_cast<MemberExpr>(ME->getBase()->IgnoreParens())
                            : nullptr;
         B; B = dyn_cast<MemberExpr>(B->getBase()->IgnoreParens()))
      if (B->getType()->isRecordType() &&
          B->getMemberDecl()->hasAttr<DependerDeclsAttr>() &&
          flexRecord(B->getMemberDecl()->getDeclContext()))
        S.SafeCDiag(E->getExprLoc(), "nested-count") << B->getMemberDecl();
    if (ME && ME->getType()->isRecordType() &&
        ME->getMemberDecl()->hasAttr<DependerDeclsAttr>())
      S.SafeCDiag(E->getExprLoc(), "nested-count") << ME->getMemberDecl();
  }
  /// '{ 1, g }': an element of a braced list is copied with no read of it
  /// as a whole in the tree (round 3: t25, t61, t63, t66, t67, t70, t127).
  /// (The tree walk sees the list as written; the copies, as reads of whole
  /// values, are in its semantic form.)
  llvm::SmallPtrSet<const InitListExpr *, 8> SeenLists;
  bool VisitInitListExpr(InitListExpr *ILE) {
    const InitListExpr *Sem =
        ILE->isSyntacticForm() && ILE->getSemanticForm() ? ILE->getSemanticForm() : ILE;
    if (!SeenLists.insert(Sem).second)
      return true;
    checkListCopies(Sem);
    return true;
  }
  /// Every element, also in the lists the compiler builds when braces are left
  /// out or a designator has several steps (round 4: u61, u62, u78).
  void checkListCopies(const InitListExpr *L, unsigned Depth = 0) {
    if (!L || Depth > 16)
      return;
    // A '_Private' struct's fields are also set by a braced list or compound
    // literal ('{ .run = fake }'), with no member expression (Fable review
    // 2026-12-01, t3c). Fields the list leaves out are zeroed, as by '= {}'.
    if (const RecordDecl *RD = L->getType()->getAsRecordDecl();
        RD && isPrivateRecord(RD)) {
      for (const FieldDecl *F : RD->fields()) {
        const unsigned Slot = safec::initIndex(F);
        const Expr *I = !F->isUnnamedBitField() && Slot < L->getNumInits()
                            ? L->getInit(Slot)
                            : nullptr;
        if (I && !isa<ImplicitValueInitExpr>(I)) {
          S.SafeCDiag(I->getBeginLoc(), "private-field") << F << RD;
          break;
        }
      }
    }
    for (const Expr *I : L->inits()) {
      if (!I)
        continue;
      const Expr *E = I->IgnoreParens();
      if (const auto *Sub = dyn_cast<InitListExpr>(E)) {
        if (SeenLists.insert(Sub).second)
          checkListCopies(Sub, Depth + 1);
        continue;
      }
      if (const auto *U = dyn_cast<DesignatedInitUpdateExpr>(E)) {
        if (const auto *Sub = U->getUpdater(); Sub && SeenLists.insert(Sub).second)
          checkListCopies(Sub, Depth + 1);
        E = U->getBase()->IgnoreParens();
      }
      const auto *C = dyn_cast<ImplicitCastExpr>(E);
      if (C && C->getCastKind() == CK_LValueToRValue && safec::holdsSync(S.Context, C->getType()))
        S.SafeCDiag(I->getExprLoc(), "sync-copy") << C->getType();
    }
  }
  /// Set, an assignment or a step of LHS, changes a counted pointer or its
  /// count: its struct must be reached through a plain variable.
  void checkGroupBase(const Expr *Set, const Expr *LHS, SourceLocation Loc) {
    const auto *ME = dyn_cast<MemberExpr>(LHS->IgnoreParens());
    if (ME && (ME->getMemberDecl()->hasAttr<DependerDeclsAttr>() ||
               ME->getType()->getAs<CountAttributedType>()) &&
        !groupPart(Set).Base)
      S.SafeCDiag(Loc, "count-group-base");
  }
  bool VisitBinaryOperator(BinaryOperator *BO) {
    if (BO->isAssignmentOp()) {
      markWritten(BO->getLHS());
      allowThreadVariable(BO->getLHS());
    }
    if (BO->getOpcode() == BO_Assign && safec::holdsSync(S.Context, BO->getLHS()->getType()))
      S.SafeCDiag(BO->getExprLoc(), "sync-copy") << BO->getLHS()->getType();
    else if (BO->getOpcode() == BO_Assign &&
             safec::holdsUnchecked(S.Context, BO->getLHS()->getType()))
      S.SafeCDiag(BO->getExprLoc(), "unchecked-copy") << BO->getLHS()->getType();
    // (Not the sums bounds safety makes of values it already has, such as
    // p->a + p->n for the upper bound of a counted flexible array, where p is
    // a call result evaluated once.)
    if (BO->isAdditiveOp() && BO->getType()->isAnyPointerType() &&
        !onOpaqueValue(BO->getLHS()) && !onOpaqueValue(BO->getRHS())) {
      checkOrder(BO->getLHS(), BO->getRHS(), BO->getOperatorLoc());
      checkOrder(BO->getRHS(), BO->getLHS(), BO->getOperatorLoc());
    }
    if (BO->isAssignmentOp() &&
        BO->getLHS()->getType()->isPointerTypeWithBounds())
      checkOrder(BO->getLHS(), BO->getRHS(), BO->getOperatorLoc());
    if (BO->isAssignmentOp())
      checkGroupBase(BO, BO->getLHS(), BO->getOperatorLoc());
    if (BO->getOpcode() == BO_Comma) {
      SmallVector<const Stmt *, 4> Body;
      flatten(BO, Body);
      checkGroups(Body);
    }
    if (BO->isAssignmentOp())
      checkNestedCount(BO->getLHS());
    if (BO->isCompoundAssignmentOp())
      if (const auto *ME = dyn_cast<MemberExpr>(BO->getLHS()->IgnoreParens()))
        if (const auto *F = dyn_cast<FieldDecl>(ME->getMemberDecl());
            F && isTagField(F))
          S.SafeCDiag(BO->getOperatorLoc(), "tag-address") << F;
    return true;
  }

  /// v*printf takes its arguments on trust: allowed only to forward a checked
  /// function's own, once.
  void checkVaList(const CallExpr *Call, const FunctionDecl *F) {
    const auto *FA = F->getAttr<FormatAttr>();
    if (!FA || FA->getFirstArg() != 0 || !F->getIdentifier() ||
        !safec::isLibraryFunction(S.Context, F))
      return;
    bool Takes = false;
    for (const ParmVarDecl *P : F->parameters())
      Takes |= S.Context.hasSameUnqualifiedType(
                   P->getType(), S.Context.getBuiltinVaListType()) ||
               P->getType().getAsString().find("va_list") != std::string::npos;
    if (!Takes)
      return;
    const FunctionDecl *Cur = S.getCurFunctionDecl();
    const auto *Own = Cur ? Cur->getAttr<FormatAttr>() : nullptr;
    const auto *DRE =
        FA->getFormatIdx() <= int(Call->getNumArgs())
            ? dyn_cast<DeclRefExpr>(safec::peel(
                  Call->getArg(FA->getFormatIdx() - 1)))
            : nullptr;
    bool Ok = Own && Own->getFirstArg() > 0 && DRE &&
              isa<ParmVarDecl>(DRE->getDecl()) &&
              int(cast<ParmVarDecl>(DRE->getDecl())->getFunctionScopeIndex()) ==
                  Own->getFormatIdx() - 1;
    struct Scan : RecursiveASTVisitor<Scan> {
      Sema *S;
      SourceLocation At;
      unsigned Uses = 0;
      const ValueDecl *Fmt = nullptr;
      bool Loop = false, Ended = false, Changed = false;
      bool names(const Expr *E) {
        const auto *DRE = dyn_cast<DeclRefExpr>(E->IgnoreParenImpCasts());
        return Fmt && DRE && DRE->getDecl() == Fmt;
      }
      bool VisitUnaryOperator(UnaryOperator *U) {
        Changed |=
            (U->isIncrementDecrementOp() || U->getOpcode() == UO_AddrOf) &&
            names(U->getSubExpr());
        return true;
      }
      bool VisitBinaryOperator(BinaryOperator *B) {
        Changed |= B->isAssignmentOp() && names(B->getLHS());
        return true;
      }
      bool VisitCallExpr(CallExpr *C) {
        const FunctionDecl *FD = C->getDirectCallee();
        if (FD && FD->getIdentifier() &&
            (FD->getName().contains("va_end") ||
             FD->getName().contains("va_copy")))
          Ended |= S->getSourceManager().isBeforeInTranslationUnit(
              C->getExprLoc(), At);
        if (const auto *A = FD ? FD->getAttr<FormatAttr>() : nullptr)
          Uses += A->getFirstArg() == 0;
        return true;
      }
      bool VisitForStmt(ForStmt *) { return Loop = true; }
      bool VisitWhileStmt(WhileStmt *) { return Loop = true; }
      bool VisitDoStmt(DoStmt *) { return Loop = true; }
      bool VisitGotoStmt(GotoStmt *) { return Loop = true; }
    } Sc;
    Sc.S = &S;
    Sc.At = Call->getExprLoc();
    // The callers' arguments were checked against the format as passed.
    Sc.Fmt = DRE ? DRE->getDecl() : nullptr;
    Sc.TraverseStmt(const_cast<Stmt *>(Body));
    if (!Ok || Sc.Changed || Sc.Loop || Sc.Ended || Sc.Uses != 1)
      S.SafeCDiag(Call->getExprLoc(), "valist");
  }
  bool checkParam(const ParmVarDecl *P) {
    QualType T = P->getType();
    const auto *F = dyn_cast<FunctionDecl>(P->getDeclContext());
    bool ProverChecksTop =
        F && !F->isExternallyVisible();
    for (bool Top = true; T->isPointerType(); Top = false) {
      if (T.isRestrictQualified() && !(Top && ProverChecksTop))
        S.SafeCDiag(P->getLocation(), "restrict");
      T = T->getPointeeType();
    }
    if (T->isVariablyModifiedType())
      S.SafeCDiag(P->getLocation(), "vla-param");
    return true;
  }
  bool VisitMatrixOrVector(const Expr *Base, const Expr *Idx) {
    if (Base->IgnoreParenImpCasts()->getType()->isVectorType() &&
        [&] {
          auto V = Idx->getIntegerConstantExpr(S.Context);
          const auto *VT = Base->IgnoreParenImpCasts()
                               ->getType()
                               ->getAs<VectorType>();
          return !V || !VT || V->isNegative() || V->uge(VT->getNumElements());
        }())
      S.SafeCDiag(Idx->getExprLoc(), "vector-index");
    return true;
  }
  /// 'return s + i;' from a function whose result is a plain 'char *': the
  /// result points at one char, so the caller cannot read it as a string, and
  /// a program that does stops at run time with no compile error (usability
  /// round 2026-11-30, the one correct program accepted and then stopped).
  /// The loop _Invariant statements at the top level of a loop body, the one
  /// place one may be written.
  llvm::SmallPtrSet<const AttributedStmt *, 4> LoopInvariants;
  static bool isLoopInvariant(const Stmt *St) {
    const auto *AS = dyn_cast<AttributedStmt>(St);
    return AS && hasSpecificAttr<SafeCInvariantAttr>(AS->getAttrs());
  }
  /// The first 'continue' of the enclosing loop in St.
  static const Stmt *continueIn(const Stmt *St) {
    if (isa<ContinueStmt>(St))
      return St;
    const Stmt *Inner = nullptr;
    if (const auto *While = dyn_cast<WhileStmt>(St))
      Inner = While->getBody();
    else if (const auto *Do = dyn_cast<DoStmt>(St))
      Inner = Do->getBody();
    else if (const auto *For = dyn_cast<ForStmt>(St))
      Inner = For->getBody();
    for (const Stmt *C : St->children())
      if (const Stmt *Found = C && C != Inner ? continueIn(C) : nullptr)
        return Found;
    return nullptr;
  }
  /// The first label in St a jump from outside St could reach: a label, or a
  /// case of a switch that encloses St.
  static const Stmt *entryIn(const Stmt *St, bool InSwitch) {
    if (isa<LabelStmt>(St) || (isa<SwitchCase>(St) && !InSwitch))
      return St;
    InSwitch = InSwitch || isa<SwitchStmt>(St);
    for (const Stmt *C : St->children())
      if (const Stmt *Found = C ? entryIn(C, InSwitch) : nullptr)
        return Found;
    return nullptr;
  }
  void loopBody(const Stmt *Body) {
    const auto *CS = dyn_cast_or_null<CompoundStmt>(Body);
    if (!CS || !llvm::any_of(CS->body(), isLoopInvariant))
      return;
    const Stmt *Skip = nullptr;
    for (const Stmt *Child : CS->body()) {
      if (isLoopInvariant(Child)) {
        LoopInvariants.insert(cast<AttributedStmt>(Child));
        if (Skip) {
          S.SafeCDiag(Skip->getBeginLoc(), "contract-loop-pass") << 0;
          break;
        }
      } else if (!Skip) {
        Skip = continueIn(Child);
      }
    }
    if (const Stmt *Entry = entryIn(CS, false))
      S.SafeCDiag(Entry->getBeginLoc(), "contract-loop-pass") << 1;
  }
  bool VisitWhileStmt(WhileStmt *W) {
    loopBody(W->getBody());
    return true;
  }
  bool VisitDoStmt(DoStmt *D) {
    loopBody(D->getBody());
    return true;
  }
  bool VisitForStmt(ForStmt *F) {
    loopBody(F->getBody());
    return true;
  }
  bool VisitAttributedStmt(AttributedStmt *AS) {
    if (isLoopInvariant(AS) && !LoopInvariants.count(AS))
      S.SafeCDiag(AS->getBeginLoc(), "contract-loop-place");
    return true;
  }

  bool VisitReturnStmt(ReturnStmt *R) {
    const Expr *RV = R->getRetValue();
    if (!RV)
      return true;
    QualType T = RV->getType();
    const Expr *In = RV->IgnoreParenImpCasts();
    // A counted result ('__counted_by_or_null(n)') keeps the size, and so
    // does an 'alloc_size' allocator's.
    if (Fn && (Fn->hasAttr<AllocSizeAttr>() ||
               Fn->getReturnType()->isBoundsAttributedType()))
      return true;
    // '_Take' of a counted field is wide only to carry its count; returning
    // it moves the owner out, as returning the field itself would.
    if (const auto *CE = dyn_cast<CallExpr>(In);
        CE && CE->getBuiltinCallee() == Builtin::BI__builtin_safec_take)
      return true;
    if (T->isSinglePointerType() && !T->isBoundsAttributedType() &&
        T->getPointeeType()->isAnyCharacterType() &&
        In->getType()->isPointerTypeWithBounds())
      S.SafeCDiag(RV->getExprLoc(), "returns-one-char")
          << T->getPointeeType().getUnqualifiedType();
    return true;
  }
  /// The language Safe C has rules for. Anything else is an error: a kind of
  /// statement, expression or cast is added here only with the rules that
  /// cover it (safe-c-docs/rules.md lists them).
  bool VisitStmt(Stmt *St) {
    markTested(St);
    switch (St->getStmtClass()) {
    case Stmt::NullStmtClass:
    case Stmt::CompoundStmtClass:
    case Stmt::DeclStmtClass:
    case Stmt::IfStmtClass:
    case Stmt::SwitchStmtClass:
    case Stmt::WhileStmtClass:
    case Stmt::DoStmtClass:
    case Stmt::ForStmtClass:
    case Stmt::GotoStmtClass:
    case Stmt::ReturnStmtClass:
    case Stmt::CaseStmtClass:
    case Stmt::DefaultStmtClass:
    case Stmt::ContinueStmtClass:
    case Stmt::BreakStmtClass:
    case Stmt::LabelStmtClass:
    case Stmt::AttributedStmtClass:
    case Stmt::PredefinedExprClass:
    case Stmt::DeclRefExprClass:
    case Stmt::IntegerLiteralClass:
    case Stmt::FloatingLiteralClass:
    case Stmt::ImaginaryLiteralClass:
    case Stmt::StringLiteralClass:
    case Stmt::CharacterLiteralClass:
    case Stmt::ParenExprClass:
    case Stmt::UnaryOperatorClass:
    case Stmt::OffsetOfExprClass:
    case Stmt::UnaryExprOrTypeTraitExprClass:
    case Stmt::ArraySubscriptExprClass:
    case Stmt::CallExprClass:
    case Stmt::MemberExprClass:
    case Stmt::BinaryOperatorClass:
    case Stmt::CompoundAssignOperatorClass:
    case Stmt::ConditionalOperatorClass:
    case Stmt::BinaryConditionalOperatorClass:
    case Stmt::ImplicitCastExprClass:
    case Stmt::CStyleCastExprClass:
    case Stmt::CompoundLiteralExprClass:
    case Stmt::InitListExprClass:
    case Stmt::DesignatedInitExprClass:
    case Stmt::DesignatedInitUpdateExprClass:
    case Stmt::ImplicitValueInitExprClass:
    case Stmt::NoInitExprClass:
    case Stmt::ParenListExprClass:
    case Stmt::GenericSelectionExprClass:
    case Stmt::SourceLocExprClass:
    case Stmt::ConstantExprClass:
    case Stmt::AtomicExprClass:
    case Stmt::StmtExprClass:
    case Stmt::ChooseExprClass:
    case Stmt::GNUNullExprClass:
    case Stmt::CXXNullPtrLiteralExprClass:
    case Stmt::CXXBoolLiteralExprClass:
    case Stmt::TypeTraitExprClass:
    case Stmt::ExprWithCleanupsClass:
    case Stmt::OpaqueValueExprClass:
    case Stmt::RecoveryExprClass: // already an error
    case Stmt::EmbedExprClass:
    case Stmt::ShuffleVectorExprClass:
    case Stmt::MaterializeTemporaryExprClass: // an array in a returned struct
    case Stmt::ConvertVectorExprClass:
    // Have their own rules, which reject or check them.
    case Stmt::GCCAsmStmtClass:
    case Stmt::VAArgExprClass:
    case Stmt::BlockExprClass:
    // Made by -fbounds-safety.
    case Stmt::AssumptionExprClass:
    case Stmt::BoundsSafetyPointerPromotionExprClass:
    case Stmt::ForgePtrExprClass:
    case Stmt::GetBoundExprClass:
    case Stmt::PredefinedBoundsCheckExprClass:
    case Stmt::BoundsCheckExprClass:
    case Stmt::MaterializeSequenceExprClass:
    case Stmt::TerminatedByToIndexableExprClass:
    case Stmt::TerminatedByFromIndexableExprClass:
      break;
    default:
      // An expression built on one that already had an error can be a C++
      // dependent node even in C; the first error is the one to fix.
      if (const auto *E = dyn_cast<Expr>(St); E && E->containsErrors())
        break;
      S.SafeCDiag(St->getBeginLoc(), "not-in-safe-c") << St->getStmtClassName();
      break;
    }
    if (const auto *D = dyn_cast<DesignatedInitExpr>(St))
      for (const DesignatedInitExpr::Designator &Des : D->designators())
        // Plain data and no side effects: copying it is what the programmer
        // means. (Not isEvaluatable: it asserts on a syntactic init list.)
        if (Des.isArrayRangeDesignator() &&
            (D->getInit()->HasSideEffects(S.Context) ||
             !safec::isPlainData(S.Context, D->getInit()->getType(), true))) {
          S.SafeCDiag(D->getBeginLoc(), "range-designator");
          break;
        }
    if (const auto *C = dyn_cast<CastExpr>(St))
      switch (C->getCastKind()) {
      case CK_BitCast:
      case CK_LValueToRValue:
      case CK_NoOp:
      case CK_ArrayToPointerDecay:
      case CK_FunctionToPointerDecay:
      case CK_NullToPointer:
      case CK_IntegralToPointer: // rejected with its own message
      case CK_PointerToIntegral:
      case CK_PointerToBoolean:
      case CK_ToVoid:
      case CK_VectorSplat:
      case CK_IntegralCast:
      case CK_IntegralToBoolean:
      case CK_IntegralToFloating:
      case CK_FloatingToIntegral:
      case CK_FloatingToBoolean:
      case CK_BooleanToSignedIntegral:
      case CK_FloatingCast:
      case CK_FloatingRealToComplex:
      case CK_FloatingComplexToReal:
      case CK_FloatingComplexToBoolean:
      case CK_FloatingComplexCast:
      case CK_FloatingComplexToIntegralComplex:
      case CK_IntegralRealToComplex:
      case CK_IntegralComplexToReal:
      case CK_IntegralComplexToBoolean:
      case CK_IntegralComplexCast:
      case CK_IntegralComplexToFloatingComplex:
      case CK_AtomicToNonAtomic:
      case CK_NonAtomicToAtomic:
      case CK_BuiltinFnToFnPtr:
      case CK_BoundsSafetyPointerCast:
      case CK_Dependent:
        break;
      default:
        S.SafeCDiag(St->getBeginLoc(), "not-in-safe-c") << C->getCastKindName();
        break;
      }
    return true;
  }
  /// `atomic_store(a + i, v)`: the operation takes a plain address.
  void checkAtomicPointer(const Expr *P) {
    if (!P->getType()->isPointerType())
      return;
    P = safec::peel(P)->IgnoreParenCasts();
    if (const auto *UO = dyn_cast<UnaryOperator>(P);
        UO && UO->getOpcode() == UO_AddrOf) {
      const Expr *L = UO->getSubExpr()->IgnoreParens();
      const auto *DRE = dyn_cast<DeclRefExpr>(L);
      if (DRE && DRE->getDecl()->hasAttr<DependerDeclsAttr>())
        S.SafeCDiag(P->getExprLoc(), "count-address") << DRE->getDecl();
      if (DRE || isa<MemberExpr>(L))
        return;
      S.SafeCDiag(P->getExprLoc(), "atomic-pointer");
      return;
    }
    if (P->getType()->isArrayType() || P->getType()->isPointerTypeWithBounds() ||
        P->getType()->isBoundsAttributedType())
      S.SafeCDiag(P->getExprLoc(), "atomic-pointer");
  }
  bool VisitAtomicExpr(AtomicExpr *E) {
    // atomic_init is a plain store, not an atomic one (blind attack
    // 2026-11-29, g13); '= value' on an '_Atomic' object is atomic.
    if (E->getOp() == AtomicExpr::AO__c11_atomic_init ||
        E->getOp() == AtomicExpr::AO__opencl_atomic_init)
      S.SafeCDiag(E->getExprLoc(), "atomic-init");
    checkAtomicPointer(E->getPtr());
    if (E->getOpAsString().contains("_fetch_") &&
        E->getValueType()->isBooleanType())
      S.SafeCDiag(E->getExprLoc(), "atomic-bool-math")
          << E->getPtr()->IgnoreParenImpCasts();
    if (E->isCmpXChg())
      checkAtomicPointer(E->getVal1());
    if (E->getOpAsString().starts_with("__atomic_") ||
        E->getOpAsString().starts_with("__scoped_"))
      S.SafeCDiag(E->getExprLoc(), "builtin-unchecked-name")
          << E->getOpAsString();
    return true;
  }
  bool VisitMemberExprFields(MemberExpr *E) {
    const auto *F = dyn_cast<FieldDecl>(E->getMemberDecl());
    // (Also from a system macro: clearerr_unlocked, feof_unlocked and
    // ferror_unlocked are '(p)->_flags' with no lock: round 5, v18-v35.)
    if (F && isLibraryHandle(S.Context.getCanonicalTagType(F->getParent())))
      S.SafeCDiag(E->getExprLoc(), "library-field") << F->getParent();
    return true;
  }
  bool VisitBlockExpr(BlockExpr *E) {
    S.SafeCDiag(E->getExprLoc(), "block");
    return true;
  }
  /// The names of a '_Thread_variable' where it is read, stored to or measured:
  /// every other use of one is refused, since it could make a pointer to it.
  llvm::SmallPtrSet<const Expr *, 8> ThreadVariablesNamed;
  void allowThreadVariable(const Expr *L) {
    if (const DeclRefExpr *E = safeCThreadVariable(L))
      ThreadVariablesNamed.insert(E);
  }
  bool VisitTypeOfExprTypeLoc(TypeOfExprTypeLoc TL) {
    allowThreadVariable(TL.getUnderlyingExpr());
    return true;
  }
  bool VisitExpr(Expr *E) {
    if (E->containsErrors())
      for (const Stmt *Child : E->children())
        if (const auto *Operand = dyn_cast_or_null<Expr>(Child))
          allowThreadVariable(Operand);
    return true;
  }
  bool VisitDeclRefExpr(DeclRefExpr *E) {
    checkLibraryGlobal(E);
    collectVoid();
    if (safec::threadVariable(E->getDecl()) &&
        !ThreadVariablesNamed.contains(E))
      S.SafeCDiag(E->getExprLoc(), "thread-variable-address")
          << E->getDecl() << isa<FunctionDecl>(E->getDecl());
    const auto *F = dyn_cast<FunctionDecl>(E->getDecl());
    if (F && llvm::is_contained(S.safeC().UnsafeCalls, E->getExprLoc()))
      return true;
    // Lock requirements are not part of a pointer's type.
    if (F && !DirectCallees.contains(E) &&
        (F->hasAttr<RequiresCapabilityAttr>() ||
         F->hasAttr<AcquireCapabilityAttr>() ||
         F->hasAttr<ReleaseCapabilityAttr>() ||
         F->hasAttr<TryAcquireCapabilityAttr>()))
      S.SafeCDiag(E->getExprLoc(), "fn-library-pointer") << F;
    if (F && !DirectCallees.contains(E) &&
        llvm::any_of(F->getFirstDecl()->parameters(), [](const ParmVarDecl *P) {
          return P->getType().isRestrictQualified();
        }))
      S.SafeCDiag(E->getExprLoc(), "restrict-indirect") << F;
    if (F && !DirectCallees.contains(E) &&
        (Fn ? safec::boundsProven(Fn)
            : S.getLangOpts().getSafeCBounds() ==
                  LangOptions::SafeCBoundsMode::Proven) &&
        isSafeCUndescribedLibrary(S, F)) {
      S.SafeCDiag(E->getExprLoc(), "library-undescribed-function") << F;
      return true;
    }
    if (!F || DirectCallees.contains(E) || !F->getIdentifier() ||
        !(S.getSourceManager().isInSystemHeader(F->getLocation()) ||
          (safec::isLibraryFunction(S.Context, F) &&
           isSafeCLibcFunction(S, F))))
      return true;
    // Harmless: no pointer is written through, and no bounds are needed.
    if (llvm::is_contained({"malloc", "calloc", "free", "realloc"},
                           F->getName()))
      return true;
    bool Plain = !F->isVariadic() && !F->hasAttr<ReturnsTwiceAttr>() &&
                 F->getName() != "longjmp" && F->getName() != "_longjmp" &&
                 F->getName() != "siglongjmp";
    for (const ParmVarDecl *P : F->parameters())
      Plain &= !P->getType()->isAnyPointerType();
    if (!Plain)
      S.SafeCDiag(E->getExprLoc(), "fn-library-pointer") << F;
    return true;
  }
  llvm::SmallPtrSet<const Expr *, 16> DirectCallees;
  // `(c ? del : keep)(&s)`: the common type drops what they promise.
  bool VisitConditionalOperator(ConditionalOperator *E) {
    if (E->getType()->isFunctionPointerType()) {
      checkSafeCFunctionConversion(S, E->getType(),
                                   E->getTrueExpr()->IgnoreParenImpCasts());
      checkSafeCFunctionConversion(S, E->getType(),
                                   E->getFalseExpr()->IgnoreParenImpCasts());
    }
    return true;
  }
  bool VisitMemberExpr(MemberExpr *E) {
    VisitMemberExprFields(E);
    if (const auto *F = dyn_cast<FieldDecl>(E->getMemberDecl());
        F && F->getParent()->hasAttr<CapabilityAttr>())
      S.SafeCDiag(E->getExprLoc(), "lock-field");
    // A '_Private' struct's fields: only inside '__unsafe' (blind attack
    // 2026-11-29, g79-g81, g91: the spawner read and freed the running
    // thread's data through its handle). SafeCDiag is what lets them there.
    if (const auto *F = dyn_cast<FieldDecl>(E->getMemberDecl());
        F && isPrivateRecord(F->getParent()) &&
        // (The count of a '__counted_by(cap)' field, which the compiler reads
        // when 'mem' is used, has no location; that use of 'mem' is checked.)
        E->getExprLoc().isValid())
      S.SafeCDiag(E->getExprLoc(), "private-field") << F << F->getParent();
    if (!E->isArrow() &&
        E->getBase()->IgnoreParenImpCasts()->getType()->isAtomicType())
      S.SafeCDiag(E->getExprLoc(), "atomic-member");
    return true;
  }
  bool VisitArraySubscriptExpr(ArraySubscriptExpr *E) {
    IndexedDecay.insert(E->getBase()->IgnoreParens());
    // Outside '__unsafe' the array itself is the error (flex-no-count). In it
    // the address may be taken, as of a linker's symbol, but an element is
    // beyond the zero bytes the array is known to have: a trap every time.
    if (const auto *D =
            dyn_cast<ImplicitCastExpr>(E->getBase()->IgnoreParens());
        D && D->getCastKind() == CK_ArrayToPointerDecay &&
        D->getSubExpr()->getType()->isIncompleteArrayType() &&
        !D->getSubExpr()->getType()->isBoundsAttributedType() &&
        !D->getSubExpr()->getType()->isValueTerminatedType() &&
        !AddressTaken.contains(E) &&
        S.isInSafeCUnsafeRegion(E->getExprLoc()))
      S.Diag(E->getExprLoc(),
             S.getDiagnostics().getDiagnosticIDs()->getCustomDiagID(
                 DiagnosticIDs::CustomDiagDesc(
                     diag::Severity::Error,
                     safeCDiagText(S, safeCDiagInfo("flex-no-count-unsafe")),
                     DiagnosticIDs::CLASS_ERROR)));
    checkOrder(E->getBase(), E->getIdx(), E->getExprLoc());
    checkOrder(E->getIdx(), E->getBase(), E->getExprLoc());
    VisitMatrixOrVector(E->getBase(), E->getIdx());
    return true;
  }
  /// Conversions seen inside a direct call's argument, where the byte-write
  /// check covers them, or compared.
  llvm::SmallPtrSet<const Expr *, 16> VoidOk;
  void allowVoid(const Expr *E, bool Library = false) {
    while (E) {
      VoidOk.insert(E);
      if (Library)
        LibraryArg.insert(E);
      if (const auto *C = dyn_cast<CastExpr>(E))
        E = C->getSubExpr();
      else if (const auto *P = dyn_cast<ParenExpr>(E))
        E = P->getSubExpr();
      else if (const auto *O = dyn_cast<OpaqueValueExpr>(E))
        E = O->getSourceExpr();
      else if (const auto *M = dyn_cast<MaterializeSequenceExpr>(E))
        E = M->getWrappedExpr();
      else if (const auto *B = dyn_cast<BoundsSafetyPointerPromotionExpr>(E))
        E = B->getPointer();
      else if (const auto *BC = dyn_cast<BoundsCheckExpr>(E))
        E = BC->getGuardedExpr();
      else
        break;
    }
  }
  /// The types memory of type T is read as, for C's aliasing rule (C23
  /// 6.5.1p7): scalars, with signedness dropped, and structs, since clang also
  /// takes two structs with the same fields as different memory. Character
  /// types may read anything, so they are left out.
  void accessTypes(QualType T, llvm::SmallPtrSetImpl<const void *> &Out) {
    T = S.Context.getBaseElementType(T).getCanonicalType().getUnqualifiedType();
    if (const auto *AT = T->getAs<AtomicType>())
      return accessTypes(AT->getValueType(), Out);
    if (const auto *ED = T->getAsEnumDecl();
        ED && ED->getDefinition() && !ED->getDefinition()->getIntegerType().isNull())
      return accessTypes(ED->getDefinition()->getIntegerType(), Out);
    if (const RecordDecl *RD = T->getAsRecordDecl()) {
      llvm::SmallPtrSet<const void *, 8> Fields;
      for (const FieldDecl *F : RD->fields())
        accessTypes(F->getType(), Fields);
      Out.insert(Fields.begin(), Fields.end());
      if (!Fields.empty() && RD->isStruct())
        Out.insert(RD->getCanonicalDecl());
      return;
    }
    if (T->isAnyCharacterType() && S.Context.getTypeSize(T) == 8)
      return;
    if (T->hasSignedIntegerRepresentation() && T->isIntegerType())
      T = S.Context.getCorrespondingUnsignedType(T).getCanonicalType();
    Out.insert(T.getAsOpaquePtr());
  }
  /// Whether memory accessed as From may also be accessed as To. A struct can
  /// be read as the one type all its fields have.
  bool mayAlias(QualType From, QualType To) {
    llvm::SmallPtrSet<const void *, 8> A, B;
    accessTypes(From, A);
    accessTypes(To, B);
    if (B.empty())
      return true;
    if (const RecordDecl *RD = From->getAsRecordDecl())
      A.erase(RD->getCanonicalDecl());
    return A == B;
  }
  /// -fno-strict-aliasing: the optimizer assumes nothing from the types. (A
  /// pointer to an atomic still means that every access is atomic.)
  bool plainAlias(QualType A, QualType B) {
    auto Atomic = [&](QualType T) {
      return S.Context.getBaseElementType(T)->isAtomicType() ||
             safec::holdsSync(S.Context, T);
    };
    return S.getLangOpts().SafeCNoStrictAliasing && !Atomic(A) && !Atomic(B);
  }
  /// The member of a union that E is, or is inside of ('u.a.x', 'u.a[1]'),
  /// when another member of the union has a type that can't alias it.
  const FieldDecl *aliasedUnionMember(const Expr *E) {
    for (;;) {
      E = E->IgnoreParenImpCasts();
      if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(E)) {
        if (!ASE->getBase()->IgnoreParenImpCasts()->getType()->isArrayType())
          return nullptr;
        E = ASE->getBase();
        continue;
      }
      const auto *ME = dyn_cast<MemberExpr>(E);
      const auto *F = ME ? dyn_cast<FieldDecl>(ME->getMemberDecl()) : nullptr;
      if (!F)
        return nullptr;
      if (F->getParent()->isUnion())
        for (const FieldDecl *O : F->getParent()->fields())
          if (!S.Context.hasSameUnqualifiedType(O->getType(), F->getType()) &&
              !plainAlias(O->getType(), F->getType()) &&
              !mayAlias(O->getType(), F->getType()) &&
              !mayAlias(F->getType(), O->getType()))
            return F;
      if (ME->isArrow())
        return nullptr;
      E = ME->getBase();
    }
  }
  /// A C library function, unless the result is the pointer it was given.
  /// Compiler builtins aren't: '__builtin_launder' and '__builtin_align_up'
  /// return their argument, and '__atomic_store_n' stores it.
  bool keptByLibrary(const FunctionDecl *F, const CallExpr *Call) {
    QualType R = Call->getType();
    if (R->isPointerType() && !R->isVoidPointerType())
      return false;
    if (unsigned ID = F->getBuiltinID())
      return S.Context.BuiltinInfo.isPredefinedLibFunction(ID) ||
             S.Context.BuiltinInfo.isLibFunction(ID);
    return S.getSourceManager().isInSystemHeader(F->getLocation());
  }
  /// Arguments of functions the C library declares: their bodies are not
  /// compiled with the caller, so nothing is assumed about their accesses
  /// ('bind(s, (struct sockaddr *)&in, ...)').
  llvm::SmallPtrSet<const Expr *, 16> LibraryArg;

  // Before anything else: bounds-safety wrappers can put an argument ahead of
  // its call in the visit order.
  bool CollectedVoid = false;
  void collectVoid() {
    if (CollectedVoid)
      return;
    CollectedVoid = true;
    struct Finder : RecursiveASTVisitor<Finder> {
      PointerKindChecker *C;
      // A call whose arguments were rejected is kept as a recovery
      // expression: its callee is still called by name, not taken.
      bool VisitRecoveryExpr(RecoveryExpr *E) {
        if (!E->subExpressions().empty())
          if (const Expr *Callee = E->subExpressions()[0]->IgnoreParenImpCasts();
              isa<DeclRefExpr>(Callee) &&
              isa<FunctionDecl>(cast<DeclRefExpr>(Callee)->getDecl()))
            C->DirectCallees.insert(Callee);
        return true;
      }
      bool VisitCallExpr(CallExpr *Call) {
        const FunctionDecl *F = Call->getDirectCallee();
        if (F)
          C->DirectCallees.insert(Call->getCallee()->IgnoreParenImpCasts());
        for (unsigned I = 0, N = Call->getNumArgs(); I != N; ++I) {
          // Through a pointer, only an argument that is freed.
          QualType T = Call->getCallee()->getType();
          const auto *FT = T->isFunctionPointerType()
                               ? T->getPointeeType()->getAs<FunctionProtoType>()
                               : nullptr;
          bool Takes = FT && I < FT->getNumParams() &&
                       safeCPointerKind(FT->getParamType(I)) == "owned";
          if (F || Takes)
            C->allowVoid(Call->getArg(I), F && C->keptByLibrary(F, Call));
        }
        return true;
      }
      bool VisitBinaryOperator(BinaryOperator *BO) {
        if (BO->isComparisonOp()) {
          C->allowVoid(BO->getLHS());
          C->allowVoid(BO->getRHS());
        }
        return true;
      }
    } F;
    F.C = this;
    F.TraverseStmt(const_cast<Stmt *>(Body));
  }
  bool VisitGuardedAddress(UnaryOperator *UO) {
    if (UO->getOpcode() != UO_AddrOf)
      return true;
    collectVoid();
    const ValueDecl *D = guardedRoot(UO->getSubExpr());
    if (D && !VoidOk.contains(UO))
      S.SafeCDiag(UO->getOperatorLoc(), "guarded-address") << D->getName();
    return true;
  }
  /// The guarded variable or field E is part of: 'hits', 'table[1]',
  /// 'g.inner.v', 'table[i].v'. (Not through '->' or a pointer's '[]': that
  /// memory is not the variable's.)
  static const ValueDecl *guardedRoot(const Expr *E) {
    for (;;) {
      E = E->IgnoreParenImpCasts();
      if (const auto *DRE = dyn_cast<DeclRefExpr>(E)) {
        const ValueDecl *D = DRE->getDecl();
        return D->hasAttr<GuardedByAttr>() ? D : nullptr;
      }
      if (const auto *ME = dyn_cast<MemberExpr>(E)) {
        if (ME->getMemberDecl()->hasAttr<GuardedByAttr>())
          return ME->getMemberDecl();
        if (ME->isArrow())
          return nullptr;
        E = ME->getBase();
        continue;
      }
      if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(E)) {
        if (!ASE->getBase()->IgnoreParenImpCasts()->getType()->isArrayType())
          return nullptr;
        E = ASE->getBase();
        continue;
      }
      return nullptr;
    }
  }
  /// Array decays that are only indexed ('table[i]'): the access itself is
  /// what the lock analysis checks.
  llvm::SmallPtrSet<const Expr *, 16> IndexedDecay;
  llvm::SmallPtrSet<const Expr *, 8> AddressTaken; // x of '&x'
  bool isLibraryHandle(QualType T) {
    const RecordDecl *RD = T->getAsRecordDecl();
    return RD && S.getSourceManager().isInSystemHeader(RD->getLocation()) &&
           llvm::is_contained({"__sFILE", "_IO_FILE", "_dirdesc", "__dirstream",
                               "DIR"},
                              RD->getName());
  }
  // Arguments of 'free', which writes nothing.
  llvm::SmallPtrSet<const Expr *, 8> FlexMayConvert;
  // A type written in a cast or compound literal may hold a run-time array
  // length, which is evaluated, but neither lock checker nor the ownership
  // checker (ClangIR does not emit it) sees inside it (blind thread round
  // 13: 'hits++' and a thread spawn in '(char (*)[n])0').
  bool VisitCompoundLiteralExpr(CompoundLiteralExpr *E) {
    if (E->getTypeSourceInfo()->getType()->isVariablyModifiedType())
      S.SafeCDiag(E->getBeginLoc(), "vla-type-name");
    if (typeWrites(E->getTypeSourceInfo()->getType(), false))
      diagStaticOnlyWrite(E->getBeginLoc());
    return true;
  }
  /// A write or a jump the static bounds prover would not see. Run-time
  /// bounds keep every check, so there it is harmless.
  void diagStaticOnlyWrite(SourceLocation Loc) {
    S.SafeCDiag(Loc, "vla-type-write");
  }
  /// An expression CodeGen evaluates for T writes. With HeldChain, the sizes
  /// of the arrays T is directly made of are left out: the CFG holds them.
  bool typeWrites(QualType T, bool HeldChain) {
    while (T->isVariablyModifiedType()) {
      const Type *Ty = T.getTypePtr();
      if (isa<TypedefType, AutoType, DecltypeType>(Ty))
        return false;
      if (const auto *TE = dyn_cast<TypeOfExprType>(Ty))
        return writesIn(TE->getUnderlyingExpr());
      if (const auto *VAT = dyn_cast<VariableArrayType>(Ty);
          VAT && !HeldChain && writesIn(VAT->getSizeExpr()))
        return true;
      if (const auto *AT = dyn_cast<ArrayType>(Ty)) {
        T = AT->getElementType();
        continue;
      }
      HeldChain = false;
      if (const auto *PT = dyn_cast<PointerType>(Ty))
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
        T = T.getSingleStepDesugaredType(S.Context);
    }
    return false;
  }
  bool declTypeWrites(const Decl *D, bool HeldChain) {
    if (const auto *PVD = dyn_cast<ParmVarDecl>(D))
      return typeWrites(PVD->getOriginalType(), false);
    if (const auto *VD = dyn_cast<VarDecl>(D))
      return typeWrites(VD->getType(), HeldChain);
    const auto *TD = dyn_cast<TypedefNameDecl>(D);
    return TD && typeWrites(TD->getUnderlyingType(), HeldChain);
  }
  /// St, run where no checker looks, assigns, steps, calls, runs assembly
  /// or jumps, itself or in a type it evaluates.
  bool writesIn(const Stmt *St) {
    if (!St)
      return false;
    if (isa<CallExpr, GCCAsmStmt, MSAsmStmt, AtomicExpr, VAArgExpr, GotoStmt,
            IndirectGotoStmt, ReturnStmt, BreakStmt, ContinueStmt>(St))
      return true;
    if (const auto *BO = dyn_cast<BinaryOperator>(St);
        BO && BO->isAssignmentOp())
      return true;
    if (const auto *UO = dyn_cast<UnaryOperator>(St);
        UO && UO->isIncrementDecrementOp())
      return true;
    if (const auto *DS = dyn_cast<DeclStmt>(St);
        DS && llvm::any_of(DS->decls(), [this](const Decl *D) {
          return declTypeWrites(D, false);
        }))
      return true;
    QualType T;
    if (const auto *EC = dyn_cast<ExplicitCastExpr>(St))
      T = EC->getTypeAsWritten();
    else if (const auto *CL = dyn_cast<CompoundLiteralExpr>(St))
      T = CL->getTypeSourceInfo()->getType();
    else if (const auto *UE = dyn_cast<UnaryExprOrTypeTraitExpr>(St);
             UE && UE->isArgumentType())
      T = UE->getArgumentType();
    if (!T.isNull() && typeWrites(T, false))
      return true;
    if (const auto *OVE = dyn_cast<OpaqueValueExpr>(St);
        OVE && writesIn(OVE->getSourceExpr()))
      return true;
    return llvm::any_of(St->children(),
                        [this](const Stmt *C) { return writesIn(C); });
  }
  bool VisitUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr *E) {
    if (!E->isArgumentType())
      allowThreadVariable(E->getArgumentExpr());
    if ((E->getKind() == UETT_SizeOf || E->getKind() == UETT_CountOf) &&
        S.Context.getAsVariableArrayType(E->getTypeOfArgument()) &&
        (E->isArgumentType()
             ? typeWrites(E->getArgumentType(), E->getKind() == UETT_SizeOf)
             : writesIn(E->getArgumentExpr())))
      diagStaticOnlyWrite(E->getBeginLoc());
    return true;
  }
  bool VisitTypedefNameDecl(TypedefNameDecl *TD) {
    if (declTypeWrites(TD, true))
      diagStaticOnlyWrite(TD->getLocation());
    return true;
  }
  void checkContractConversion(const CastExpr *C) {
    if (C->getCastKind() == CK_ToVoid ||
        C->getCastKind() == CK_PointerToBoolean)
      return;
    auto FunctionOf = [](QualType Q) -> const FunctionProtoType * {
      Q = Q.getCanonicalType().getUnqualifiedType();
      if (const auto *A = dyn_cast<AtomicType>(Q.getTypePtr()))
        Q = A->getValueType().getCanonicalType();
      if (Q->isPointerType())
        Q = Q->getPointeeType();
      return Q->getAs<FunctionProtoType>();
    };
    const auto *From = FunctionOf(C->getSubExpr()->getType());
    if (!From || From->getExtraAttributeInfo().SafeCPre.empty())
      return;
    const auto *To = FunctionOf(C->getType());
    if (To && To->getExtraAttributeInfo().hasSafeCContract())
      return;
    S.SafeCDiag(C->getExprLoc(), "contract-pre-convert");
  }
  // offsetof with a run-time array index crashes ClangIR (round 13).
  bool VisitOffsetOfExpr(OffsetOfExpr *E) {
    for (unsigned I = 0, N = E->getNumExpressions(); I != N; ++I)
      if (!E->getIndexExpr(I)->isIntegerConstantExpr(S.Context))
        S.SafeCDiag(E->getBeginLoc(), "offsetof-index");
    return true;
  }
  bool VisitCastExpr(CastExpr *C) {
    checkContractConversion(C);
    if (C->getCastKind() == CK_LValueToRValue || C->getCastKind() == CK_ToVoid)
      allowThreadVariable(C->getSubExpr());
    if (const auto *EC = dyn_cast<ExplicitCastExpr>(C);
        EC && EC->getTypeAsWritten()->isVariablyModifiedType())
      S.SafeCDiag(C->getBeginLoc(), "vla-type-name");
    // '__unsafe' code reads a non-null pointer without the null check, to test
    // it: that is what an '__unsafe' around the read is for.
    if (C->getCastKind() == CK_LValueToRValue && !S.getLangOpts().CPlusPlus &&
        safec::readIsNullChecked(S.Context, C->getSubExpr()))
      S.noteSafeCUnsafeRegionUsed(C->getExprLoc());
    if (const auto *EC = dyn_cast<ExplicitCastExpr>(C);
        EC && typeWrites(EC->getTypeAsWritten(), false))
      diagStaticOnlyWrite(C->getBeginLoc());
    // An array field of a packed struct decays to a pointer that may not be
    // aligned for its element (memory round 10; '&s.x' is caught where clang
    // warns). Any packed struct or field on the way counts.
    if (C->getCastKind() == CK_ArrayToPointerDecay)
      if (const auto *ME =
              dyn_cast<MemberExpr>(C->getSubExpr()->IgnoreParens())) {
        QualType Elt = S.Context.getBaseElementType(ME->getType());
        bool Packed = false;
        for (const MemberExpr *M = ME; M;
             M = dyn_cast<MemberExpr>(M->getBase()->IgnoreParenImpCasts())) {
          const auto *FD = dyn_cast<FieldDecl>(M->getMemberDecl());
          Packed |= FD && (FD->hasAttr<PackedAttr>() ||
                           FD->getParent()->hasAttr<PackedAttr>() ||
                           FD->getParent()->hasAttr<MaxFieldAlignmentAttr>());
        }
        if (Packed && !Elt->isIncompleteType() &&
            !S.Context.getTypeAlignInChars(Elt).isOne())
          S.SafeCDiag(C->getBeginLoc(), "packed-member-addr")
              << ME->getMemberDecl()
              << cast<FieldDecl>(ME->getMemberDecl())->getParent();
      }
    // malloc, calloc and realloc align only to max_align_t: a type that needs
    // more is misaligned there (memory round 10, aligned(256)). From
    // 'void *' only, where those results come from.
    if (C->getType()->isPointerType() && C->getSubExpr()->getType()->isPointerType() &&
        C->getSubExpr()->getType()->getPointeeType()->isVoidType() &&
        !C->getType()->getPointeeType()->isIncompleteType() &&
        !C->getType()->getPointeeType()->isFunctionType() &&
        // '(void *)0', which is what NULL is, points at nothing.
        !C->getSubExpr()->isNullPointerConstant(
            S.Context, Expr::NPC_ValueDependentIsNotNull) &&
        S.Context.getTypeAlignInChars(C->getType()->getPointeeType()) >
            S.Context.toCharUnitsFromBits(
                S.Context.getTargetInfo().getNewAlign()))
      S.SafeCDiag(C->getBeginLoc(), "over-aligned") << C->getType()->getPointeeType();
    // 'arena_alloc(a, size, 1)' for a type that needs more than 1.
    if (const auto *Call =
            dyn_cast<CallExpr>(C->getSubExpr()->IgnoreParenImpCasts());
        Call && C->getType()->isPointerType() &&
        !C->getType()->getPointeeType()->isIncompleteType() &&
        !C->getType()->getPointeeType()->isFunctionType())
      if (const FunctionDecl *FD = Call->getDirectCallee())
        if (const auto *AA = FD->getAttr<AllocAlignAttr>();
            AA && AA->getParamIndex().getASTIndex() < Call->getNumArgs()) {
          QualType To = C->getType()->getPointeeType();
          const int64_t Need = S.Context.getTypeAlignInChars(To).getQuantity();
          const Expr *Arg = Call->getArg(AA->getParamIndex().getASTIndex());
          while (const auto *OVE =
                     dyn_cast<OpaqueValueExpr>(Arg->IgnoreParenImpCasts()))
            Arg = OVE->getSourceExpr();
          auto A = Arg->getIntegerConstantExpr(S.Context);
          if (Need > 1 && (!A || A->isNegative() || A->ult(Need)))
            S.SafeCDiag(C->getBeginLoc(), "alloc-align")
                << To.getUnqualifiedType() << unsigned(Need);
        }
    // '(T)f' stores f in a T as an assignment does. Only the ownership checker
    // refuses the cast itself, and a file may be compiled without it.
    if (isa<ExplicitCastExpr>(C) && C->getType()->isFunctionPointerType())
      checkSafeCFunctionConversion(S, C->getType(),
                                   C->getSubExpr()->IgnoreParenImpCasts());
    QualType FromT = C->getSubExpr()->getType(), ToT = C->getType();
    if (FromT->isPointerType() && ToT->isPointerType()) {
      const bool Same = S.Context.hasSameUnqualifiedType(
          FromT->getPointeeType(), ToT->getPointeeType());
      if (!Same && flexRecord(FromT->getPointeeType()) &&
          !FlexMayConvert.count(C) && !ToT->getPointeeType().isConstQualified())
        S.SafeCDiag(C->getExprLoc(), "flex-bytes") << FromT->getPointeeType();
      if (const auto *CS = dyn_cast<CStyleCastExpr>(C);
          CS && CS->getLParenLoc() == CS->getRParenLoc() && !Same &&
          !FromT->isVoidPointerType() && !ToT->isVoidPointerType())
        for (QualType T : {ToT->getPointeeType(), FromT->getPointeeType()})
          if (T->getAsTagDecl() && T->isIncompleteType())
            S.SafeCDiag(C->getExprLoc(), "cast-incomplete") << T;
      if (!Same && flexRecord(ToT->getPointeeType()) &&
          !FromT->isVoidPointerType() &&
          C->getCastKind() != CK_NullToPointer)
        S.SafeCDiag(C->getExprLoc(), "flex-cast") << ToT->getPointeeType();
      if (ToT->getPointeeType()->isVariablyModifiedType() &&
          !FromT->getPointeeType()->isVariablyModifiedType() &&
          C->getCastKind() != CK_ArrayToPointerDecay)
        S.SafeCDiag(C->getExprLoc(), "vla-pointer") << ToT;
      if (ToT->isFunctionPointerType() && FromT->isFunctionPointerType())
        if (ToT->getPointeeType()->castAs<FunctionType>()->getNoReturnAttr() &&
            !FromT->getPointeeType()->castAs<FunctionType>()->getNoReturnAttr())
          S.SafeCDiag(C->getExprLoc(), "fn-promise") << "'noreturn'" << ToT;
    }
    // memset(&g, ...) of a struct holding atomics or a lock (r33, r34, r96).
    if (QualType From = C->getSubExpr()->getType();
        From->isPointerType() && C->getType()->isPointerType() &&
        safec::holdsSync(S.Context, From->getPointeeType()) &&
        !S.Context.hasSameUnqualifiedType(From->getPointeeType(),
                                          C->getType()->getPointeeType()) &&
        !FreedArgs.contains(C))
      S.SafeCDiag(C->getExprLoc(), "sync-copy") << From->getPointeeType();
    if (QualType From = C->getSubExpr()->getType();
        From->isPointerType() &&
        // (An array of them too: round 4, u48-u54.)
        S.Context.getBaseElementType(From->getPointeeType())->isAtomicType() &&
        C->getType()->isPointerType() &&
        !C->getType()->getPointeeType()->isAtomicType() &&
        (!C->getType()->isVoidPointerType() || !FreedArgs.contains(C)))
      S.SafeCDiag(C->getExprLoc(), "atomic-cast");
    // `FILE *f = malloc(...)`: nothing but the library makes a FILE.
    if (C->getType()->isPointerType() &&
        isLibraryHandle(C->getType()->getPointeeType()) &&
        C->getSubExpr()->getType()->isVoidPointerType() &&
        !C->getSubExpr()->isNullPointerConstant(
            S.Context, Expr::NPC_ValueDependentIsNotNull))
      S.SafeCDiag(C->getExprLoc(), "free-handle")
          << C->getType()->getPointeeType();
    collectVoid();
    QualType To = C->getType();
    // (Bytes from the allocator, through void, are aligned for anything.)
    if (QualType F = C->getSubExpr()->getType();
        C->getCastKind() == CK_BitCast && To->isPointerType() &&
        F->isPointerType() && !F->isVoidPointerType() &&
        !To->isVoidPointerType() && !To->isFunctionPointerType() &&
        !To->getPointeeType()->isIncompleteType() &&
        !F->getPointeeType()->isIncompleteType() &&
        S.Context.getTypeAlignInChars(To->getPointeeType()) >
            S.Context.getTypeAlignInChars(F->getPointeeType()))
      S.SafeCDiag(C->getExprLoc(), "cast-align")
          << To->getPointeeType() << F->getPointeeType();
    // One error is enough: 'memcpy' is the fix for both.
    else if (QualType F = C->getSubExpr()->getType();
        // (With no cast, only a warning, which a flag turns off.)
        (isa<ExplicitCastExpr>(C) || C->getCastKind() == CK_BitCast) &&
        To->isPointerType() && F->isPointerType() &&
        !C->getSubExpr()->isNullPointerConstant(
            S.Context, Expr::NPC_ValueDependentIsNotNull) &&
        !LibraryArg.contains(C)) {
      QualType FP = F->getPointeeType(), TP = To->getPointeeType();
      if (!FP->isVoidType() && !TP->isVoidType() && !FP->isFunctionType() &&
          !TP->isFunctionType() && !FP->isIncompleteType() &&
          !TP->isIncompleteType() &&
          safec::isPlainData(S.Context, FP, true) &&
          safec::isPlainData(S.Context, TP, true) &&
          !S.Context.hasSameUnqualifiedType(FP, TP) && !plainAlias(FP, TP) &&
          !mayAlias(FP, TP) &&
          // (Two structs of one name are 'can treat memory as the wrong type'.)
          (isa<ExplicitCastExpr>(C) || !FP->isRecordType() ||
           !TP->isRecordType()))
        S.SafeCDiag(C->getExprLoc(), "cast-alias")
            << FP.getUnqualifiedType() << TP.getUnqualifiedType();
    }
    if (!To->isVoidPointerType() || To->getPointeeType().isConstQualified() ||
        VoidOk.contains(C))
      return true;
    QualType From = C->getSubExpr()->getType();
    if (!From->isPointerType() || From->isVoidPointerType() ||
        From->isFunctionPointerType())
      return true;
    // A pointer to nothing (null) or to pointer-free data is harmless.
    QualType T = From->getPointeeType();
    if (!safec::isPlainData(S.Context, T, /*VoidIsPlain=*/true)) {
      S.SafeCDiag(C->getExprLoc(), T->getAsTagDecl() && T->isIncompleteType()
                                       ? "cast-incomplete"
                                       : "void-over-pointers")
          << T;
      noteSafeCInvariantBytes(S, C->getExprLoc(), T);
    }
    return true;
  }

  bool VisitVarDecl(VarDecl *VD) {
    if (VD->hasAttr<FormatAttr>())
      S.SafeCDiag(VD->getLocation(), "format-pointer");
    if (declTypeWrites(VD, true))
      diagStaticOnlyWrite(VD->getLocation());
    if (VD->isLocalVarDecl() &&
        S.Context.getAsVariableArrayType(VD->getType())) {
      // Leaving its block also gives back what 'alloca' took in it.
      SawVLA = VD->getLocation();
      if (SawAlloca.isValid())
        S.SafeCDiag(SawAlloca, "alloca");
    }
    if (VD->getType()->isPointerType() && !isa<ParmVarDecl>(VD) &&
        VD->getType()->getPointeeType()->isVariablyModifiedType())
      S.SafeCDiag(VD->getLocation(), "vla-pointer") << VD->getType();
    if (isLibraryHandle(VD->getType()))
      S.SafeCDiag(VD->getLocation(), "library-field") << VD->getType();
    if (const auto *VLA = S.Context.getAsVariableArrayType(VD->getType());
        VLA && VD->isLocalVarDecl() &&
        !safec::isPlainData(S.Context, VLA->getElementType(), true)) {
      S.SafeCDiag(VD->getLocation(), "vla-pointers") << VLA->getElementType();
      noteSafeCInvariantBytes(S, VD->getLocation(), VLA->getElementType());
    }
    if (VD->hasLocalStorage() && !isa<ParmVarDecl>(VD) && !VD->getInit())
      if (const RecordDecl *RD = safeCInvariantIn(S.Context, VD->getType()))
        S.SafeCDiag(VD->getLocation(), "invariant-uninit")
            << VD->getName() << S.Context.getCanonicalTagType(RD);
    if (const Expr *Init = VD->getInit();
        Init && safeCInvariantIn(S.Context, VD->getType())) {
      SmallVector<const Stmt *, 16> Work{Init};
      while (!Work.empty()) {
        const Stmt *St = Work.pop_back_val();
        if (!St)
          continue;
        if (const auto *DRE = dyn_cast<DeclRefExpr>(St);
            DRE && DRE->getDecl() == VD) {
          S.SafeCDiag(DRE->getExprLoc(), "invariant-self-init")
              << VD->getName();
          break;
        }
        llvm::append_range(Work, St->children());
      }
      HasInvariantLocal |= VD->hasLocalStorage();
    }
    return true;
  }

  bool HasInvariantLocal = false;
  void checkSetAgain() {
    if (!HasInvariantLocal)
      return;
    for (const VarDecl *VD : safec::setAgainByGoto(Body))
      if (safeCInvariantIn(S.Context, VD->getType()))
        S.SafeCDiag(VD->getLocation(), "invariant-set-again") << VD->getName();
  }

  bool VisitSwitchStmt(SwitchStmt *SS) {
    // M4 rule 4: a switch on a union's tag handles every tag value.
    const auto *ME = dyn_cast<MemberExpr>(SS->getCond()->IgnoreParenImpCasts());
    const auto *TagField = ME ? dyn_cast<FieldDecl>(ME->getMemberDecl()) : nullptr;
    if (!TagField)
      return true;
    llvm::SmallVector<llvm::APSInt, 8> Cases;
    for (const SwitchCase *C = SS->getSwitchCaseList(); C;
         C = C->getNextSwitchCase()) {
      if (isa<DefaultStmt>(C))
        return true;
      if (const auto *CS = dyn_cast<CaseStmt>(C))
        if (std::optional<llvm::APSInt> V =
                CS->getLHS()->getIntegerConstantExpr(S.Context))
          Cases.push_back(*V);
    }
    for (const FieldDecl *F : TagField->getParent()->fields()) {
      if (taggedByName(F->getType()) != TagField->getName())
        continue;
      auto Require = [&](llvm::APSInt V, std::string Name) {
        for (const llvm::APSInt &C : Cases)
          if (llvm::APSInt::isSameValue(C, V))
            return;
        S.SafeCDiag(SS->getSwitchLoc(), "switch-not-exhaustive")
            << TagField->getName() << Name;
      };
      // An enum tag's every enumerator is a variant, with or without a member
      // holding data (Rust's unit variants); an integer tag's variants are
      // the values its members name.
      if (const auto *ET = TagField->getType()->getAs<EnumType>()) {
        for (const EnumConstantDecl *E :
             ET->getDecl()->getDefinitionOrSelf()->enumerators())
          Require(E->getInitVal(), E->getName().str());
      } else {
        whenValues(S.Context, F->getType()->getAsRecordDecl(),
                   [&](const FieldDecl *, llvm::APSInt V, SourceLocation) {
                     Require(V, toString(V, 10));
                   });
      }
      break;
    }
    return true;
  }

  /// Does E name a character of a terminated string?
  static bool inString(const Expr *E) {
    E = E->IgnoreParens();
    const Expr *P = nullptr;
    if (const auto *U = dyn_cast<UnaryOperator>(E);
        U && U->getOpcode() == UO_Deref)
      P = U->getSubExpr();
    else if (const auto *A = dyn_cast<ArraySubscriptExpr>(E))
      P = A->getBase();
    if (!P)
      return false;
    return P->getType()->isValueTerminatedType() ||
           safec::peel(P)->getType()->isValueTerminatedType();
  }
  bool VisitUnaryOperator(UnaryOperator *UO) {
    VisitUnaryOperatorWrites(UO);
    if (UO->getOpcode() == UO_AddrOf)
      AddressTaken.insert(UO->getSubExpr()->IgnoreParens());
    if (UO->isIncrementDecrementOp())
      checkGroupBase(UO, UO->getSubExpr(), UO->getOperatorLoc());
    if (UO->isIncrementDecrementOp())
      allowThreadVariable(UO->getSubExpr());
    StringRef Tag;
    if (UO->isIncrementDecrementOp() && inString(UO->getSubExpr()))
      S.SafeCDiag(UO->getOperatorLoc(), "terminator-step");
    if (UO->getOpcode() == UO_AddrOf)
      if (const auto *D = dyn_cast<DeclRefExpr>(UO->getSubExpr()->IgnoreParens());
          D && D->getDecl()->hasAttr<DependerDeclsAttr>() &&
          !isa<ParmVarDecl>(D->getDecl()))
        S.SafeCDiag(UO->getOperatorLoc(), "count-address") << D->getDecl();
    VisitGuardedAddress(UO);
    if (UO->getOpcode() == UO_AddrOf && !LibraryArg.contains(UO))
      if (const FieldDecl *M = aliasedUnionMember(UO->getSubExpr()))
        S.SafeCDiag(UO->getOperatorLoc(), "union-alias") << M;
    if (UO->getOpcode() == UO_AddrOf)
      checkNestedCount(UO->getSubExpr(), /*Address=*/true);
    if (UO->getOpcode() == UO_AddrOf) {
      const Expr *Target = UO->getSubExpr()->IgnoreParens();
      if (const auto *ASE = dyn_cast<ArraySubscriptExpr>(Target))
        Target = ASE->getBase()->IgnoreParenImpCasts();
      if (const auto *ME = dyn_cast<MemberExpr>(Target))
        if (const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
            FD && safeCIsInvariantField(S.Context, FD))
          S.SafeCDiag(UO->getOperatorLoc(), "invariant-address")
              << FD->getName();
    }
    if (UO->isIncrementDecrementOp())
      checkNestedCount(UO->getSubExpr());
    if (UO->getOpcode() == UO_AddrOf || UO->isIncrementDecrementOp())
      if (const auto *ME = dyn_cast<MemberExpr>(UO->getSubExpr()->IgnoreParens()))
        if (const auto *F = dyn_cast<FieldDecl>(ME->getMemberDecl());
            F && isTagField(F))
          S.SafeCDiag(UO->getOperatorLoc(), "tag-address") << F;
    if (UO->getOpcode() == UO_AddrOf)
      if (const FieldDecl *M = pointerUnionMember(S.Context, UO->getSubExpr(), Tag))
        S.SafeCDiag(UO->getOperatorLoc(), "tagged-member-address")
            << M << Tag << M->getName();
    return true;
  }

  SourceLocation SawAlloca, SawVLA;
  void checkOutCall(const CallExpr *Call) {
    const FunctionDecl *F = Call->getDirectCallee();
    if (!F || !F->getIdentifier())
      return;
    StringRef N = F->getName();
    N.consume_front("__builtin_");
    if (F->getBuiltinID() && N.starts_with("alloca")) {
      SawAlloca = Call->getExprLoc();
      Expr::EvalResult R;
      if (!Call->getNumArgs() || !Call->getArg(0)->EvaluateAsInt(R, S.Context) ||
          R.Val.getInt().ugt(1 << 20) || SawVLA.isValid())
        S.SafeCDiag(SawAlloca, "alloca");
      return;
    }
    // An out pointer the compiler or library writes whole: only a plain local,
    // which is not null, not out of bounds and not the count of a pointer.
    // Builtins that check their own arguments never reach the list in
    // SemaChecking.cpp.
    if (unsigned ID = F->getBuiltinID();
        ID && S.Context.BuiltinInfo.hasCustomTypechecking(ID) &&
        F->getName().starts_with("__builtin_") && !N.ends_with("_overflow") &&
        !N.starts_with("safec_") && !N.starts_with("va_") &&
        !N.starts_with("get_pointer_") &&
        !llvm::is_contained({"constant_p", "choose_expr", "classify_type",
                             "types_compatible_p", "expect", "launder",
                             "object_size", "dynamic_object_size"},
                            N) &&
        llvm::any_of(Call->arguments(), [](const Expr *A) {
          return A->getType()->isAnyPointerType() || A->getType()->isArrayType();
        }))
      S.SafeCDiag(Call->getExprLoc(), "builtin-unchecked") << F;
    if (!(F->getBuiltinID() && N.ends_with("_overflow")) &&
        !(F->isExternC() &&
          llvm::is_contained({"frexp", "frexpf", "frexpl", "modf", "modff",
                              "modfl", "remquo", "remquof", "remquol"},
                             N)))
      return;
    const Expr *Out = Call->getNumArgs()
                          ? safec::peel(
                                Call->getArg(Call->getNumArgs() - 1))
                          : nullptr;
    const auto *UO = dyn_cast_or_null<UnaryOperator>(
        Out ? Out->IgnoreParenCasts() : nullptr);
    const auto *DRE =
        UO && UO->getOpcode() == UO_AddrOf
            ? dyn_cast<DeclRefExpr>(UO->getSubExpr()->IgnoreParens())
            : nullptr;
    const auto *VD = DRE ? dyn_cast<VarDecl>(DRE->getDecl()) : nullptr;
    if (!VD || !VD->hasLocalStorage() || VD->hasAttr<DependerDeclsAttr>() ||
        !VD->getType()->isArithmeticType())
      S.SafeCDiag(Out ? Out->getExprLoc() : Call->getExprLoc(), "out-arg") << F;
  }
  /// What was written, inside what bounds safety adds.
  static const Expr *plain(const Expr *E) {
    for (;;) {
      E = safec::peel(E)->IgnoreParenCasts();
      if (const auto *P = dyn_cast<BoundsSafetyPointerPromotionExpr>(E))
        E = P->getPointer();
      else if (const auto *M = dyn_cast<MaterializeSequenceExpr>(E))
        E = M->getWrappedExpr();
      else if (const auto *B = dyn_cast<BoundsCheckExpr>(E))
        E = B->getGuardedExpr();
      else if (const auto *T = dyn_cast<TerminatedByFromIndexableExpr>(E))
        E = T->getPointer();
      else
        return E;
    }
  }
  /// The variable an array or pointer argument names.
  static const VarDecl *named(const Expr *E) {
    E = plain(E);
    const auto *D = dyn_cast<DeclRefExpr>(E);
    return D ? dyn_cast<VarDecl>(D->getDecl()) : nullptr;
  }
  /// The variable a string argument points into: 'buf', 'buf + off',
  /// '&buf[off]'. A slice reaches exactly what its array reaches, so it is
  /// judged as the array (issue 8: inih passed 'line + off').
  static const VarDecl *namedBase(const Expr *E) {
    for (;;) {
      E = plain(E);
      if (const auto *B = dyn_cast<BinaryOperator>(E);
          B && (B->getOpcode() == BO_Add || B->getOpcode() == BO_Sub)) {
        E = B->getLHS()->getType()->isPointerType() ? B->getLHS()
                                                    : B->getRHS();
        continue;
      }
      if (const auto *U = dyn_cast<UnaryOperator>(E);
          U && U->getOpcode() == UO_AddrOf)
        if (const auto *A =
                dyn_cast<ArraySubscriptExpr>(U->getSubExpr()->IgnoreParens())) {
          E = A->getBase();
          continue;
        }
      return named(E);
    }
  }
  static bool isOwner(const VarDecl *V) {
    return V->hasLocalStorage() && safeCPointerKind(V->getType()) == "owned";
  }
  /// Does everything V is set from come from locals and fresh memory, so that
  /// no global is or can reach it?
  bool onlyLocal(const VarDecl *V) {
    llvm::SmallPtrSet<const VarDecl *, 8> Seen;
    return onlyLocal(V, Seen);
  }
  bool onlyLocal(const VarDecl *V, llvm::SmallPtrSetImpl<const VarDecl *> &Seen) {
    if (!V->hasLocalStorage())
      return false;
    if (!Seen.insert(V).second)
      return true; // being looked at
    if (V->getType()->isArrayType() || isOwner(V))
      return true;
    if (isa<ParmVarDecl>(V))
      return false;
    struct From : RecursiveASTVisitor<From> {
      PointerKindChecker *C;
      llvm::SmallPtrSetImpl<const VarDecl *> *Seen;
      const VarDecl *V;
      bool Ok = true;
      bool VisitDeclRefExpr(DeclRefExpr *D) {
        if (const auto *O = dyn_cast<VarDecl>(D->getDecl()))
          if (O != V && (O->getType()->isAnyPointerType() ||
                         O->getType()->isArrayType() || O->getType()->isRecordType()))
            Ok &= C->onlyLocal(O, *Seen);
        return true;
      }
      bool VisitMemberExpr(MemberExpr *M) {
        if (M->getType()->isAnyPointerType())
          Ok = false;
        return true;
      }
      bool VisitOpaqueValueExpr(OpaqueValueExpr *O) {
        return !O->getSourceExpr() || TraverseStmt(O->getSourceExpr());
      }
    } F;
    F.C = this;
    F.Seen = &Seen;
    F.V = V;
    if (V->getInit())
      F.TraverseStmt(const_cast<Expr *>(V->getInit()));
    struct Assigns : RecursiveASTVisitor<Assigns> {
      From *F;
      bool VisitBinaryOperator(BinaryOperator *B) {
        const auto *D = dyn_cast<DeclRefExpr>(B->getLHS()->IgnoreParens());
        if (B->isAssignmentOp() && D && D->getDecl() == F->V)
          F->TraverseStmt(B->getRHS());
        return true;
      }
    } A;
    A.F = &F;
    if (Body)
      A.TraverseStmt(const_cast<Stmt *>(Body));
    return F.Ok && Body;
  }
  /// A buffer passed as a string for one call: nothing changes it in between.
  void checkStrings(const CallExpr *Call) {
    const FunctionDecl *F = Call->getDirectCallee();
    for (unsigned I = 0; I < Call->getNumArgs(); ++I) {
      const Expr *E = Call->getArg(I);
      const TerminatedByFromIndexableExpr *T = nullptr;
      for (const Expr *X = E; X && !T;) {
        T = dyn_cast<TerminatedByFromIndexableExpr>(X);
        const Expr *N = X->IgnoreParenImpCasts();
        if (const auto *O = dyn_cast<OpaqueValueExpr>(N))
          N = O->getSourceExpr();
        X = N == X ? nullptr : N;
        if (X)
          T = dyn_cast<TerminatedByFromIndexableExpr>(X);
      }
      if (!T)
        continue;
      // A string literal is const under Safe C: no other argument can change it.
      // (glibc's printf takes a plain 'const char *', so its format arrives here.)
      if (isa<StringLiteral>(T->getPointer()->IgnoreParenImpCasts()))
        continue;
      // strtol's end is in the buffer; as a string it would outlive the check.
      if (F && F->isExternC() && F->getIdentifier() &&
          (F->getName().starts_with("strto") || F->getName().starts_with("wcsto")) &&
          Call->getNumArgs() > 1) {
        const auto *U = dyn_cast<UnaryOperator>(plain(Call->getArg(1)));
        if (U && U->getOpcode() == UO_AddrOf &&
            U->getSubExpr()->getType()->isValueTerminatedType())
          S.SafeCDiag(T->getExprLoc(), "string-result");
      }
      const VarDecl *Buf = namedBase(T->getPointer());
      bool Local =
          Buf && Buf->hasLocalStorage() && Buf->getType()->isArrayType();
      bool System = safec::isLibraryFunction(S.Context, F);
      bool LibraryCharResult =
          System && Call->getType()->isAnyPointerType() &&
          !Call->getType()->isVoidPointerType() &&
          Call->getType()->getPointeeType()->isAnyCharacterType();
      if (LibraryCharResult &&
          !llvm::is_contained(
              {"strdup", "strndup", "getenv", "strcpy", "strcat"},
              F->getName()))
        S.SafeCDiag(T->getExprLoc(), "string-result");
      StringRef Kind = safeCPointerKind(Call->getType());
      // (A borrow a function returns is from its first borrowed parameter.)
      bool First = true;
      for (unsigned J = 0; F && J < I && J < F->getNumParams(); ++J) {
        QualType T = F->getParamDecl(J)->getType();
        StringRef K = safeCPointerKind(T);
        First &= !(T->isRecordType() ||
                   (T->isAnyPointerType() && K != "owned" && K != "static" &&
                    K != "unchecked"));
      }
      if (!LibraryCharResult && First && Kind != "owned" && Kind != "static" &&
          Kind != "unchecked" &&
          (Call->getType()->isValueTerminatedType() ||
           Call->getType()->isRecordType()))
        S.SafeCDiag(T->getExprLoc(), "string-result");
      for (unsigned J = 0; J < Call->getNumArgs(); ++J) {
        if (J == I)
          continue;
        const Expr *O = Call->getArg(J);
        Effects Fx;
        Fx.TraverseStmt(const_cast<Expr *>(O));
        struct Sets : RecursiveASTVisitor<Sets> {
          bool Any = false;
          bool VisitBinaryOperator(BinaryOperator *B) {
            Any |= B->isAssignmentOp();
            return true;
          }
          bool VisitUnaryOperator(UnaryOperator *U) {
            Any |= U->isIncrementDecrementOp();
            return true;
          }
        } Set;
        Set.TraverseStmt(const_cast<Expr *>(O));
        struct Calls : RecursiveASTVisitor<Calls> {
          Sema *S;
          bool Ours = false;
          bool VisitCallExpr(CallExpr *C) {
            const FunctionDecl *D = C->getDirectCallee();
            Ours |= !D || (!D->getBuiltinID() &&
                           !safec::isWrittenByLibrary(S->Context, D));
            return true;
          }
        } Cs;
        Cs.S = &S;
        Cs.TraverseStmt(const_cast<Expr *>(O));
        bool Reach = Cs.Ours && !Local && !(Buf && onlyLocal(Buf));
        if (Fx.Call || Set.Any || Reach)
          S.SafeCDiag(O->getExprLoc(), "string-alias") << "this argument";
        // (printf only reads its data.)
        if (const auto *FA = F ? F->getAttr<FormatAttr>() : nullptr;
            FA && J >= F->getNumParams() && !F->getName().contains("scanf"))
          continue;
        QualType OT = O->getType();
        // A struct passed by value, or behind a pointer even to const, carries
        // its pointer fields, and a writable one may point into the string
        // (memory round 12: a '_View' beside a '_Noescape' terminated buffer).
        {
          QualType RT = OT->isAnyPointerType() ? OT->getPointeeType() : OT;
          std::function<bool(const RecordDecl *)> Writable =
              [&](const RecordDecl *RD) {
                if (!RD || !(RD = RD->getDefinition()) ||
                    S.getSourceManager().isInSystemHeader(RD->getLocation()))
                  return false; // FILE: setvbuf, the way in, is banned
                return llvm::any_of(RD->fields(), [&](const FieldDecl *FD) {
                  QualType FT = S.Context.getBaseElementType(FD->getType());
                  if (FT->isAnyPointerType())
                    return !FT->getPointeeType().isConstQualified() &&
                           !FT->getPointeeType()->isFunctionType();
                  return Writable(FT->getAsRecordDecl());
                });
              };
          // Only a _View may hold a borrow of another buffer; any other struct
          // reaches this one only when it is where the string came from.
          const RecordDecl *ORD = RT->getAsRecordDecl();
          bool View = ORD && llvm::any_of(ORD->specific_attrs<AnnotateAttr>(),
                                          [](const AnnotateAttr *A) {
                                            return A->getAnnotation() == "safec_view";
                                          });
          auto RootVar = [](const Expr *E) -> const VarDecl * {
            for (;;) {
              E = E->IgnoreParenImpCasts();
              if (const auto *M = dyn_cast<MemberExpr>(E))
                E = M->getBase();
              else if (const auto *A = dyn_cast<ArraySubscriptExpr>(E))
                E = A->getBase();
              else if (const auto *U = dyn_cast<UnaryOperator>(E);
                       U && (U->getOpcode() == UO_Deref ||
                             U->getOpcode() == UO_AddrOf))
                E = U->getSubExpr();
              else if (const auto *D = dyn_cast<DeclRefExpr>(E))
                return dyn_cast<VarDecl>(D->getDecl());
              else
                return nullptr;
            }
          };
          const VarDecl *Root = RootVar(O),
                        *StrRoot = RootVar(T->getPointer());
          if (Writable(ORD) &&
              (View || (Root && Root == StrRoot))) {
            S.SafeCDiag(O->getExprLoc(), "string-alias") << "this argument";
            continue;
          }
        }
        QualType To = OT->isAnyPointerType() ? OT->getPointeeType() : QualType();
        if (F && J < F->getNumParams() && F->getParamDecl(J)->getType()->isAnyPointerType())
          To = F->getParamDecl(J)->getType()->getPointeeType();
        if (To.isNull() || To.isConstQualified() || To->isFunctionType())
          continue;
        const VarDecl *Other = named(O);
        bool Apart = Other && Buf && Other != Buf &&
                     ((Buf->getType()->isArrayType() && Other->getType()->isArrayType()) ||
                      (Buf->getType()->isArrayType() && Local && isa<ParmVarDecl>(Other)) ||
                      (Other->getType()->isArrayType() && Other->hasLocalStorage() &&
                       isa<ParmVarDecl>(Buf)) ||
                      (isOwner(Buf) != isOwner(Other)) ||
                      (isOwner(Buf) && isOwner(Other)));
        QualType Elem = T->getType()->getPointeeType();
        bool Bytes = To->isAnyCharacterType() || (System && To->isVoidType()) ||
                     S.Context.hasSameUnqualifiedType(To, Elem);
        if (Bytes && !Apart)
          S.SafeCDiag(O->getExprLoc(), "string-alias") << "this argument";
      }
      // A function of this program can reach a global, and what a parameter
      // points to.
      if (!System && !Local && !(Buf && onlyLocal(Buf)))
        S.SafeCDiag(T->getExprLoc(), "string-alias") << "the function";
    }
  }
  /// printf's format is written in the call; scanf writes plain variables.
  void checkFormats(const CallExpr *Call) {
    const FunctionDecl *F = Call->getDirectCallee();
    const auto *FA = F ? F->getAttr<FormatAttr>() : nullptr;
    if (!FA || FA->getFirstArg() == 0 || !FA->getFormatIdx() ||
        FA->getFormatIdx() > int(Call->getNumArgs()))
      return;
    const Expr *Fmt = plain(Call->getArg(FA->getFormatIdx() - 1));
    const auto *SL = dyn_cast<StringLiteral>(Fmt->IgnoreParenImpCasts());
    if (!SL || !SL->isOrdinary())
      S.SafeCDiag(Fmt->getExprLoc(), "printf-format");
    if (!F->getIdentifier() || !F->getName().contains("scanf"))
      return;
    for (unsigned I = FA->getFirstArg() - 1; I < Call->getNumArgs(); ++I) {
      const Expr *A = safec::peel(Call->getArg(I))->IgnoreParenImpCasts();
      const VarDecl *V = nullptr;
      if (const auto *U = dyn_cast<UnaryOperator>(A);
          U && U->getOpcode() == UO_AddrOf) {
        V = named(U->getSubExpr());
        if (V && !V->getType()->isArithmeticType())
          V = nullptr;
      } else {
        V = named(A);
        if (V && (!V->getType()->isConstantArrayType() ||
                  V->getType()->isValueTerminatedType()))
          V = nullptr;
      }
      if (!V || !V->hasLocalStorage() || V->hasAttr<DependerDeclsAttr>())
        S.SafeCDiag(A->getExprLoc(), "scanf-plain");
    }
  }
  /// What fgets or getcwd returns is the buffer, which can still be changed: it
  /// is only tested or ignored.
  llvm::SmallPtrSet<const Expr *, 8> Tested;
  llvm::SmallPtrSet<const Stmt *, 4> Values;
  void tested(const Stmt *St) {
    if (const auto *E = dyn_cast_or_null<Expr>(St); E && !Values.contains(St))
      Tested.insert(plain(E));
  }
  void markTested(const Stmt *St) {
    if (const auto *X = dyn_cast<StmtExpr>(St)) {
      if (!X->getSubStmt()->body_empty())
        Values.insert(X->getSubStmt()->body_back());
    } else if (const auto *C = dyn_cast<CompoundStmt>(St)) {
      for (const Stmt *B : C->body())
        tested(B);
    } else if (const auto *I = dyn_cast<IfStmt>(St)) {
      tested(I->getCond()), tested(I->getThen()), tested(I->getElse());
    } else if (const auto *W = dyn_cast<WhileStmt>(St)) {
      tested(W->getCond()), tested(W->getBody());
    } else if (const auto *D = dyn_cast<DoStmt>(St)) {
      tested(D->getCond()), tested(D->getBody());
    } else if (const auto *F = dyn_cast<ForStmt>(St)) {
      tested(F->getInit()), tested(F->getCond()), tested(F->getInc()),
          tested(F->getBody());
    } else if (const auto *L = dyn_cast<LabelStmt>(St)) {
      tested(L->getSubStmt());
    } else if (const auto *C = dyn_cast<SwitchCase>(St)) {
      tested(C->getSubStmt());
    } else if (const auto *Q = dyn_cast<ConditionalOperator>(St)) {
      tested(Q->getCond());
    } else if (const auto *C = dyn_cast<CStyleCastExpr>(St)) {
      if (C->getType()->isVoidType())
        tested(C->getSubExpr());
    } else if (const auto *U = dyn_cast<UnaryOperator>(St)) {
      if (U->getOpcode() == UO_LNot)
        tested(U->getSubExpr());
    } else if (const auto *B = dyn_cast<BinaryOperator>(St)) {
      if (B->isLogicalOp() || B->isEqualityOp())
        tested(B->getLHS()), tested(B->getRHS());
    }
  }
  void checkFgets(const CallExpr *C) {
    const FunctionDecl *F = C->getDirectCallee();
    if (!F || Tested.contains(C) || !F->isExternC() ||
        !C->getType()->isValueTerminatedType() ||
        !safec::isLibraryFunction(S.Context, F))
      return;
    // Any library function given a buffer to write may return it.
    for (const ParmVarDecl *P : F->parameters())
      if (P->getFunctionScopeIndex() < C->getNumArgs() &&
          !plain(C->getArg(P->getFunctionScopeIndex()))
               ->isNullPointerConstant(S.Context, Expr::NPC_ValueDependentIsNotNull) &&
          P->getType()->isAnyPointerType() &&
          P->getType()->getPointeeType()->isAnyCharacterType() &&
          !P->getType()->getPointeeType().isConstQualified() &&
          !P->getType()->isValueTerminatedType()) {
        S.SafeCDiag(C->getExprLoc(), "string-result");
        return;
      }
  }
  /// A variable the C library declares and any thread may change ('optind',
  /// 'timezone', 'h_errno', 'signgam'): the program's globals must be
  /// '_Thread_local', '_Atomic', guarded or 'const', and the library's are
  /// none of these (blind attack 2026-11-29, g14, g34, g57, g74-g77). The
  /// standard streams are set once before main.
  /// Names written, or whose address is taken (every way to write one later):
  /// marked by the operator, which the walk sees before the name.
  llvm::SmallPtrSet<const Expr *, 16> WrittenRefs;
  void markWritten(const Expr *E) {
    for (unsigned I = 0; E && I < 16; ++I) {
      E = E->IgnoreParenImpCasts();
      if (isa<DeclRefExpr>(E))
        return (void)WrittenRefs.insert(E);
      if (const auto *ME = dyn_cast<MemberExpr>(E); ME && !ME->isArrow())
        E = ME->getBase();
      else if (const auto *AS = dyn_cast<ArraySubscriptExpr>(E))
        E = AS->getBase();
      else
        return;
    }
  }
  bool VisitUnaryOperatorWrites(UnaryOperator *UO) {
    if (UO->getOpcode() == UO_AddrOf || UO->isIncrementDecrementOp())
      markWritten(UO->getSubExpr());
    return true;
  }
  void checkLibraryGlobal(const DeclRefExpr *E) {
    const auto *VD = dyn_cast<VarDecl>(E->getDecl());
    if (!VD || !VD->hasGlobalStorage() || VD->getTLSKind() ||
        !VD->getIdentifier() ||
        llvm::none_of(VD->redecls(),
                      [&](const VarDecl *R) {
                        return safec::isLibraryDeclaration(S.Context, R);
                      }) ||
        S.getSourceManager().isInSystemHeader(E->getExprLoc()))
      return;
    const VarDecl *Governing = VD;
    while (Governing &&
           Governing->isThisDeclarationADefinition() ==
               VarDecl::DeclarationOnly &&
           !safec::isWrittenByLibrary(S.Context, Governing))
      Governing = Governing->getPreviousDecl();
    if (Governing && !safec::isWrittenByLibrary(S.Context, Governing))
      return;
    QualType T = S.Context.getBaseElementType(VD->getType());
    if (T.isConstQualified() || T->isAtomicType() || T->isFunctionType())
      return;
    // (mach_task_self() reads 'mach_task_self_', set once at startup.) Read
    // only: written, or its address taken, it races (round 5: v78-v83).
    if (llvm::is_contained({"stdin", "stdout", "stderr", "__stdinp", "__stdoutp",
                            "__stderrp", "mach_task_self_"},
                           VD->getName()) &&
        !WrittenRefs.contains(E))
      return;
    S.SafeCDiag(E->getExprLoc(), "library-global") << VD;
  }
  /// '&hits' passed straight to a call is allowed: the lock analysis checks
  /// the call. But a borrow the call returns comes from its first borrowed
  /// argument, and would outlive the lock (blind attack 2026-11-29: g07 'id',
  /// g52, g64 a field of it, g85 a '_View' made from it).
  void checkGuardedResult(CallExpr *Call) {
    const FunctionDecl *F = Call->getDirectCallee();
    QualType R = Call->getType();
    const RecordDecl *RRD = R->getAsRecordDecl();
    bool Borrow = (R->isPointerType() && !R->isFunctionPointerType() &&
                   safeCPointerKind(R) != "owned" && safeCPointerKind(R) != "static" &&
                   safeCPointerKind(R) != "unchecked") ||
                  (RRD && llvm::any_of(RRD->specific_attrs<AnnotateAttr>(),
                                       [](const AnnotateAttr *A) {
                                         return A->getAnnotation() == "safec_view";
                                       }));
    if (!Borrow)
      return;
    for (unsigned I = 0, N = Call->getNumArgs(); I < N; ++I) {
      QualType PT = F && I < F->getNumParams() ? F->getParamDecl(I)->getType()
                                               : Call->getArg(I)->getType();
      if (!PT->isPointerType() || PT->isFunctionPointerType() ||
          safeCPointerKind(PT) == "owned" || safeCPointerKind(PT) == "unchecked" ||
          safeCPointerKind(PT) == "static")
        continue;
      // The first borrowed argument: what a returned borrow comes from, unless
      // the library contract says the second (bsearch: round 11, r41;
      // gmtime_r, localtime_r: round 14), the table ownership reads too.
      if (F && F->getIdentifier() && I == 0 && Call->getNumArgs() > 1 &&
          safec::libraryContract(F->getName()) == safec::Lib::InsideSecond)
        continue;
      const Expr *A = safec::peelBounds(Call->getArg(I));
      if (const auto *UO = dyn_cast<UnaryOperator>(A); UO && UO->getOpcode() == UO_AddrOf)
        A = safec::peelBounds(UO->getSubExpr());
      if (const ValueDecl *D = guardedRoot(A))
        S.SafeCDiag(Call->getArg(I)->getExprLoc(), "guarded-result") << D->getName();
      return;
    }
  }
  /// The C library's 'free', not a program's own static function of that name,
  /// which may do anything with its argument.
  bool isLibraryFree(const FunctionDecl *F) {
    return F && F->getIdentifier() && F->getName() == "free" &&
           (F->getBuiltinID() ||
            S.getSourceManager().isInSystemHeader(F->getLocation()));
  }
  /// Arguments of 'free': the one place an '_Atomic' object's address may
  /// become 'void *' (memcpy and memset would touch it without atomics:
  /// blind attack 2026-11-29, g32, g33).
  llvm::SmallPtrSet<const Expr *, 4> FreedArgs;
  /// '&hits' passed to a function that gives back the lock guarding it: the
  /// callee unlocks and keeps using the pointer (round 2: r13, r56, r86, r88).
  void checkGuardedRelease(CallExpr *Call) {
    const FunctionDecl *F = Call->getDirectCallee();
    if (!F)
      return;
    auto LockOf = [](const Expr *E) -> const Decl * {
      E = E->IgnoreParenImpCasts();
      if (const auto *U = dyn_cast<UnaryOperator>(E); U && U->getOpcode() == UO_AddrOf)
        E = U->getSubExpr()->IgnoreParenImpCasts();
      const auto *D = dyn_cast<DeclRefExpr>(E);
      return D ? D->getDecl()->getCanonicalDecl() : nullptr;
    };
    llvm::SmallPtrSet<const Decl *, 2> Released;
    for (const FunctionDecl *D : F->redecls())
      for (const auto *A : D->specific_attrs<ReleaseCapabilityAttr>())
        for (const Expr *L : A->args())
          if (const Decl *LD = LockOf(L))
            Released.insert(LD);
    if (Released.empty())
      return;
    for (const Expr *Arg : Call->arguments()) {
      const Expr *A = safec::peelBounds(Arg);
      if (const auto *UO = dyn_cast<UnaryOperator>(A); UO && UO->getOpcode() == UO_AddrOf)
        A = safec::peelBounds(UO->getSubExpr());
      const ValueDecl *G = guardedRoot(A);
      if (!G)
        continue;
      for (const auto *GA : G->specific_attrs<GuardedByAttr>())
        for (const Expr *L : GA->args())
          if (const Decl *LD = LockOf(L); LD && Released.contains(LD)) {
            S.SafeCDiag(Arg->getExprLoc(), "guarded-released") << G->getName() << F;
            return;
          }
    }
  }
  bool VisitCallExpr(CallExpr *Call) {
    checkGuardedRelease(Call);
    if (const FunctionDecl *F = Call->getDirectCallee();
        isLibraryFree(F) && Call->getNumArgs() == 1)
      for (const Expr *E = Call->getArg(0); E;) {
        FreedArgs.insert(E);
        if (const auto *CE = dyn_cast<CastExpr>(E))
          E = CE->getSubExpr();
        else if (const auto *PE = dyn_cast<ParenExpr>(E))
          E = PE->getSubExpr();
        else if (const auto *OVE = dyn_cast<OpaqueValueExpr>(E))
          E = OVE->getSourceExpr();
        else
          E = nullptr;
      }
    checkGuardedResult(Call);
    checkFgets(Call);
    if (const FunctionDecl *F = Call->getDirectCallee();
        F && F->isExternC() && F->getIdentifier() && Call->getNumArgs() > 1 &&
        (F->getName().starts_with("strto") ||
         F->getName().starts_with("wcsto")) &&
        safec::isLibraryFunction(S.Context, F) &&
        F->getParamDecl(1)->getType()->isPointerType() &&
        F->getParamDecl(1)->getType()->getPointeeType()->isPointerType() &&
        !plain(Call->getArg(1))
             ->isNullPointerConstant(S.Context, Expr::NPC_ValueDependentIsNotNull)) {
      // What the argument was before it became a 'const char *'.
      const Expr *A = plain(Call->getArg(0));
      QualType T = A->getType();
      QualType E = T->isPointerType() ? T->getPointeeType()
                   : T->isArrayType()
                       ? QualType(T->getPointeeOrArrayElementType(), 0)
                       : QualType();
      const auto *AT = T->getAsArrayTypeUnsafe();
      if (E.isNull() || E.isConstQualified() || T.isConstQualified() ||
          (AT && AT->getElementType().isConstQualified()) || isa<StringLiteral>(A))
        S.SafeCDiag(Call->getExprLoc(), "const-end") << F;
    }
    checkStrings(Call);
    checkFormats(Call);
    for (unsigned I = 0; I < Call->getNumArgs(); ++I)
      if (Call->getArg(I)->getType()->isPointerTypeWithBounds())
        for (unsigned J = 0; J < Call->getNumArgs(); ++J)
          if (J != I)
            checkOrder(Call->getArg(I), Call->getArg(J),
                       Call->getArg(I)->getExprLoc());
    if (Call->getBuiltinCallee() == Builtin::BI__builtin_safec_take &&
        Call->getNumArgs() == 1)
      if (const auto *ME = dyn_cast<MemberExpr>(Call->getArg(0)->IgnoreParens()))
        if (const auto *CAT = ME->getType()->getAs<CountAttributedType>())
          for (const TypeCoupledDeclRefInfo &D : CAT->getCoupledDecls())
            if (const auto *Dep = D.getDecl()->getAttr<DependerDeclsAttr>();
                Dep && Dep->dependerDecls_size() > 1)
              // Zero is the smallest of '__counted_by(n)', not of '(4 - n)'.
              for (const Decl *Sib : Dep->dependerDecls()) {
                const auto *V = dyn_cast<ValueDecl>(Sib);
                const auto *SC =
                    V ? V->getType()->getAs<CountAttributedType>() : nullptr;
                if (SC && !isa<DeclRefExpr>(SC->getCountExpr()->IgnoreParenImpCasts()))
                  S.SafeCDiag(Call->getExprLoc(), "take-shared-count")
                      << ME->getMemberDecl();
              }
    checkOutCall(Call);
    if (const FunctionDecl *F = Call->getDirectCallee();
        isLibraryFree(F))
      for (const Expr *A : Call->arguments())
        while (true) {
          FlexMayConvert.insert(A);
          if (const auto *PE = dyn_cast<ParenExpr>(A))
            A = PE->getSubExpr();
          else if (const auto *IC = dyn_cast<ImplicitCastExpr>(A))
            A = IC->getSubExpr();
          else
            break;
        }
    if (const FunctionDecl *F = Call->getDirectCallee();
        F && F->getBuiltinID() && F->getName().starts_with("__sync_"))
      S.SafeCDiag(Call->getExprLoc(), "builtin-unchecked-name") << F->getName();
    if (Call->getCallee()->getType()->isBlockPointerType())
      S.SafeCDiag(Call->getExprLoc(), "block");
    if (const FunctionDecl *F = Call->getDirectCallee())
      checkVaList(Call, F);
    // FILE and DIR are the library's: never freed as memory, never allocated.
    if (const FunctionDecl *F = Call->getDirectCallee();
        F && F->isExternC() && F->getIdentifier() && Call->getNumArgs() >= 1 &&
        llvm::is_contained({"free", "realloc", "reallocf"}, F->getName())) {
      QualType T = safec::peel(Call->getArg(0))
                       ->IgnoreParenCasts()
                       ->getType();
      if (T->isPointerType() && isLibraryHandle(T->getPointeeType()))
        S.SafeCDiag(Call->getExprLoc(), "free-handle") << T->getPointeeType();
    }
    return true;
  }

  bool VisitImplicitCastExpr(ImplicitCastExpr *ICE) {
    if (ICE->getCastKind() == CK_LValueToRValue &&
        ICE->getSubExpr()->getType().isVolatileQualified() &&
        safeCInvariantIn(S.Context, ICE->getType()))
      S.SafeCDiag(ICE->getExprLoc(), "invariant-volatile") << ICE->getType();
    if (ICE->getCastKind() == CK_LValueToRValue &&
        safec::holdsSync(S.Context, ICE->getType()))
      S.SafeCDiag(ICE->getExprLoc(), "sync-copy") << ICE->getType();
    // A copy of a library struct shares the state it points to, and both
    // copies get freed (memory round 13: z_stream, yaml_parser_t).
    else if (ICE->getCastKind() == CK_LValueToRValue &&
             safec::holdsUnchecked(S.Context, ICE->getType()))
      S.SafeCDiag(ICE->getExprLoc(), "unchecked-copy") << ICE->getType();
    if (ICE->getCastKind() == CK_ArrayToPointerDecay) {
      // 'struct node *p = table;' keeps a pointer into a guarded array, as
      // '&table[0]' would (review 2026-11-29: '&table[1]' got past).
      collectVoid();
      if (const ValueDecl *D = guardedRoot(ICE->getSubExpr());
          D && !IndexedDecay.contains(ICE) && !VoidOk.contains(ICE))
        S.SafeCDiag(ICE->getExprLoc(), "guarded-address") << D->getName();
      if (!IndexedDecay.contains(ICE) && !LibraryArg.contains(ICE))
        if (const FieldDecl *M = aliasedUnionMember(ICE->getSubExpr()))
          S.SafeCDiag(ICE->getExprLoc(), "union-alias") << M;
      if (const auto *ME =
              dyn_cast<MemberExpr>(ICE->getSubExpr()->IgnoreParens()))
        if (const auto *FD = dyn_cast<FieldDecl>(ME->getMemberDecl());
            FD && !IndexedDecay.contains(ICE) &&
            safeCIsInvariantField(S.Context, FD))
          S.SafeCDiag(ICE->getExprLoc(), "invariant-address") << FD->getName();
      StringRef Tag;
      if (const FieldDecl *M = pointerUnionMember(S.Context, ICE->getSubExpr(), Tag))
        S.SafeCDiag(ICE->getExprLoc(), "tagged-member-address")
            << M << Tag << M->getName();
      return true;
    }
    return true;
  }
};
} // namespace

void clang::checkSafeCPointerKindsIn(Sema &S, Stmt *Body) {
  if (Body) {
    PointerKindChecker C(S, Body);
    C.Fn = S.getCurFunctionDecl();
    if (const FunctionDecl *F = S.getCurFunctionDecl())
      for (const ParmVarDecl *P : F->parameters()) {
        C.checkParam(P);
        if (const auto *CAT = P->getType()->getAs<CountAttributedType>())
          for (const TypeCoupledDeclRefInfo &D : CAT->getCoupledDecls())
            if (D.isDeref())
              S.SafeCDiag(P->getLocation(), "count-behind");
        if (F->isMain()) {
          const auto *CAT = P->getType()->getAs<CountAttributedType>();
          const auto *N = CAT ? dyn_cast<DeclRefExpr>(CAT->getCountExpr()->IgnoreParenImpCasts()) : nullptr;
          if (CAT && (!N || N->getDecl() != F->getParamDecl(0) || P->getFunctionScopeIndex() != 1))
            S.SafeCDiag(P->getLocation(), "main-count");
        }
      }
    C.TraverseStmt(Body);
    C.checkSetAgain();
  }
}

void clang::checkSafeCPointerKindsIn(Sema &S, Decl *GlobalVar) {
  if (GlobalVar)
    PointerKindChecker(S).TraverseDecl(GlobalVar);
}

/// Whether codegen can read the count of the counted pointer \p Arg before
/// '_Take' zeroes it: a constant, a sibling field of a field, or anything in
/// scope for a variable.
static bool safeCTakeCountKnown(const Expr *Arg,
                                const CountAttributedType *CAT) {
  const auto *ME = dyn_cast<MemberExpr>(Arg->IgnoreParens());
  // Without a member access to anchor it, a count naming a field (as in
  // *(&s.p)) has no struct codegen can read it from.
  if (!ME)
    return !CAT->referencesFieldDecls();
  const Expr *Count = CAT->getCountExpr()->IgnoreParenImpCasts();
  if (isa<IntegerLiteral>(Count))
    return true;
  const auto *DRE = dyn_cast<DeclRefExpr>(Count);
  const auto *F = DRE ? dyn_cast<FieldDecl>(DRE->getDecl()) : nullptr;
  const auto *Taken = dyn_cast<FieldDecl>(ME->getMemberDecl());
  return F && Taken && F->getParent() == Taken->getParent();
}

bool clang::checkSafeCTakeBuiltin(Sema &S, CallExpr *TheCall) {
  if (S.checkArgCount(TheCall, 1))
    return true;
  Expr *Arg = TheCall->getArg(0);
  QualType T = Arg->getType();
  if (!T->isPointerType()) {
    safeCHardError(S, Arg->getExprLoc(), "take-not-pointer")
        << T << Arg->getSourceRange();
    return true;
  }
  if (Arg->isModifiableLvalue(S.Context) != Expr::MLV_Valid) {
    safeCHardError(S, Arg->getExprLoc(), "take-operand");
    return true;
  }
  // Taking leaves null behind, so the place must allow it.
  if (T->getNullability() != NullabilityKind::Nullable &&
      S.getLangOpts().NullabilitySafety) {
    const ValueDecl *D = namedStorage(Arg);
    safeCHardError(S, Arg->getExprLoc(), "take-nonnull")
        << (D ? D->getName() : "");
    return true;
  }
  // A count field belongs to the struct and is zeroed by the take, so the
  // result carries the bounds instead: a wide pointer from the count read
  // just before. A plain pointer here would be __single, and every access
  // past element 0 would trap at run time with no diagnostic.
  if (const auto *CAT = T->getAs<CountAttributedType>()) {
    T = CAT->desugar();
    if (S.getLangOpts().BoundsSafety) {
      if (!safeCTakeCountKnown(Arg, CAT)) {
        safeCHardError(S, Arg->getExprLoc(), "take-count-expr")
            << Arg->getSourceRange();
        return true;
      }
      T = S.Context.getBoundsSafetyPointerType(
          T, BoundsSafetyPointerAttributes::bidiIndexable());
    }
  }
  TheCall->setType(T.getUnqualifiedType());
  return false;
}

bool clang::checkSafeCWritesBuiltin(Sema &S, CallExpr *TheCall) {
  for (unsigned I = 0; I < TheCall->getNumArgs(); ++I) {
    ExprResult Arg = S.DefaultFunctionArrayLvalueConversion(TheCall->getArg(I));
    if (Arg.isInvalid())
      return true;
    TheCall->setArg(I, Arg.get());
  }
  TheCall->setType(S.Context.IntTy);
  return false;
}

bool clang::checkSafeCRangeBuiltin(Sema &S, CallExpr *TheCall) {
  if (S.checkArgCount(TheCall, 2))
    return true;
  for (unsigned I = 0; I < 2; ++I) {
    ExprResult Arg = S.DefaultLvalueConversion(TheCall->getArg(I));
    if (Arg.isInvalid())
      return true;
    if (!Arg.get()->getType()->isIntegralOrEnumerationType()) {
      S.Diag(Arg.get()->getExprLoc(), diag::err_typecheck_subscript_not_integer)
          << Arg.get()->getSourceRange();
      return true;
    }
    TheCall->setArg(I, Arg.get());
  }
  TheCall->setType(S.Context.IntTy);
  return false;
}

bool clang::checkSafeCTerminatedBuiltin(Sema &S, CallExpr *TheCall) {
  if (S.checkArgCount(TheCall, 1))
    return true;
  ExprResult Arg = S.DefaultFunctionArrayLvalueConversion(TheCall->getArg(0));
  if (Arg.isInvalid())
    return true;
  QualType T = Arg.get()->getType();
  const auto *DRE = dyn_cast<DeclRefExpr>(Arg.get()->IgnoreParenImpCasts());
  const ValueDecl *Named = DRE ? DRE->getDecl() : nullptr;
  bool IsResult = Named && Named->isImplicit() && Named->getIdentifier() &&
                  Named->getName() == "__safec_return";
  if (IsResult) {
    TheCall->setArg(0, Arg.get());
    TheCall->setType(S.Context.IntTy);
    return false;
  }
  if (!T->isPointerType() || T->getPointeeType()->isIncompleteType() ||
      S.Context.getTypeSizeInChars(T->getPointeeType()).getQuantity() != 1) {
    S.SafeCDiag(Arg.get()->getExprLoc(), "contract-terminated");
    return true;
  }
  TheCall->setArg(0, Arg.get());
  TheCall->setType(S.Context.IntTy);
  return false;
}

/// The kind of type in \p T (at any depth) that Safe C has no rules for, or
/// null.
static const char *unknownType(QualType T, unsigned Depth = 0) {
  if (T.isNull() || Depth > 16)
    return nullptr;
  const Type *C = T.getCanonicalType().getTypePtr();
  switch (C->getTypeClass()) {
  case Type::Builtin: {
    const auto *B = cast<BuiltinType>(C);
    // (Scalable vectors, OpenCL and other targets' types are sizeless or odd.)
    return B->isInteger() || B->isFloatingPoint() || B->isVoidType() ||
                   B->getKind() == BuiltinType::NullPtr || B->isPlaceholderType()
               ? nullptr
               : "Builtin";
  }
  case Type::Record:
  case Type::Enum:
  case Type::BitInt:
  case Type::Vector:
  case Type::ExtVector:
  case Type::FunctionNoProto: // a call through one is an error
    return nullptr;
  case Type::Complex:
    return nullptr;
  case Type::Pointer:
    return unknownType(cast<PointerType>(C)->getPointeeType(), Depth + 1);
  case Type::Atomic:
    return unknownType(cast<AtomicType>(C)->getValueType(), Depth + 1);
  case Type::ConstantArray:
  case Type::IncompleteArray:
  case Type::VariableArray:
    return unknownType(cast<ArrayType>(C)->getElementType(), Depth + 1);
  case Type::FunctionProto: {
    const auto *P = cast<FunctionProtoType>(C);
    if (const char *K = unknownType(P->getReturnType(), Depth + 1))
      return K;
    for (QualType A : P->param_types())
      if (const char *K = unknownType(A, Depth + 1))
        return K;
    return nullptr;
  }
  default:
    return C->getTypeClassName();
  }
}

/// Kinds of declarations and types that Safe C has rules for (see VisitStmt
/// for statements); anything else is an error.
// Off only for lit tests, which have no system headers to include (the driver
// refuses it).
static llvm::cl::opt<bool> SafeCRedeclared(
    "safe-c-redeclared",
    llvm::cl::desc("Safe C: reject hand-written declarations of library "
                   "functions that access memory"),
    llvm::cl::init(true));

static void checkDeclAllowed(Sema &S, const Decl *D) {
  if (S.getLangOpts().SafeC) {
    if (const auto *VD = dyn_cast<VarDecl>(D))
      checkSafeCInvariantGlobal(S, VD, /*EndOfTU=*/true);
  }
  // 'alloc_size' is checked against the body it is written on; a declaration
  // after the definition that adds or changes it would give callers bounds
  // the body never promised (blind round 7).
  // Nor may two declarations disagree, in either order: a caller between
  // them takes the earlier one's bounds (blind round 8).
  if (const auto *FD = dyn_cast<FunctionDecl>(D); FD && S.getLangOpts().SafeC)
    if (const FunctionDecl *Prev = FD->getPreviousDecl()) {
      const AllocSizeAttr *Own = nullptr, *Old = nullptr;
      for (const auto *A : FD->specific_attrs<AllocSizeAttr>())
        if (!A->isInherited())
          Own = A;
      for (const auto *A : Prev->specific_attrs<AllocSizeAttr>())
        Old = A;
      auto Same = [](ParamIdx X, ParamIdx Y) {
        return X.isValid() == Y.isValid() &&
               (!X.isValid() || X.getSourceIndex() == Y.getSourceIndex());
      };
      if (Own && Old &&
          (!Same(Own->getElemSizeParam(), Old->getElemSizeParam()) ||
           !Same(Own->getNumElemsParam(), Old->getNumElemsParam())))
        S.SafeCDiag(FD->getLocation(), "alloc-size-differs") << FD;
    }
  // A lock annotation must be on the first declaration: the address taken
  // between the two keeps the earlier, unannotated type, so calls through it
  // (or a thread started on it) run without the lock (blind thread round 12).
  // A types file states the library's contract on purpose.
  if (const auto *FD = dyn_cast<FunctionDecl>(D);
      FD && S.getLangOpts().SafeC &&
      !S.getPreprocessor().isSafeCTypesFile(FD->getLocation()) &&
      !S.getSourceManager().isInSystemHeader(FD->getLocation()))
    if (const FunctionDecl *Prev = FD->getPreviousDecl()) {
      auto Locks = [](const Attr *A) {
        return isa<RequiresCapabilityAttr, AcquireCapabilityAttr,
                   ReleaseCapabilityAttr, TryAcquireCapabilityAttr,
                   LocksExcludedAttr, AssertCapabilityAttr>(A);
      };
      // Promises codegen and the optimizer read from the latest declaration,
      // where nothing checked them against the body or the callers before
      // (model audit 2026-11-30: a later _Noreturn let -O2 drop a bounds
      // check; a later nonnull dropped a null check).
      auto Promise = [](const Attr *A) {
        return isa<NoReturnAttr, C11NoReturnAttr, CXX11NoReturnAttr, PureAttr,
                   ConstAttr, RestrictAttr, NonNullAttr, ReturnsNonNullAttr,
                   AssumeAlignedAttr, AllocAlignAttr>(A);
      };
      for (const Attr *A : FD->attrs())
        if ((Locks(A) || Promise(A)) && !A->isInherited() &&
            !A->isImplicit() &&
            llvm::none_of(Prev->attrs(), [&](const Attr *P) {
              return P->getKind() == A->getKind();
            })) {
          if (Locks(A))
            S.SafeCDiag(FD->getLocation(), "lock-annot-redecl") << FD;
          else
            S.SafeCDiag(A->getLocation(), "promise-redecl") << FD;
          break;
        }
      if (const FunctionDecl *First = FD->getFirstDecl();
          First->getNumParams() == FD->getNumParams())
        for (auto [Now, Was] : llvm::zip(FD->parameters(), First->parameters()))
          if (Now->getType().isRestrictQualified() &&
              !Was->getType().isRestrictQualified())
            S.SafeCDiag(Now->getLocation(), "promise-redecl") << FD;
    }
  if (const auto *FD = dyn_cast<FunctionDecl>(D);
      FD && !FD->isThisDeclarationADefinition() && S.getLangOpts().SafeC)
    if (const auto *A = FD->getAttr<AllocSizeAttr>(); A && !A->isInherited())
      if (const FunctionDecl *Def = FD->getDefinition();
          Def && Def != FD &&
          S.getSourceManager().isBeforeInTranslationUnit(Def->getLocation(),
                                                         FD->getLocation())) {
        const auto *DA = Def->getAttr<AllocSizeAttr>();
        auto Same = [](ParamIdx X, ParamIdx Y) {
          return X.isValid() == Y.isValid() &&
                 (!X.isValid() || X.getSourceIndex() == Y.getSourceIndex());
        };
        if (!DA || !Same(DA->getElemSizeParam(), A->getElemSizeParam()) ||
            !Same(DA->getNumElemsParam(), A->getNumElemsParam()))
          S.SafeCDiag(FD->getLocation(), "alloc-size-redecl") << FD;
      }
  if (const auto *FD = dyn_cast<FunctionDecl>(D);
      FD && !FD->isThisDeclarationADefinition()) {
    SourceManager &SM = S.getSourceManager();
    auto WritesContract = [&](const FunctionDecl *R) {
      const TypeSourceInfo *Written = R->getTypeSourceInfo();
      const auto *P =
          Written ? Written->getType()->getAs<FunctionProtoType>() : nullptr;
      return P && P->getExtraAttributeInfo().hasSafeCContract() &&
             !SM.isInSystemHeader(R->getLocation()) &&
             !S.getPreprocessor().isSafeCTypesFile(R->getLocation());
    };
    const FunctionDecl *Writer = nullptr;
    for (const FunctionDecl *R : FD->redecls())
      if (R != FD &&
          (R->isImplicit() ||
           SM.isBeforeInTranslationUnit(R->getLocation(), FD->getLocation()))) {
        if (WritesContract(FD) && safec::isLibraryDeclaration(S.Context, R))
          Writer = FD;
        else if (safec::isLibraryDeclaration(S.Context, FD) &&
                 WritesContract(R))
          Writer = R;
      }
    if (Writer)
      S.SafeCDiag(FD->getLocation(), "types-file")
          << ("this contract on '" + Writer->getName() + "'").str();
  }
  // A program's declaration of a library function is believed as its
  // contract only in a types file ('#pragma clang safe_c types'); the
  // ownership checker reads the mark. Elsewhere an annotated one is an error
  // and a plain one gives no contract.
  if (const auto *FD = dyn_cast<FunctionDecl>(D);
      FD && !FD->isThisDeclarationADefinition() &&
      !S.getSourceManager().isInSystemHeader(FD->getLocation())) {
    const FunctionDecl *Header = nullptr;
    for (const FunctionDecl *R : FD->redecls())
      if (R != FD && !R->isImplicit() &&
          S.getSourceManager().isInSystemHeader(R->getLocation()) &&
          S.getSourceManager().isBeforeInTranslationUnit(R->getLocation(),
                                                         FD->getLocation()))
        Header = R;
    if (S.getPreprocessor().isSafeCTypesFile(FD->getLocation())) {
      if (!safec::isLibraryDeclaration(S.Context, FD) &&
          FD->isExternallyVisible() && !FD->isInvalidDecl())
        S.SafeCDiag(FD->getLocation(), "types-file-alone") << FD;
    } else if (Header && SafeCRedeclared &&
               FD->getType() != FD->getPreviousDecl()->getType())
      S.SafeCDiag(FD->getLocation(), "types-file")
          << ("this declaration of '" + FD->getName() + "'").str();
  }
  if (const auto *FD = dyn_cast<FunctionDecl>(D))
    checkTypesFileOrder(S, FD);
  // Checks and struct initializers call these, by symbol name: 'static' makes
  // no difference.
  if (const auto *FD = dyn_cast<FunctionDecl>(D);
      FD && S.getLangOpts().SafeC && FD->getIdentifier() &&
      FD->isThisDeclarationADefinition() &&
      !S.getSourceManager().isInSystemHeader(FD->getLocation())) {
    bool Unsafe = S.inSafeCUnsafeParse() ||
                  S.isInSafeCUnsafeRegion(FD->getLocation());
    bool Refused = false;
    auto Replaces = [&](StringRef Key) {
      Refused = !Unsafe;
      return S.SafeCDiag(FD->getLocation(), Key) << FD;
    };
    if (safec::compilerCalls(FD->getName()) ||
        FD->getName().starts_with("__safec_"))
      Replaces("compiler-function");
    // This definition replaces the library's for the whole program, and files
    // that see only the header rely on what the header says. The names are
    // for a file that does not include it.
    else if (FD->hasExternalFormalLinkage() &&
             (// Of 'abort' or 'exit', others rely only on it never returning,
              // which is checked in the body of a noreturn function.
              (FD->isExternC() && safec::isTrustedLibraryName(FD->getName()) &&
               !(FD->isNoReturn() && safec::libraryContract(FD->getName()) ==
                                         safec::Lib::Stops)) ||
              llvm::any_of(ArrayRef<StringRef>{"_Z", "__cxa_", "__gxx_",
                                               "_Unwind_", "__assert",
                                               "__stack_chk", "__chk_fail",
                                               "pthread_"},
                           [&](StringRef P) {
                             return FD->getName().starts_with(P);
                           })))
      Replaces("library-function");
    else if (FD->hasExternalFormalLinkage())
      for (const FunctionDecl *R : FD->redecls()) {
        SourceLocation L = R->getLocation();
        // (A header marked legacy is the program's own, often while the file
        // it describes is ported.)
        if (L.isInvalid() || !S.getSourceManager().isInSystemHeader(L) ||
            S.getPreprocessor().isSafeCLegacyFile(L))
          continue;
        Replaces("system-header-function")
            << llvm::sys::path::filename(S.getSourceManager().getFilename(
                   S.getSourceManager().getExpansionLoc(L)));
        break;
      }
    const bool Stops = FD->isNoReturn() && FD->getIdentifier() &&
                       safec::libraryContract(FD->getName()) ==
                           safec::Lib::Stops;
    const FunctionDecl *Library = nullptr;
    for (const FunctionDecl *R : FD->redecls())
      if (R != FD && safec::isLibraryDeclaration(S.Context, R) &&
          !(R->isImplicit() && Stops) &&
          !S.getPreprocessor().isSafeCLegacyFile(R->getLocation()) &&
          (!Unsafe ||
           S.getSourceManager().isInSystemHeader(R->getLocation())))
        Library = R;
    if (Refused)
      Library = nullptr;
    else if (Library || S.getPreprocessor().isSafeCTypesFile(FD->getLocation()))
      S.SafeCDiag(FD->getLocation(), "library-definition") << FD;
    if (Library)
      S.SafeCDiag(Library->getLocation(), "library-note-declared");
  }
  auto MarksThreadVariable = [](const Decl *R) {
    return llvm::any_of(
        R->specific_attrs<AnnotateAttr>(), [](const AnnotateAttr *A) {
          return !A->isInherited() &&
                 A->getAnnotation() == "safec_thread_variable";
        });
  };
  if (const auto *VD = dyn_cast<NamedDecl>(D);
      VD && !VD->isInvalidDecl() && MarksThreadVariable(VD)) {
    const auto *FD = dyn_cast<FunctionDecl>(VD);
    const auto *Var = dyn_cast<VarDecl>(VD);
    const QualType T = FD ? FD->getReturnType()->getPointeeType()
                       : Var && Var->hasGlobalStorage() ? Var->getType()
                                                        : QualType();
    const bool InProgram =
        !S.getSourceManager().isInSystemHeader(VD->getLocation()) &&
        !S.getPreprocessor().isSafeCTypesFile(VD->getLocation());
    if (T.isNull() || !(T->isRealType() || (Var && T->isStructureType())))
      S.SafeCDiag(VD->getLocation(), "thread-variable-place");
    else if (const RecordDecl *Kept = safeCInvariantIn(S.Context, T))
      S.SafeCDiag(VD->getLocation(), "thread-variable-invariant")
          << S.Context.getCanonicalTagType(Kept);
    else if (InProgram && Var &&
             (Var->getTLSKind() == VarDecl::TLS_None ||
              Var->isExternallyVisible()))
      S.SafeCDiag(VD->getLocation(), "thread-variable-own") << VD;
    else if (InProgram && Var && !MarksThreadVariable(Var->getFirstDecl()))
      S.SafeCDiag(VD->getLocation(), "thread-variable-first") << VD;
    else if (InProgram && FD)
      S.SafeCDiag(VD->getLocation(), "types-file")
          << ("'_Thread_variable' on '" + VD->getName() + "'").str();
    else if (!InProgram && llvm::none_of(VD->redecls(), [&](const Decl *R) {
               return safec::isLibraryDeclaration(S.Context,
                                                  cast<ValueDecl>(R));
             }))
      S.SafeCDiag(VD->getLocation(), "types-file-alone") << VD;
  }
  if (const auto *FD = dyn_cast<FunctionDecl>(D);
      FD && SafeCRedeclared && FD->getIdentifier() && FD->isExternC() &&
      !S.getSourceManager().isInSystemHeader(FD->getLocation())) {
    // The header's declaration says how much these access; one written by hand
    // says whatever it likes.
    static const llvm::StringSet<> Memory = {
        "memcpy", "memmove", "memset", "memcmp", "memchr", "bzero", "bcopy",
        "strlen", "strcpy", "strncpy", "strcat", "strncat", "strcmp", "strncmp",
        "strchr", "strrchr", "strstr", "strlcpy", "strlcat"};
    auto Bounded = [](QualType T) {
      return T->isBoundsAttributedType() || T->isPointerTypeWithBounds();
    };
    bool Marked = Bounded(FD->getReturnType()) ||
                  llvm::any_of(FD->parameters(), [&](const ParmVarDecl *P) {
                    return Bounded(P->getType());
                  });
    // safec.h's own annotated redeclarations (for C libraries that do not
    // annotate themselves, glibc and musl) are not a user's. The driver
    // includes it by full path, so it is not found as a system header.
    const FunctionDecl *Prev = FD->getPreviousDecl();
    std::function<bool(const Expr *, const Expr *)> SameCount =
        [&](const Expr *A, const Expr *B) {
          A = A->IgnoreParenImpCasts();
          B = B->IgnoreParenImpCasts();
          if (const auto *DA = dyn_cast<DeclRefExpr>(A)) {
            const auto *DB = dyn_cast<DeclRefExpr>(B);
            const auto *PA = dyn_cast<ParmVarDecl>(DA->getDecl());
            const auto *PB =
                DB ? dyn_cast<ParmVarDecl>(DB->getDecl()) : nullptr;
            if (PA && PB)
              return PA->getFunctionScopeIndex() == PB->getFunctionScopeIndex();
            return DB && DA->getDecl()->getCanonicalDecl() ==
                             DB->getDecl()->getCanonicalDecl();
          }
          if (const auto *IA = dyn_cast<IntegerLiteral>(A)) {
            const auto *IB = dyn_cast<IntegerLiteral>(B);
            return IB && IA->getValue() == IB->getValue();
          }
          if (const auto *BA = dyn_cast<BinaryOperator>(A)) {
            const auto *BB = dyn_cast<BinaryOperator>(B);
            return BB && BA->getOpcode() == BB->getOpcode() &&
                   SameCount(BA->getLHS(), BB->getLHS()) &&
                   SameCount(BA->getRHS(), BB->getRHS());
          }
          return false;
        };
    auto SameBounds = [&](QualType Mine, QualType Theirs) {
      const auto *CM = Mine->getAs<CountAttributedType>();
      const auto *CT = Theirs->getAs<CountAttributedType>();
      if (!Bounded(Mine) && !Bounded(Theirs))
        return true;
      return CM && CT && CM->isCountInBytes() == CT->isCountInBytes() &&
             CM->isOrNull() == CT->isOrNull() &&
             SameCount(CM->getCountExpr(), CT->getCountExpr());
    };
    bool RestatesHeader =
        Prev && S.getSourceManager().isInSystemHeader(Prev->getLocation()) &&
        S.getPreprocessor().isSafeCTypesFile(FD->getLocation()) &&
        FD->getNumParams() == Prev->getNumParams() &&
        llvm::all_of(llvm::seq(FD->getNumParams() + 1), [&](unsigned I) {
          QualType Mine =
              I ? FD->getParamDecl(I - 1)->getType() : FD->getReturnType();
          QualType Theirs =
              I ? Prev->getParamDecl(I - 1)->getType() : Prev->getReturnType();
          if (Mine->isPointerType() && Theirs->isPointerType())
            return S.Context.hasSameType(Mine->getPointeeType(),
                                         Theirs->getPointeeType()) &&
                   ((!Bounded(Theirs) && !Theirs->isValueTerminatedType()) ||
                    (SameBounds(Mine, Theirs) &&
                     Mine->isValueTerminatedType() ==
                         Theirs->isValueTerminatedType()));
          return S.Context.hasSameType(Mine, Theirs);
        });
    if (!FD->isThisDeclarationADefinition() && FD->getBuiltinID() &&
        (Marked || Memory.contains(FD->getName())) &&
        !isSafeCResourceHeader(S, FD->getLocation()) && !RestatesHeader)
      S.SafeCDiag(FD->getLocation(), "redeclared") << FD;
  }
  if (D->isImplicit() ||
      S.getSourceManager().isInSystemHeader(D->getLocation()))
    return;
  // 'int *' converts to a pointer to an over-aligned 'int' alias with no cast
  // at all, and cast-align reads the canonical type (memory round 10).
  if (const auto *TD = dyn_cast<TypedefNameDecl>(D);
      TD && S.getLangOpts().SafeC && TD->hasAttr<AlignedAttr>())
    S.SafeCDiag(TD->getLocation(), "aligned-typedef");
  // [[gnu::malloc]] on a function that returns its argument freed it twice
  // across files (model audit 2026-11-30); alloc_size is the checked way.
  if (const auto *FD = dyn_cast<FunctionDecl>(D); FD && S.getLangOpts().SafeC)
    if (const auto *A = FD->getAttr<RestrictAttr>(); A && !A->isInherited() &&
                                                     !A->isImplicit() &&
        // An owner result: the ownership checker proves nothing else
        // still points at it (malloc(free_fn, 1) names how it is freed).
        safec::pointerKind(FD->getReturnType()) != "owned" &&
        // alloc_size: the body is checked to return only fresh memory;
        // malloc(free_fn, i): the result is an owner, checked as one.
        !FD->hasAttr<AllocSizeAttr>() && !A->getDeallocator() &&
        !S.getPreprocessor().isSafeCTypesFile(FD->getLocation()))
      S.SafeCDiag(A->getLocation(), "malloc-attr");
  switch (D->getKind()) {
  case Decl::TranslationUnit:
  case Decl::Function:
  case Decl::Var:
  case Decl::ParmVar:
  case Decl::ImplicitParam:
  case Decl::Field:
  case Decl::IndirectField:
  case Decl::Record:
  case Decl::Enum:
  case Decl::EnumConstant:
  case Decl::Typedef:
  case Decl::Label:
  case Decl::Empty:
  case Decl::StaticAssert:
  case Decl::PragmaComment:
  case Decl::PragmaDetectMismatch:
  case Decl::Block:
    break;
  case Decl::FileScopeAsm:
    if (D->hasAttr<SuppressAttr>()) { // what the '__unsafe' is for
      S.noteSafeCUnsafeRegionUsed(cast<FileScopeAsmDecl>(D)->getAsmLoc());
      return;
    }
    S.Diag(cast<FileScopeAsmDecl>(D)->getAsmLoc(),
           diag::err_safe_c_file_scope_asm);
    return;
  default:
    S.SafeCDiag(D->getLocation(), "not-in-safe-c") << D->getDeclKindName();
    return;
  }
  if (const auto *V = dyn_cast<ValueDecl>(D); V && !isa<LabelDecl>(D))
    if (const char *K = unknownType(V->getType()))
      S.SafeCDiag(D->getLocation(), "type-not-in-safe-c") << K;
}

bool clang::takeSafeCTypesDeclaration(Sema &S, FunctionDecl *New,
                                      const FunctionDecl *Old) {
  const auto *FT = New->getType()->getAs<FunctionProtoType>();
  if (!FT || Old->isExternallyVisible() ||
      !S.getPreprocessor().isSafeCTypesFile(
          Old->getFirstDecl()->getLocation()) ||
      Old->getNumParams() != New->getNumParams())
    return false;
  ASTContext &Ctx = S.Context;
  FieldRebinder R(S);
  for (auto [N, O] : llvm::zip(New->parameters(), Old->parameters()))
    R.Map[O] = N;
  auto Bare = [&](QualType T) {
    return T.getDesugaredType(Ctx).getCanonicalType().getUnqualifiedType();
  };
  auto Take = [&](QualType Now, QualType Was,
                  SourceLocation Loc) -> TypeSourceInfo * {
    const Qualifiers Own = Now.getQualifiers();
    Now = Now.getUnqualifiedType();
    Was = Was.getUnqualifiedType();
    const QualType Plain = S.DropAutoNullTerminated(Now);
    if (isMarked(Plain) || !isMarked(Was) || !keepsQualifiers(Now, Was) ||
        !keepsQualifiers(Was, Now) || !Ctx.hasSimilarType(Bare(Plain), Bare(Was)))
      return nullptr;
    return R.TransformType(
        Ctx.getTrivialTypeSourceInfo(Ctx.getQualifiedType(Was, Own), Loc));
  };
  bool Changed = false;
  QualType Result = New->getReturnType();
  if (const TypeSourceInfo *TSI =
          Take(Result, Old->getReturnType(), New->getLocation())) {
    Result = TSI->getType();
    Changed = true;
  }
  SmallVector<QualType, 8> Params(FT->param_types());
  for (auto [I, N] : llvm::enumerate(New->parameters()))
    if (TypeSourceInfo *TSI = Take(N->getType(), Old->getParamDecl(I)->getType(),
                                   N->getLocation())) {
      N->setType(TSI->getType());
      N->setTypeSourceInfo(TSI);
      if (const auto *CAT = TSI->getType()->getAs<CountAttributedType>())
        S.AttachDependerDeclsAttr(N, CAT, /*Level=*/0);
      Params[I] = TSI->getType().getUnqualifiedType();
      Changed = true;
    }
  if (Changed)
    New->setType(Ctx.getFunctionType(Result, Params, FT->getExtProtoInfo()));
  return Changed;
}

bool clang::isSafeCTypesFileDeclaration(Sema &S, SourceLocation Loc) {
  return S.getPreprocessor().isSafeCTypesFile(Loc) &&
         !S.getSourceManager().isInSystemHeader(Loc) &&
         !isSafeCResourceHeader(S, Loc);
}

void clang::markSafeCTypesDeclaration(Sema &S, FunctionDecl *FD) {
  if (S.getSourceManager().isInSystemHeader(FD->getLocation()) ||
      !S.getPreprocessor().isSafeCTypesFile(FD->getLocation()))
    return;
  if (isSafeCResourceHeader(S, FD->getLocation()) ||
      llvm::any_of(FD->redecls(), [&](const FunctionDecl *R) {
        return R != FD && safec::isLibraryDeclaration(S.Context, R);
      }))
    FD->addAttr(
        AnnotateAttr::CreateImplicit(S.Context, "safec_types", nullptr, 0));
}

void clang::checkSafeCDeclarations(Sema &S) {
  struct Kinds : RecursiveASTVisitor<Kinds> {
    Sema &S;
    explicit Kinds(Sema &S) : S(S) {}
    bool VisitDecl(Decl *D) {
      checkDeclAllowed(S, D);
      checkAnnotationPlaces(S, D);
      return true;
    }
  } K(S);
  K.TraverseDecl(S.Context.getTranslationUnitDecl());
}
