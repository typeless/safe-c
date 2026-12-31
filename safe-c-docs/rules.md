# Safe C rules, for contributors

> This page is for C. For C++ see the [Safe C++ guide](safe-cxx.md).

To use Safe C, read the [memory safety rules](memory-safety.md) instead. This page is every rule of the checker, with the proof that covers it. Some of the lists below are generated from the compiler's source, so they always
match it.

The "Lean" column names the proof in [safe-c-lean](../safe-c-lean/) that covers a rule. A dash means that no proof covers it
yet. The proofs are about a model of the rule, not Clang's code.

Some code is trusted instead of checked: `__unsafe` blocks and functions, headers marked legacy, system headers,
directories passed with `-isystem`, and [types files](types.md) (headers marked `#pragma clang safe_c types`), whose
declarations are taken as the library's contract.

`__unsafe` marks a block or a function:

- **A block**, `__unsafe { ... }`: the rules Sema checks (casts, pointer arithmetic, library calls, `_Private` fields,
  and the rest) are lifted inside it, and it may follow an `_Unchecked` pointer. Ownership is still checked there: a
  double free inside an `__unsafe { }` block is an error.
- **A function**, `__unsafe int f(...) { ... }`: the same for the whole body, and its ownership is not checked either;
  its callers are held to its signature. Only such a function may be called with arguments to `...`, have an
  `_Empties` owner out parameter with a body, or be a signal handler that calls more than `write` and `_exit`.
  A function marked `__unsafe` whose body would pass the ownership checks gets a warning (`-Wunused-unsafe`): put only the lines that need
  it in an `__unsafe { }` block, so later edits to the function stay checked.
- **Except:** a function whose `__unsafe` allows an attribute that needs it (`no_sanitize`, as in
  `_No_bounds_checks`, `no_thread_safety_analysis`, `constructor`, `section`, `assume_aligned` or `no_stack_protector`)
  keeps its ownership checks, and the warning above does not apply to it. `target` needs `__unsafe` too, but it is for
  vector code, which no ownership rule covers, so such a function's ownership is not checked.
- **Not lifted:** a definition of a function that a system or legacy header or a types file declares
  (`library-definition`) is an error inside `__unsafe` too, in either order: a call that names the library's
  declaration would be checked against the library's facts, not against this body.

## 0. What is in the language

Every kind of statement, expression, cast, attribute and pragma is on a list below. One
that is not is an error, even if it is harmless: a kind is added together with the rules
that cover it. Library functions are called only where their header, or the argument,
shows what they access.

## 1. Memory has a size

| Rule | Lean |
|---|---|
| A pointer is to one object, or says its count; locals carry their bounds | core |
| Every access is proven in bounds or checked, rows of 2-D arrays included | core |
| A count changes only together with its pointer | Count |
| A string is terminated; a buffer passed as one is scanned within its bounds | core |

## 2. Memory is set before it is read

| Rule | Lean |
|---|---|
| A local is set on every path before it is read | core |
| `malloc` memory starts zeroed; memory that does not (`realloc`, a VLA) can't hold pointers | core (zeroed heap) |
| A non-null pointer read from a field, element or global that was never set traps | core |

## 3. A pointer is only what its type declares

| Rule | Lean |
|---|---|
| Casts go to `void *`, to the same type, or between types with no pointers and no stricter alignment | core |
| Bytes never become pointers: not through `void *`, `memcpy`, `read`, unions or varargs | core (casts) |
| A callback's `void *` becomes a `T *` only in a `static` function that does nothing else with it, whose every use is a direct call or the `cb` of a call to an API declared `__attribute__((callback(cb, user)))` that passes a `T *` of exactly that type (qualifiers too) as `user`; an annotated function with a checked body passes `user` only to `cb` | not modeled |
| A union can't hold pointers, tagged or not (a struct with one nullable field per member does that job); a tagged union's member is used only where its tag is known; tag and member are written together | Tag |
| Nullable pointers are checked before use | core |

## 4. Every block has one owner

| Rule | Lean |
|---|---|
| A field pointer is `_Owned`, `_Static`, `_Unchecked` or a function; a struct of borrows is a `_View` | Core (owners) |
| A global can't hold an owner or a borrow | GlobalOwn |
| An owner is moved by use; `_Take` moves one out of a field or variable, leaving null; a counted pointer taken keeps its bounds, and its count stays (null is valid with any count) | Core |
| An owner is freed, returned or handed on before it ends: at a return, when it is given another value, and when a loop declares it again. A pointer tested null (`if (!p)`, `p == NULL`) is empty. `(void)_Take(p)` lets one go on purpose (it leaks, which is not unsafe) | Leak |
| A struct is freed after what its owning fields hold (each `_Take`n out, set to null, or never set since `calloc`); an owning field is given a value only when it is empty (`if (!n->next)`, or after `_Take`); a struct on the stack, named or not (`(struct s){...}`), ends with its owning fields empty. A parameter marked `_Empties` is left that way, which is checked, and its callers know it. On an owner out parameter of a library function (`T *_Owned _Nullable *_Empties p`), the call frees `*p` and leaves it null, as `free(x); x = NULL;` would. Structs the struct embeds count. The elements of an array of owners are not told apart: a local array that is given an owner has something taken out of it (or is passed to a function that may change it) before it ends, but freeing only some of its elements is not noticed | Leak |
| A function that takes an owner always takes it | Core |
| A block is freed only by the function its allocator names. Plain `_Owned` means `free` (or, for a library's struct, the function its library's allocators name, `fclose` for a `FILE`); `_Owned_by(f)` on a field, parameter or result means `f`; a block moves only to a place that says the same | Family |
| An owner out parameter, `T *_Owned _Nullable *p` (or `T *_Owned *p`), means what a pointer to a struct whose one field is that owner means. The callee reads `*p`, frees it with `free(_Take(*p))`, gives it a value when it is empty, and passes `p` on only to another owner out parameter; `p` is not copied or reassigned. The argument is `&x` for an `_Owned` local or parameter `x`, or the caller's own owner out parameter: not a global, not a field (pass the struct), not a borrow. No other argument of the call reaches what `x` owns. The call ends every borrow of what `x` owned; after it `x` holds null or an owner, so it is tested before use (unless `p`'s target is non-null) and freed or given away like any owner. A library function redeclared with one is checked the same way. No other pointer to a pointer is a parameter, except main's arguments and `_Unchecked` | Out ([OUTARGS.md](../safe-c-lean/OUTARGS.md) rules 14 `callEndsOwned`, 15 `ooutOwner`, 9 `argsApart`); not modeled: moves into or out of `*p`, and leaks |
| `free` and the like take an owner; `realloc` takes it even when it fails | Core |
| Memory that will hold owners starts zeroed | Core |

## 5. A borrow ends before what it borrows

| Rule | Lean |
|---|---|
| Any pointer that is not an owner is a borrow, in a local or parameter only | Core |
| Changing what an object owns ends every other borrow with the same root, except its ancestors | Core |
| Nothing can be changed through `const T *` that T owns | Core |
| Two arguments do not reach the same owner if the call may change one | Core |
| A returned borrow comes from the first borrowed parameter | Core |
| A pointer to a local does not outlive its block | Own |
| A `_View` is as if each of its pointers were a variable; behind a pointer it changes as `x = f(x)` | Core, CoreView (shape only) |
| A call through a function pointer is a call to any function with its annotations | CoreIndirect (lemma) |
| An `_Unchecked` pointer is followed only inside `__unsafe` (a block or a function) | Own |
| A pointer a library returns until the next call (`getenv`) ends at that call | NextCall |
| A call to an API declared `callback(cb, user)` may run `cb` with `*user`, so it may change what `*user` owns. If `cb` is not `_Noescape` the API may call it after it returns, and `user` must be a global that is not `_Thread_local` | not modeled |

## 6. Files agree

| Rule | Lean |
|---|---|
| The annotations of a shared function or global are the same in every file, or the program does not link | CoreLink |
| A function pointer's type carries the function's promises | CoreLink |

## 7. Threads

| Rule | Lean |
|---|---|
| Guarded data is reached only with its lock, and no pointer to it is kept | [THREADS.md](../safe-c-lean/THREADS.md) (S3, S4) |
| Safe C's own lock checker: every path into a point holds the same locks; a function returns holding what its `_Requires`, `_Acquires` and `_Releases` say; a `_Requires` lock is held for the whole call; `main` takes none | Lock |
| A call whose first borrowed argument is guarded data does not return a borrow (a pointer or a `_View`) | Lock |
| A global lock starts as `MUTEX_INIT`, and its address goes only to a function that takes, gives back or requires a lock | Atomic |
| An `_Atomic` object is reached only by atomic operations: not `atomic_init`, and not as `void *` except to `free` | Atomic |
| A struct or union holding an `_Atomic` or a lock is not copied, assigned or cleared whole | Atomic |
| Guarded data is not passed to a function that gives back its lock (`_Releases`) | Lock |
| A variable of the C library that any thread may change (`optind`, `timezone`, `h_errno`) is used only in `__unsafe` | LibVar |
| A `_Private` struct's fields are used only inside `__unsafe` (`thread.h`'s handles) | Private |
| A signal handler calls only `write` and `_exit`, and does not read a struct with an `_Invariant`, whole or by field: the signal may arrive between writes that keep it only together | Signal, WriteRow |
| A thread is given an owner, which moves into it: the spawning thread cannot use it after | [THREADS.md](../safe-c-lean/THREADS.md) |
| What a thread is given owns everything it reaches (`_Send`): every pointer in it is `_Owned` or `_Static` (a `_Thread_local` address is neither) | [THREADS.md](../safe-c-lean/THREADS.md), owners only: `_Static` is not modeled |
| A global is guarded by one global lock (not `_Thread_local`), and a lock's fields are touched only by its `__unsafe` lock and unlock | [THREADS.md](../safe-c-lean/THREADS.md): several globals under one lock (S4); the lock's own fields are not modeled |
| A global or static local any thread can change is `_Thread_local`, `_Atomic`, `_Guarded_by` a lock, a lock, `const`, or marked `__unsafe` (one thread sets it before the others start) | [THREADS.md](../safe-c-lean/THREADS.md) (S5, S6): globals by kind; static locals, arrays, structs and locks in structs are not modeled |

Threads are started with [thread.h](../safe-c-std/thread.h).

## Lists

<!-- generated:rules -->
**Statements and expressions** (72): `NullStmt`, `CompoundStmt`, `DeclStmt`, `IfStmt`, `SwitchStmt`, `WhileStmt`, `DoStmt`, `ForStmt`, `GotoStmt`, `ReturnStmt`, `CaseStmt`, `DefaultStmt`, `ContinueStmt`, `BreakStmt`, `LabelStmt`, `AttributedStmt`, `PredefinedExpr`, `DeclRefExpr`, `IntegerLiteral`, `FloatingLiteral`, `ImaginaryLiteral`, `StringLiteral`, `CharacterLiteral`, `ParenExpr`, `UnaryOperator`, `OffsetOfExpr`, `UnaryExprOrTypeTraitExpr`, `ArraySubscriptExpr`, `CallExpr`, `MemberExpr`, `BinaryOperator`, `CompoundAssignOperator`, `ConditionalOperator`, `BinaryConditionalOperator`, `ImplicitCastExpr`, `CStyleCastExpr`, `CompoundLiteralExpr`, `InitListExpr`, `DesignatedInitExpr`, `DesignatedInitUpdateExpr`, `ImplicitValueInitExpr`, `NoInitExpr`, `ParenListExpr`, `GenericSelectionExpr`, `SourceLocExpr`, `ConstantExpr`, `AtomicExpr`, `StmtExpr`, `ChooseExpr`, `GNUNullExpr`, `CXXNullPtrLiteralExpr`, `CXXBoolLiteralExpr`, `TypeTraitExpr`, `ExprWithCleanups`, `OpaqueValueExpr`, `RecoveryExpr`, `EmbedExpr`, `ShuffleVectorExpr`, `MaterializeTemporaryExpr`, `ConvertVectorExpr`, `GCCAsmStmt`, `VAArgExpr`, `BlockExpr`, `AssumptionExpr`, `BoundsSafetyPointerPromotionExpr`, `ForgePtrExpr`, `GetBoundExpr`, `PredefinedBoundsCheckExpr`, `BoundsCheckExpr`, `MaterializeSequenceExpr`, `TerminatedByToIndexableExpr`, `TerminatedByFromIndexableExpr`

**Casts** (33): `BitCast`, `LValueToRValue`, `NoOp`, `ArrayToPointerDecay`, `FunctionToPointerDecay`, `NullToPointer`, `IntegralToPointer`, `PointerToIntegral`, `PointerToBoolean`, `ToVoid`, `VectorSplat`, `IntegralCast`, `IntegralToBoolean`, `IntegralToFloating`, `FloatingToIntegral`, `FloatingToBoolean`, `BooleanToSignedIntegral`, `FloatingCast`, `FloatingRealToComplex`, `FloatingComplexToReal`, `FloatingComplexToBoolean`, `FloatingComplexCast`, `FloatingComplexToIntegralComplex`, `IntegralRealToComplex`, `IntegralComplexToReal`, `IntegralComplexToBoolean`, `IntegralComplexCast`, `IntegralComplexToFloatingComplex`, `AtomicToNonAtomic`, `NonAtomicToAtomic`, `BuiltinFnToFnPtr`, `BoundsSafetyPointerCast`, `Dependent`

**Declarations** (18): `TranslationUnit`, `Function`, `Var`, `ParmVar`, `ImplicitParam`, `Field`, `IndirectField`, `Record`, `Enum`, `EnumConstant`, `Typedef`, `Label`, `Empty`, `StaticAssert`, `PragmaComment`, `PragmaDetectMismatch`, `Block`, `FileScopeAsm`

**Types** (14): `Builtin`, `Record`, `Enum`, `BitInt`, `Vector`, `ExtVector`, `FunctionNoProto`, `Complex`, `Pointer`, `Atomic`, `ConstantArray`, `IncompleteArray`, `VariableArray`, `FunctionProto`

**Declaration attributes** (69): `Annotate`, `AnnotateType`, `Unused`, `Used`, `Retain`, `Deprecated`, `Unavailable`, `Availability`, `Format`, `NonNull`, `NoReturn`, `AnalyzerNoReturn`, `Pure`, `Const`, `WarnUnusedResult`, `Restrict`, `AllocSize`, `Ownership`, `LifetimeBound`, `NoEscape`, `Capability`, `ScopedLockable`, `GuardedBy`, `PtGuardedBy`, `AcquireCapability`, `ReleaseCapability`, `TryAcquireCapability`, `RequiresCapability`, `LocksExcluded`, `AcquiredBefore`, `AcquiredAfter`, `Cleanup`, `Aligned`, `Packed`, `Visibility`, `AlwaysInline`, `NoInline`, `Cold`, `Hot`, `GNUInline`, `Flatten`, `MinSize`, `Leaf`, `NoThrow`, `NoDebug`, `EnumExtensibility`, `FlagEnum`, `Overloadable`, `Suppress`, `NoSanitize`, `Uninitialized`, `FallThrough`, `VectorSize`, `ExtVectorType`, `Mode`, `CountedBy`, `CountedByOrNull`, `SizedBy`, `SizedByOrNull`, `CDecl`, `Error`, `NonString`, `NoInstrumentFunction`, `NoProfileFunction`, `PatchableFunctionEntry`, `Callback`, `SafeCPre`, `SafeCPost`, `SafeCInvariant`

**Type attributes** (24): `PtrBidiIndexable`, `PtrIndexable`, `PtrSingle`, `PtrUnsafeIndexable`, `PtrTerminatedBy`, `PtrEndedBy`, `CountedBy`, `CountedByOrNull`, `SizedBy`, `SizedByOrNull`, `TypeNonNull`, `TypeNullable`, `TypeNullableResult`, `TypeNullUnspecified`, `AnnotateType`, `LifetimeBound`, `NoEscape`, `VectorSize`, `ExtVectorType`, `NoReturn`, `MayAlias`, `Mode`, `CDecl`, `NoThrow`

**Errors** (209; the bounds, null and lifetime errors of Clang itself are not listed):

| Rule | Message |
|---|---|
| `address-of-wide-local` | the address of %0 is passed where a pointer to one element is stored, so %0 must be one too; declare it '__single' (as in 'T *__single _Owned _Nullable x') |
| `aligned-typedef` | an 'aligned' type alias changes what a pointer to it promises without a cast Safe C can check; put '_Alignas' on the variable or field |
| `alloc-align` | this block may not be aligned for %0, which needs %1 bytes; pass that type's '_Alignof' as the alignment |
| `alloc-pointers` | the memory %0 returns is not zeroed, and %1 holds pointers, which would be garbage; use 'calloc' (or 'malloc', which Safe C zeroes) |
| `alloc-size-differs` | an earlier declaration of %0 gives 'alloc_size' different sizes, and its callers took their bounds from it; give every declaration the same 'alloc_size' |
| `alloc-size-redecl` | %0 is already defined, and its body was checked against the 'alloc_size' written there; put 'alloc_size' on the definition |
| `alloca` | 'alloca' is checked only with a constant size and in a function with no variable-length array; use a fixed-size array, or 'malloc' and 'free' |
| `annotation-place` | '%0' does nothing here; it goes on %1 |
| `annotation-two` | this pointer is already '%0', so '%1' does nothing; keep one of them |
| `atomic-bool-math` | %0 is a bool, and this can leave a value in it that is not 0 or 1; use 'atomic_exchange' or 'atomic_store', or make it an 'atomic_int' |
| `atomic-cast` | a pointer to an '_Atomic' object used as a plain pointer makes unsynchronized accesses; keep the '_Atomic' type |
| `atomic-init` | 'atomic_init' is not an atomic operation, so another thread's atomic access races with it; assign it ('x = 0;' is atomic) or use 'atomic_store' |
| `atomic-member` | a field of an '_Atomic' struct is accessed without synchronization; load or store the whole struct |
| `atomic-pointer` | this pointer's bounds are not checked by an atomic operation; pass '&variable' or '&s.field', or store it in a '__single' pointer first |
| `attr-not-in-safe-c` | Safe C has no rules for the attribute '%0', which may change what the compiler believes; remove it |
| `block` | blocks are not checked: what one captures may be gone when it runs; use a function and pass it what it needs |
| `bounds-call` | Safe C cannot prove the buffer passed to %select{\|the C library function }0'%1' holds as much as the size or count passed with it |
| `bounds-count-assign` | Safe C cannot prove the pointer assigned here holds as many elements as its count says |
| `bounds-count-wraps` | Safe C cannot prove '%0', which a buffer's size or count is made of, fits its type %1 |
| `bounds-ctype` | Safe C cannot prove the argument of '%0' is EOF or an unsigned char's value (-1 to 255) |
| `bounds-deref` | Safe C cannot prove '%0' is in bounds: %select{it does not know the bounds of '%1' here\|'%1' may point outside its bounds here\|it does not know that '%1' holds that much here}2 |
| `bounds-flex` | Safe C cannot prove the count of the flexible array member fits the memory the pointer has |
| `bounds-indexable` | Safe C cannot prove '%0' does not move an '__indexable' pointer below its start or far past its end |
| `bounds-member` | Safe C cannot prove '%0' is in bounds: %select{it does not know the bounds of '%1' here\|'%1' may point outside its bounds here\|it does not know that '%1' holds that much here}2 |
| `bounds-modes` | %0 has two bounds annotations, '%1' and '%2', and only '%2' would be used; keep one of them |
| `bounds-no-flow` | Safe C cannot check this body, as the compiler has no control flow graph of it |
| `bounds-single` | Safe C cannot prove '%0' points to a whole element, as a pointer without bounds must: %select{it does not know the bounds of '%1' here\|'%1' may point outside its bounds here\|it does not know that '%1' holds that much here}2 |
| `bounds-subscript` | Safe C cannot prove '%0' for '%1'%2 |
| `bounds-subscript-unknown` | Safe C cannot prove '%0' is in bounds: %select{it does not know the bounds of '%1' here\|it does not know where '%1' points in its bounds here\|it does not know that '%1' holds that much here\|it may be before the start of what '%1' points to\|it may be past the end of what '%1' points to\|it may be before the start or past the end of what '%1' points to}2 |
| `bounds-term-assign` | Safe C cannot prove '%0' does not overwrite the terminator |
| `bounds-term-from` | Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time |
| `bounds-term-step` | Safe C cannot prove '%0' does not step past the terminator |
| `builtin-unchecked` | %0 is a compiler builtin that accesses memory without any check; call the library function it stands for ('memcpy', 'strlcpy', 'snprintf', or '<stdatomic.h>' operations on an '_Atomic' object) |
| `builtin-unchecked-name` | '%0' is a compiler builtin that accesses memory without any check; use '<stdatomic.h>' operations on an '_Atomic' object |
| `call-no-prototype` | a call through %0, a function type without a prototype, can pass the wrong number of arguments; give the pointer's type a parameter list |
| `callback-attr` | Safe C reads 'callback' as 'callback(cb, user)': the function pointer parameter 'cb' is called with the 'void *' parameter 'user' as one of its arguments, where it takes a 'void *', and '__' for each of the others; name exactly one 'void *' parameter, '_Nullable' only if the callback's is |
| `callback-promise` | %0 is declared to call %1 with %2, so %2 is only passed to %1, and %1 is only called with %2 or passed on with it to another function declared 'callback(...)'; or annotate %0 '__unsafe' |
| `cast-alias` | %0 and %1 pointers to the same memory: the optimizer takes them as never overlapping, so a read could miss a write; 'memcpy' the bytes into a variable of type %1 |
| `cast-align` | %0 needs stricter alignment than %1 has, and the address may not have it; 'memcpy' the bytes into a variable of type %0 |
| `cast-incomplete` | %0 is not complete here, so nothing says what the memory holds; move this after its definition |
| `cast-to-atomic` | a cast converts to the non-atomic type; cast to %0 instead of %1 |
| `compiler-function` | the compiler calls %0 itself, and a bounds check may depend on what it does; use another name, or in a program with no C library define it '__unsafe' |
| `compound-literal-store` | this compound literal's storage ends with the block it is written in, and the pointer assigned here may outlive it; declare it as a named variable in the block where the pointer is used (as in 'int vals[] = {1, 2};'), or initialize a new pointer with it |
| `const-end` | %0 would set a pointer that can write to text that must not change; pass NULL for the end, and use 'str_int' (text.h) to know where a number ends |
| `constructor-needs-unsafe` | a '%0' function runs before or after 'main', in an order the linker picks, so it can run before the program's startup checks (that every struct the files pass between them has one definition); annotate it '__unsafe', or call it from 'main' |
| `contract-big` | '%0' is too large for a contract |
| `contract-cond` | '%0' cannot be in %select{a '_Pre'\|a '_Post'\|an '_Invariant'\|a loop's '_Invariant'}1: it compares integer %select{parameters, '*p' or 'p->f' of a parameter 'p', and\|parameters, '*p' or 'p->f' of a parameter 'p', 'return' and\|fields of the struct and\|locals, parameters and fields reached from them, and}1 constants, added, subtracted or times a constant, joined by '&&' |
| `contract-each` | '%0' bounds every element of '%1', so it may be compared only with integer constants |
| `contract-field` | '%0' cannot be in %select{a '_Pre'\|a '_Post'\|an '_Invariant'\|an '_Invariant'}1: %select{it is a bit-field, which wraps when written\|it is volatile or atomic, so it can change between reads\|it is a flexible array member, whose length the struct does not fix\|it is held under a lock, so another thread can change it once the lock is released\|its pointer may be null}2 |
| `contract-late` | %0 gets a contract after it is used or defined; what was checked before here did not use it; put it on a declaration before the first use |
| `contract-loop` | Safe C cannot prove '%0' on each arrival at this _Invariant: the first from the code before the loop, each other from the invariant and the pass before it |
| `contract-loop-pass` | every pass of a loop goes through its _Invariant: %select{this 'continue' skips it\|a 'goto' to this label could skip it}0 |
| `contract-loop-place` | '_Invariant(cond);' goes at the top level of a loop body, in braces |
| `contract-main` | 'main' cannot have a '_Pre': the system calls it without proving the condition |
| `contract-only` | %0 is a condition of a contract; use it in a '_Pre', '_Post' or '_Invariant' |
| `contract-post` | Safe C cannot prove '%0' at this return from %1 |
| `contract-post-end` | %0 can reach the end of its body without a return, where its _Post is not proven |
| `contract-post-param` | %0 is named in the _Post of %1, a promise about the value the caller passed, so the body may not %select{assign it\|take its address}2 |
| `contract-pre-convert` | this function has a _Pre, which a call through the converted pointer would not prove; call it directly, or declare the pointer with the same _Pre and _Post |
| `contract-pre-unnamed` | Safe C cannot prove '%0', which the type of the called pointer requires of every caller |
| `contract-range` | '%0' %select{must take its elements from 'p->f' for a parameter 'p', where 'f' is an array of integers that the '_Invariant' of the struct bounds with 'f[]'\|cannot be in a struct's '_Invariant': write 'f[]', which bounds every element\|is one side of a comparison by itself, or an argument of _Writes\|is the second range of that array in this _Writes: list one range that covers both}1 |
| `contract-return-type` | 'return' in a _Post names the result of %0, which is not an integer |
| `contract-target` | _Pre and _Post apply to a function or a pointer to a function |
| `contract-terminated` | _Terminated takes a parameter or 'return' that points to bytes |
| `contract-type` | '%0' is not an integer: contracts compare integers |
| `contract-unused` | this comparison names no %select{parameter\|parameter or 'return'\|field\|local or parameter}0, so it says nothing about %select{a call\|a call\|the struct\|the loop}0 |
| `contract-writes` | %select{_Writes takes a pointer: a parameter, a global pointer or array, or '&' of a global variable or its field\|_WritesZero takes pointer parameters}0 |
| `contract-writes-body` | %0 may store through memory its _Writes does not list |
| `contract-writes-range` | Safe C cannot prove that each element this %select{store\|call}0 may change is in '%1', which the _Writes of %2 lists |
| `contract-writes-thread` | any call may change a '_Thread_variable', so _Writes does not list one |
| `contract-writes-zero` | %0 stores a value other than 0 through '%1', which _WritesZero lists |
| `count-address` | %0 is the count of another field, and a write through its address would not be checked; use a local variable and assign '%0' from it |
| `count-behind` | a count behind a pointer can be changed through another name; pass the count by value and return the new one |
| `count-group-base` | a pointer and its count are set together, through a plain variable ('p->n', 's.n'); make a pointer to the element first |
| `count-group-between` | a pointer and its count are set together, with nothing between them; move this before or after them, or use '_Set' |
| `cxx-bounds-default` | Safe C++ cannot prove '%0' in bounds: it is in a default value, where nothing can check it first; move it to the body of the function or constructor |
| `cxx-bounds-index` | Safe C++ cannot prove '%0' for '%1' |
| `cxx-bounds-iter` | Safe C++ cannot prove '%0' stays within its container |
| `cxx-bounds-no-size` | Safe C++ cannot prove '%0' in bounds: it does not follow the size of a 'std::%1'; use a 'std::vector', or move this to a function without '__bounds_proven' |
| `cxx-bounds-range-for` | Safe C++ cannot prove the range-for loop over '%0' stays within it |
| `cxx-bounds-unknown` | Safe C++ cannot prove '%0' in bounds: the size of '%1' is not known here |
| `escape-always` | %0 can switch off Safe C's checks wherever the declaration is used, so '__unsafe' does not allow it; %1 |
| `flex-bytes` | %0 keeps the length of its own array, so writing its bytes can make the length wrong; assign its fields by name |
| `flex-cast` | nothing says the memory behind this pointer has the array that %0 ends with, or its length; allocate a %0 and fill it field by field |
| `flex-nested` | %0 ends in an array whose length is a field, and inside another struct that length is not checked; keep a pointer to it |
| `flex-no-count` | this array has no length, so every access to its elements fails at run time; give it one with '__counted_by(<field>)' on the member or declaration |
| `flex-no-count-unsafe` | this array has no length, so this access fails at run time, in '__unsafe' too; declare it with its length, or index '__unsafe_forge_bidi_indexable(T *, array, bytes)' |
| `fn-library-pointer` | %0 is checked only when called by name; call it inside a function of your own and use that one's address |
| `fn-null-param` | parameter %0 of this function can't be null, but %1 lets a caller pass null; declare the function's parameter '_Nullable' and test it, or drop '_Nullable' from the pointer's type |
| `fn-null-result` | this function may return null, but %0 says its result is never null; declare the result '_Nullable' in the pointer's type |
| `fn-promise` | %0 of this function has different ownership or bounds annotations than in %1, so a call through the pointer would not be checked the same way; write the function's annotations in the pointer's type |
| `format-pointer` | only a function can check its arguments against a format, and this is not one; call the function by name |
| `free-handle` | a %0 is closed, not freed, and only its own library makes one; use 'fclose', 'pclose' or 'closedir' |
| `global-shared` | %0 can be changed by any thread, so two threads could race on it; declare it '_Thread_local' (one per thread, the same as now in a program with one thread), '_Atomic', '_Guarded_by(lock)', 'const' if it never changes, or annotate it '__unsafe' if one thread sets it before the others start |
| `guard-not-shared` | %0 is guarded by a lock each thread has its own copy of, or that is not a global, so holding it doesn't keep other threads out; guard it with a global lock |
| `guarded-address` | %0 is guarded by a lock, and a pointer to it kept here could be used without the lock; pass '&%0' directly to the function that needs it |
| `guarded-released` | %0 is guarded by a lock that %1 gives back, so %1 could use this pointer after unlocking; pass a copy of the value, or keep the lock in the caller |
| `guarded-result` | %0 is guarded by a lock, and this call returns a pointer that may be into it, which could be used after the lock is given back; read what you need under the lock, or pass it to a function that returns a number |
| `init-override` | this replaces part of a value given whole earlier in the same braces, and the rest may depend on it; assign it after the declaration |
| `invariant-address` | the address of '%0' would let it change without the check its struct's invariant needs; copy it to a local |
| `invariant-init` | Safe C cannot prove '%0' for this initializer of %1, as its invariant requires |
| `invariant-init-unknown` | Safe C cannot read this initializer of %0 to prove its invariant; initialize each field by name |
| `invariant-self-init` | '%0' is read in its own initializer, before it holds a value its invariant is true of |
| `invariant-set-again` | a 'goto' back past this declaration sets '%0' again, and its initializer could read the old '%0' through a pointer while its invariant does not hold; compute the values before the declaration |
| `invariant-uninit` | '%0' holds %1, which has an invariant: give it an initializer that satisfies it |
| `invariant-union` | %0 holds %1, which has an invariant, so it cannot be in a union: a write to another member would change its fields without the check |
| `invariant-volatile` | this copies %0, which holds an invariant, out of volatile memory, where its fields can change without the check; read the fields one by one into a struct whose invariant is then checked, or drop volatile |
| `invariant-write` | Safe C cannot prove '%0' after this write to '%1', as the invariant of %2 requires |
| `invariant-zero` | %0 starts as zero bytes here, which break its invariant '%1'; give it values that satisfy it |
| `library-call-unknown` | '%0' may use memory the whole program shares, and nothing says that any thread may call it; declare it in a types file (types.md), or call it from a small function annotated '__unsafe' |
| `library-definition` | %0 is declared by a system or legacy header or a types file, so it is not compiled as Safe C; declare a Safe C function in a Safe C header |
| `library-field` | the fields of %0 belong to the library; use its functions |
| `library-function` | %0 is the C library's or the C++ runtime's, and code that calls it relies on what theirs does; use another name, or define it '__unsafe' |
| `library-global` | %0 is a variable of the C library that any thread may change, so two threads could race on it; use it only inside '__unsafe' while one thread runs (as 'getopt' and 'optind' are used before threads start) |
| `library-redeclaration` | %0 is a C library function of type %1; a Safe C declaration cannot give it another type |
| `library-unchecked` | nothing says how much memory %0 accesses or keeps, so this call cannot be checked; use a checked function ('snprintf', 'fread', 'strtol'), or write one wrapper for it that checks its sizes, with the call itself in '__unsafe' |
| `library-unchecked-ncmp` | %0 is checked only with strings ('__null_terminated'), and this argument is a buffer; to compare a prefix of a buffer use 'memcmp', which checks the length against both buffers |
| `library-undescribed` | nothing says how much memory %0 accesses or keeps through what this call passes it, so the call cannot be checked; describe %0's parameters in a types file (a header that starts with '#pragma clang safe_c types' and includes %0's header) |
| `library-undescribed-function` | no types file describes %0, so nothing says what it needs from its arguments; describe %0 in a types file (a header that starts with '#pragma clang safe_c types', includes the header that declares %0, and declares %0 again) |
| `lock-annot-redecl` | %0 gains a lock annotation its earlier declaration does not have; a pointer to it taken before here would skip the lock; put the annotation on the first declaration |
| `lock-field` | a lock's fields are used only by its lock and unlock functions (annotated '__unsafe'); a write here races with every thread that takes the lock |
| `lock-init` | %0 is a lock, and a lock that is not initialized may lock nothing; initialize it, as in '= MUTEX_INIT' |
| `macro-protected` | %select{redefining\|undefining}0 %1 changes what %select{the system header\|Safe C}2 defined, and nothing checks the new meaning; use a name of your own |
| `main-args-const` | the strings in %0 are read only, since any thread may be handed one; declare them 'const char', as in 'const char *__null_terminated _Static const *__counted_by(argc) argv', or write 'char **argv' |
| `main-count` | the only count 'main' is given is 'argc' |
| `malloc-attr` | 'malloc' promises fresh memory and nothing checks it; use 'alloc_size', whose body Safe C checks returns only fresh memory |
| `nested-count` | %0 holds the count of another field, so replacing it whole would change that count unseen; assign its fields one by one |
| `no-bounds-checks-needs-unsafe` | %0 is '_No_bounds_checks', which compiles it without run-time bounds checks; that is a promise only an audited function can make, so annotate it '__unsafe' too (and say in a comment why every access is in bounds) |
| `not-in-safe-c` | Safe C has no rules for this ('%0'), so nothing would check it; write it with ordinary statements, expressions and casts |
| `offsetof-index` | 'offsetof' with an index known only at run time is not supported; use a constant index, or add the element's offset times its size |
| `open-mode` | '%0' may create the file here and reads the mode from an argument that is not passed; add it ('0600'), or '0' if the file is never created |
| `order` | C does not say which side of this runs first, and one reads a pointer from memory that the other may change or free; do it in two statements |
| `out-arg` | %0 writes through this pointer unchecked; pass '&variable' of a plain local variable and copy the value where it belongs after the call |
| `over-aligned` | %0 needs more alignment than 'malloc' gives, so this pointer may be misaligned; use a type with at most 16-byte alignment |
| `owned-by-unknown` | '_Owned_by(%0)' names a function that is not declared; declare '%0', or include its header |
| `owned-in-union` | %0 is an '_Owned' member of a union, so another member could read and free the same pointer (a tag does not make a union of pointers checked); use a struct with one field per member and leave the others null |
| `packed-member-addr` | the address of %0 in packed %1 may not be aligned for its type; copy the field into a local, or take it as a 'char *' or 'void *' |
| `partial-pointer` | %0 holds pointers, so it is copied or cleared only whole: the size must be 'n * sizeof' of it |
| `pragma-not-in-safe-c` | Safe C has no rules for '#pragma %0', which may change what names or memory mean; remove it |
| `pre-unproven` | Safe C cannot prove '%0', which %1 requires of every caller |
| `printf-format` | the format is a string literal, so that what it prints can be checked; write it in the call ('"%%s"' prints a string) |
| `printf-n` | '%%n' stores through a pointer nothing checks; use the value 'printf' returns |
| `printf-single` | '%%s' reads until a zero byte, and nothing says this pointer has one; declare it '__null_terminated' (a 'const char *' already is) |
| `printf-star` | nothing checks that this buffer holds as many characters as '%%.*s' is told to print; print it with 'fwrite(p, 1, n, file)', or pass a terminated string ('__null_terminated') |
| `private-field` | %0 is a field of %1, which is '_Private': its fields are used only inside '__unsafe', by the functions that keep its promises; call them instead |
| `promise-redecl` | %0 gains a promise (noreturn, pure, const, malloc, nonnull, alignment, restrict) its earlier declaration does not make; calls checked before here did not rely on it; put it on the first declaration |
| `range-designator` | '[a ... b] = x' runs 'x' once and copies the result into every element, so an owner or a call there would be shared by all of them; use a constant, or set the elements in a loop |
| `realloc-pointers` | %0 holds pointers, and the memory 'realloc' adds is not zeroed, so its pointers would be garbage; 'calloc' the larger array and move the elements over ('_Take' each owned pointer) |
| `redeclared` | %0 is a library function; include its header, whose declaration says what it accesses |
| `register-variable` | %0 is a CPU register, which compiled code uses for its own purposes, so a write to it can corrupt any function; annotate its declaration and each use of it '__unsafe' |
| `restrict` | 'restrict' promises that nothing else reaches this memory, and nothing checks it; leave it out |
| `restrict-indirect` | %0 has a 'restrict' parameter, which Safe C checks at each call; call it directly |
| `restrict-overlap` | Safe C cannot prove that '%0' and '%1' point into different objects, as 'restrict' on %2 requires |
| `returns-one-char` | this returns a pointer into a buffer as a pointer to one %0, so the caller can neither read it as a string nor index past it; return the index instead, or give the result a size ('__counted_by') |
| `scanf-arg` | scanf stores a whole value here unchecked; pass '&variable' of exactly the conversion's type, with no cast, that cannot be null |
| `scanf-plain` | scanf writes whatever the address is; pass '&' of a local variable that is not a count, or the name of a local array, or read a line with 'fgets' and convert it ('strtol') |
| `scanf-size` | this conversion can store %0 characters here, so the argument must be an array of at least that size; lower the width, or enlarge the array |
| `sort-size` | the element size must be the size of %0 (write it with 'sizeof'): with any other size the sort would mix or overrun its elements |
| `static-undefined` | %0 is 'static' and used, but this file does not define it: another file's function would be called instead, unchecked against this declaration; define it, or remove 'static' |
| `strerror-shared` | 'strerror' may write its text into one buffer every thread shares, so two threads calling it race; use 'perror', or print 'errno' as a number |
| `string-alias` | this buffer is checked for its terminator before the call, and %0 could change it after that; pass a string ('__null_terminated'), or a local array that no other argument can reach |
| `string-result` | the result is a string inside a buffer that can still be changed; search a string ('__null_terminated'), or use 'str_find' (text.h) |
| `switch-not-exhaustive` | this switch on '%0' does not handle %1, a tag value of the union it describes; add 'case %1:' (or 'default:') |
| `sync-copy` | %0 holds an '_Atomic' or a lock, and copying, assigning or clearing it whole touches them without the atomic operations or the lock; use its fields one by one with atomic operations |
| `system-header-function` | %0 is declared in a system header ('%1'), and code that calls it relies on what the library's does; use another name, define it '__unsafe', or, if the header is your own, include it with '-I' and put '#pragma clang safe_c legacy' at its top until it is ported |
| `tag-address` | %0 is a tag: changing it through a pointer would leave the union holding another member's bytes; assign it by name, together with the member |
| `tag-field-missing` | the union is tagged by '%0', but the struct has no field of that name; name the field that holds the tag, as in '_Tagged_by(kind)' |
| `tag-field-type` | the tag '%0' must be an integer or enum field, so its value can say which member is live |
| `tag-init-unknown` | the tag %0 is known only at run time, so the member initialized beside it may be the wrong one; set them together in a branch for each value |
| `tagged-member-address` | a pointer to %0 would outlive a change of the tag '%1', after which these bytes may be another member's (one that holds pointers); use the member by name, or copy its value out ('x = s.%2;') |
| `tagged-pointers` | a tag is not checked for a union that holds pointers or a '_Bool'; use a struct with one field per member and leave the others null |
| `take-count-expr` | '_Take' of this field would lose its bounds: its count is an expression the result cannot carry; count it with one field of the same struct, as in '__counted_by(n)' |
| `take-nonnull` | '_Take' leaves null behind, so '%0' must be declared '_Nullable' |
| `take-not-pointer` | '_Take' needs a pointer, not %0 |
| `take-operand` | '_Take' moves a pointer out of a field or global and leaves null behind, so it needs a pointer that can be assigned, such as '_Take(n->next)' |
| `take-shared-count` | the count of %0 is also the count of another pointer, which '_Take' would change; give each its own count |
| `terminator-step` | this may overwrite the terminator of a string; assign a character instead |
| `thread-variable-address` | %0 %select{is\|gives the address of}1 a '_Thread_variable', used only by name: a call may change it without saying so, so no pointer to it is made |
| `thread-variable-first` | the first declaration of %0 says '_Thread_variable', so that every use after it knows a call may change it |
| `thread-variable-invariant` | the '_Invariant' of %0 cannot be kept in a '_Thread_variable': nothing is known of its value between two uses |
| `thread-variable-own` | '_Thread_variable' goes on a 'static _Thread_local' variable: %0 would be shared by threads, or another file could declare it without the mark and make a pointer to it |
| `thread-variable-place` | '_Thread_variable' goes on a number or a struct, or on a function that returns a pointer to a number |
| `type-not-in-safe-c` | Safe C has no rules for this kind of type ('%0') |
| `types-file` | %0 here is believed as the library's contract, and nothing checks it; put it in a types file, a header that starts with '#pragma clang safe_c types' (types.md) |
| `types-file-alone` | a types file adds contracts to a system or legacy header's declarations; no such header declares %0 before here |
| `types-file-differs` | a types file restates %0 with other fields, types or layout than its definition, so none of its annotations is used; write each field as the definition does |
| `types-file-late` | a types file restates '%0' after the program uses it; what was checked before here did not know what the types file says, so include it before the first use |
| `types-file-marked` | %0 is annotated where the program defines it; restate it with the same annotations, or keep them only in the types file |
| `types-file-order` | '%0' is parameter %1 here and parameter %2 in the library's own declaration of '%3', so this types file describes the wrong parameter |
| `unchecked-copy` | %0 holds state its library or an '__unsafe' function manages (an '_Unchecked' or library-private pointer), so a copy would share it and both could free it; pass a pointer to the one you have |
| `union-alias` | a pointer to %0, a member of a union whose members have different types: the optimizer takes pointers to two of them as never overlapping, so a read could miss a write; use the member through the union, or copy it into a variable |
| `union-init-mismatch` | this initializer sets the tag to %0 but fills %1, which is not live for that tag; initialize the member the tag names |
| `union-member-unchecked` | %select{reading\|writing}0 %1 needs the tag '%2' known to be %3 here, or the union's bytes could be another member's; check it first (as in %select{'if (x.%2 == %3)' or 'case %3:'\|'if (x.%2)'\|'if (!x.%2)'}4)%select{\|, or set it ('x.%2 = %3;') before writing}0 |
| `union-member-untracked` | %0 is reached through something whose tag cannot be followed here (an array element or a call result); take a pointer to the struct first ('struct T *e = &a[i];') and check 'e''s tag before using 'e->...' |
| `union-member-unwritten` | the tag '%1' now names %0, but %0 has not been written since the tag changed, so the union still holds another member's bytes; write %0 first |
| `unsafe-function` | '%0' %1; use %2 |
| `valist` | nothing checks these arguments against the format; write one function annotated 'format(printf, ...)' that passes its own format and '...' on once, between 'va_start' and 'va_end' |
| `vector-index` | the lane index of a vector is not checked; use a constant, or store the vector into an array first |
| `vla-param` | a parameter whose row length is another parameter is not checked; pass one row at a time, or a flat array with '__counted_by(rows * cols)' |
| `vla-pointer` | the length in this pointer's type (%0) is not checked against what it points to; use a pointer to the element with '__counted_by(n)' |
| `vla-pointers` | a variable-length array is not zeroed, and %0 holds pointers, which would be garbage; use a fixed size, or 'calloc' |
| `vla-type-name` | a run-time array length in a cast or compound literal's type is not checked; give the length to a local variable-length array, or use a pointer to the element |
| `vla-type-write` | a write or a jump in an expression that a run-time array length's type evaluates is not checked; do it in a statement before it |
| `void-over-pointers` | %0 holds pointers, and as a 'void *' kept here its bytes could be overwritten (memcpy, memset, read), forging them; keep the pointer's own type, use 'const void *' if it is only read, or pass it directly in the call that needs 'void *' |
| `void-param-holds-pointers` | %0 holds pointers, and passing it as 'void *' lets %1 write any bytes into it, which can forge a pointer; pass a struct without pointers, give the parameter its real type, or convert in a small function annotated '__unsafe' that does only the cast (see 'void * callbacks' in adoption.md) |
| `when-duplicate` | tag value %0 is claimed by both %1 and %2; each value must name one live member |
| `when-missing` | member %0 of a tagged union does not say when it is live; add '_When(VALUE)' with the tag values for which it holds data |
| `wide-copy-unchecked` | %0 can write past the end of its destination, which nothing checks; use the size-bounded form, as in 'wcslcat(dst, src, N)' with N the destination's length in wide characters |
| `wide-format` | %0 is not checked: nothing compares its arguments with its format (wide formats have no checking in the compiler); format with 'snprintf' and convert, or pass the text to 'fputws' |
<!-- end generated:rules -->
