# Static bounds for C: the core language and its prover

Under `__bounds_proven` or `-fsafe-c-bounds=proven` (static-bounds.md), a bounds check in a C function is proven when the
file is compiled, or it is an error that names the check to write. This page describes how C is proven. Safe C++ container
accesses have their own prover (SemaSafeCBounds.cpp, static-bounds.md).

The C body goes through two steps, both in clang/lib/Sema/SemaSafeCCore.cpp:

1. **Lowering** reads the Clang CFG and AST and writes a small core language. It is the only code that reads C syntax.
2. **The prover** reads only the core. Each fact it may assume is an `assume` with its source, and each obligation is a
   `check` with its kind and the expression CodeGen keys the check on.

So a new syntax form is one case in the lowering, and the facts a proof trusts can be listed. `-mllvm -safe-c-print-core`
prints the core of each body. SemaSafeCReport.cpp turns an unproven check into the error and its suggested test.
SemaSafeCContracts.cpp reads the contracts.

## What is proven where

| | A function with proven bounds | Any other Safe C function |
|---|---|---|
| Bounds checks | proven, or an error; none at run time | run-time checks |
| `_Pre`, `_Post`, `_Invariant`, `restrict` | proven, or an error | proven, or an error |
| A call or a store ends the fact that a pointer in memory was tested for null | yes, unless the write cannot reach it | no: a null access traps |
| A call to a library function no types file describes | error | accepted |

Contracts are proven everywhere because either kind of function may call the other. A proven function relies on the `_Pre`
its callers prove and on the `_Invariant` every writer of a struct keeps.

## Contracts and effects

| Annotation | Meaning |
|---|---|
| `_Pre(cond)` | each call proves it; the body starts with it |
| `_Post(cond)` | `return` names the result; each return proves it; a caller knows it after the call. `return == 0 \|\| cond` says it only of a result that is not 0 |
| `_Invariant(cond)` after a struct | each write to a field it names keeps it, or a row of writes does, as below; every such struct satisfies it, however it is reached. `f[]` names every element of an array field |
| `_Invariant(cond);` in a loop body | proven on each arrival, known after it |
| `_Terminated(p)` in a `_Pre` or `_Post` | the bytes at `p` hold a 0 |
| `_Terminated(p + i)` there or in a loop's `_Invariant` | `i` is not below 0, and the bytes from `p + i` on hold a 0 within the bounds of `p`, as below |
| `_Writes(p, q)` | the call writes only what `p` and `q` point to; `_Writes()` lists nothing. Each is a parameter, a global pointer or array, or the address of a global or of its field: `_Writes(&count, &state.pos)` |
| `p->f[lo ... hi]` | each element of the array field `f` from index `lo` to index `hi`: one side of a comparison in a `_Pre`, a `_Post` or a loop's `_Invariant`, or what a `_Writes` lists, as below |
| `_WritesZero(p)` | as `_Writes`, and each byte written is 0 |
| `_Thread_variable` | on a program's own `static _Thread_local` number or struct, or in a types file: checked code uses it only by name and makes no pointer to it. In a types file also a function that returns the address of a number like that, as errno's does |

A condition compares sums of integers, each times a constant, joined by `&&`, and is read over mathematical integers:
`start + 2 * n <= size` does not wrap. The factors of one comparison add up to at most 2^32, so 128 bits hold its sums.
Sums and products of constants are read so too: `0u - 1` is -1. Other operators on constants, such as `/` and `<<`, give what
C gives.

`_Pre` and `_Post` may name an integer `*p` or `p->f` of a parameter `p`: in a `_Pre` its value at the call, in a `_Post` its
value at the return, through the pointer the caller passed, so the body may not assign `p`. Both sides read the same
address, so nothing is claimed of the pointer itself. After a call its effects end facts first, then its `_Post` holds. A
pointer that may be null, a bit-field, a member of a union, a volatile or atomic integer and one held under a lock cannot
be named, and neither can what a second pointer leads to (`p->q->n`).

`_Pre(s->heap[1 ... s->heap_len] < n)` says that each element from index 1 to index `s->heap_len` is below `n`. Both
ends are included, as in GNU C's `case 1 ... 9`, and a number before the dots needs a space. `lo`, `hi` and the other
side are sums as above, and the other side has no range of its own. Where `lo` is above `hi` there is no element, and
the condition holds. An index the array does not have names no element, so the condition proves no index in bounds. `p`
is a parameter and `f` an array of integers that the `_Invariant` of the struct bounds with `f[]`: no pointer to an
element of such an array exists, so only a store through the struct changes one. The struct's own `_Invariant` keeps
`f[]`, since a range there would have to hold again after each change of its ends. A comparison that the struct's
`_Invariant` already gives is a warning (`-Wredundant-range`).

`_Writes(s->heap[1 ... s->heap_len])` lists only these elements, with `lo` and `hi` as they are at the call. In the body,
each store to an element of `s->heap` proves that its index is one of them, and so do both ends of what a call there
lists. Where the core cannot read an end, or the parameter carries bounds (`struct heap s[1]`), every such store
and call is an error. As for any `_Writes`, what `__unsafe` code writes is its author's promise, and so is a parameter it
assigns. A `_Writes` lists one range of an array.

Writes in a row to one struct are checked against its `_Invariant` once, after the last: `r->pos++; r->len--;` keeps
`pos + len <= 63`, though the first write alone may not. A row is made of whole statements that follow each other in a
block, or of the operands of a comma, and writes through one variable that they do not change. These end it: a call, a
branch, a loop, a label, a return, a declaration, a statement expression, a copy of a struct, a volatile or atomic
access, an access to a field of the same struct type by another path, and a store to a struct that may be around the one
written. While a row is open nothing is known from the `_Invariant` of any struct of that type, since another pointer
may lead to the struct being written. A write that reads such a field to stay in bounds is refused there. `f[]` is still
checked at each store.

A signal can arrive inside a row, so a handler does not read a struct with an `_Invariant`, whole or by field (SC0029).
The ownership check finds this; with that check off, a handler is trusted.

A body is checked against its own `_Writes`: a store reaches a listed object, a field or element inside one, or what a
listed pointer points to, and the body does not repoint a listed pointer. An element of an array and a member of a union
cannot be named; the array or the union is. A types file may give any of these to a library function or to a program's
own legacy code; there, and on `__unsafe` code, they are believed. The effects of every declaration of a function are
merged.

A null argument for a listed parameter writes nothing, so `strtol(s, NULL, 10)` is allowed in a body that lists nothing. So
is `fflush(NULL)`, although it writes every open stream: checked code cannot read inside a `FILE`, so no fact is lost.

A call may change a `_Thread_variable` without listing it. No pointer reaches one, so the change ends no fact about other
memory, and the prover keeps no fact about the variable: each read of it is a new unknown value (for a function's variable, the
load through a new call's result). The C prover names no such variable (the C++ one does); errno is one because its types file says so.
A store to one has an empty row for the same reason, so `errno = 0` ends no fact. A contract does not name one. The
null check drops what a test of one showed at each call.

A program's own variable is `static`: another file could declare one that is not without the mark, and pass its address
here. The mark comes before the first use of the name.

The effects of a call are its row, and a store has one too:

```
row ::= { eff, ... }                  only these effects
      | any | any except p, ...       any memory a pointer can reach, with no store through these arguments
eff ::= target p : T [zeros]          what p points to, written as a T, or as nothing but zeros
      | segment p, lo ... hi          the elements lo to hi of the array at p
      | object p | escaped-object p   the whole object at p: a union member's store, an array too large to list; or
                                      only if some memory may hold its address
      | ends x | changes p            ownership's, below
```

A call with no `_Writes` has the row `any`, except its arguments that are pointers to const. `store T p, v` writes the bytes
of one `T` at `p`, and nothing but zeros where `v` is 0.

One rule says what stays true after a row: a fact holds unless some effect may change the memory it reads. An effect may
not change a slot whose address does not escape, a place its type cannot hold (an `int` write leaves a pointer field, and
a store of a pointer leaves an `int`), or, for a string's 0, anything when it writes only zeros. A write of `void` or of
an incomplete struct may change anything. The empty row ends no fact.

## Ownership

Ownership is two more facts and two more effects, under the same rule: a fact holds unless some effect of the row ends it.

| Fact | Meaning |
|---|---|
| `owns x` | this function frees, moves or returns what `x` holds. At a return, one that is left is a leak |
| `live p in x` | `p` points into what `x` owns or, for a parameter `x`, points to. It may be copied freely |

| Effect | Ends |
|---|---|
| `ends x`: `x` is given away | `owns x`, and each `live p in x` |
| `changes p`: something `p` reaches may be freed or moved | each `live q in x`, where `p` points into `x`, except `p` itself, what `p` came from, and pointers into other fields |

So an instruction is one triple, `{owns, live, bounds} code {...} ! row`:

| Code | Triple |
|---|---|
| `drop(x)`, for a `T *_Owned` | `{owns x} drop(x) {} ! ends x` |
| `touch(p)`, for a `T *` where `T` holds a pointer, and `p` is not from a `const T *` | `{live p in x} touch(p) {live p in x} ! changes p, any` |
| `bump(&p->v)`, for an `int *` | `{live p in x} bump(&p->v) {live p in x} ! any` |
| `peek(p)`, for a `const T *` | `{live p in x} peek(p) {live p in x} ! any except p` |
| `t = _Take(p->next)` | `{live p in x} t = _Take(p->next) {owns t} ! changes p, target p->next` |

If a call `changes p`, no other argument points into the same `x`, unless the two are in different fields.

- The effects come from the types a program writes; there is no annotation for them. `const` alone does not decide: a
  function that calls back may change what a `const void *` it passes on points to.
- `ends` and `changes` are apart from the writes. `_Writes(b)` says which bytes a call writes, not what it frees.
- How often a pointer is used (a usage count, a coeffect) would state `owns` and not when a `live` ends.

The core states this and does not check it. The ownership check does (clang/lib/CIR/FrontendAction/SafeCOwnership.cpp), on
ClangIR, with more: leaks, pools, views, which function frees. So the printed core shows no `ends` or `changes`. It runs
where the only errors are a bound, a contract or a nonnull pointer that is not proven. Any other error stops it.

## The core language

One flat address space. A local, a parameter and a compound literal is a frame slot; a register holds an instruction's
result. A pointer carries its bounds.

| Form | Meaning |
|---|---|
| `slot s`, `global g` | an address |
| `op` | integer or pointer arithmetic, wrapping at the type's width |
| `narrow p, n` | `p` with bounds `[p, p + n)` |
| `lower p`, `upper p` | the ends of `p`'s bounds |
| `load`, `store` | one scalar |
| `havoc` | a value nothing is known of: a volatile or atomic read, a read of a variable marked `_Thread_variable`, an uninitialized local, a read unsequenced with a store to its place |
| `length p` | the length of the string at `p` |
| `call f(args) ! row` | a call and its effects |
| `assume cond source` | a fact, and why it is believed |
| `check cond kind expr` | an obligation |
| `br`, `cond_br`, `ret` | control flow; a `switch` is a `cond_br` per case |

A construct the lowering does not know becomes a call of an unknown function that gets the address of each operand, so it
ends facts and never adds one.

An initializer that can read its own variable starts with a call that writes the whole variable: codegen has filled it
with zero bytes by then. The variable is named in the initializer, or a `goto` back past the declaration sets it again
while its address is taken. The write is repeated after a label, a jump and an empty block, where control may have
come from outside the initializer.

Conditions are comparisons, `bounds(p, n)`, `room(p, n)`, `not_below(p)`, `terminated(p)`, `apart(p, q)`,
`no_wrap(a op b)`, `segment(p, lo ... hi) < n` and `when t: c`, which says that `c` holds wherever the test `t` does. The test is a comparison or `nonnull(p)`.

A count's `*` and `+` must not wrap: `if (h * w > n) return; f(q, h, w);` with `f`'s parameter counted by `rows * cols`
is refused, since `h * w` is 0 for two factors of 65536. The run-time check traps there too. An argument may wrap: it is
the value the callee gets. A pointer that already has a count gives the fact back: inside `f`, `rows * cols` does not
wrap, since each caller has checked it. A call gives the same fact about the count of what it returns where the function
is defined before the call and none of its returns is `__unsafe` or in a system header: each was checked. For any other
function the count is only stated, as in a types file, and nothing has checked its arithmetic.

An unsigned `a + b` also fits where it is not below `a`, and a signed one where the sum and one operand are not below 0.

## The prover

A state per block, joined where blocks meet and widened at loop heads. It holds:

- cells: what each place holds. A place is an offset in a slot, past an index's bytes where there is one, or an offset
  from a pointer value, where `p + i * size` is one value while `p` and `i` keep theirs; a load names what its place
  holds until a write may reach it;
- difference bounds `x - y <= c` between registers, places and names;
- pointers as a base and an offset, with a hull of the arms where branches meet;
- facts that hold while a pointer is not null, or while a stored comparison is true;
- for a buffer, the offset of a 0 stored in it.

A sum, a difference or a product of two values is a numbered term, and `a + b` and `b + a` are the same one. So is a
value plus a constant, or a value converted, where it may wrap: `(size_t)n` computed twice from one `n` is one term.
Wrapping such a term again to as many bits or fewer is wrapping once, so `(int)(x - 1u)` is `x - 1` where `x >= 1`. A
write leaves the terminator of a string literal in place, except with `-fwritable-strings`.

A bounds check that the difference bounds do not settle is tried as a linear proof over those terms, at most 16384 steps
per proof; past that it is unproven. A value too large for a fact (67 bits) is dropped, never rounded. The numbers of a
linear proof grow as they need to, so no step of a proof wraps. A quotient by a constant `k` is related to what was
divided where a comparison reads it: `k * (x / k) <= x` where `x >= 0` or `x / k >= 1`, and the two are at most `k - 1`
apart.

With `-mllvm -safe-c-refuse-hard-index=true` (off by default) an access is also refused where its proof needs what a
mask, a shift, a division or a remainder by a variable says of another variable, as `x & (n - 1) <= n - 1` does. This
holds for such an operation in the index, and in a value that a local variable the index reads is set to; a field, an
array element, a call's result, a variable set to a second variable, and a mask with a constant on either side are not
followed. An access proven the first time is proven again with a constant range as the only result of those
operations, and keeps its proof where that succeeds. So a test of the index right before the access is enough, and so
is a constant bound on the divisor of a remainder that is known before it. The notes name the operations. The second
proof only takes proofs away, and only where Safe C then reports an error; `__unsafe` code keeps the first.

Two products by the same factor `w >= 0`, of any types, are related where neither wraps: `j - h <= c` gives `j * w <= h
* w + c * w`, so `j < h` and `i < w` put `q[j * w + i]` inside `h * w` elements. A product does not wrap if its factors'
ranges say so, if a test such as `h <= MAX / w` was passed, or if its other factor is between 0 and that of a product by
`w` that does not.

A condition that sums several values bounds one of them where the linear proof meets it: from `start + ahead <= size`
and `n <= ahead` follows `start + n <= size`, and `ahead -= n; start += n;` keeps the first. The proof subtracts the
whole condition, times what the shared value is multiplied by, and goes on with the rest. The shared value may also be a
constant away from one the condition names. A condition that the ranges of its values imply, or that a stronger one with
the same values does, is not tried.

Where branches meet, a condition that one of them states is kept if every other branch proves it of the values it holds
in their place, in at most 3 steps, and if every value in it was computed on each way there. So `if (n > size - used) if
(!grow(b, n)) return 0;` leaves `used + n <= size` after it, from the test on one side and from the `_Post` of `grow` on
the other. A loop head keeps only what each arm states.

A pointer that is null on one way keeps where the other ways leave it: after `q = c ? p + b : 0`, `q` is null or `b`
past `p`. This needs one value that every way holds and that says the offset, or the size, on each way where `q` is not
null; a loop head has none. What such a way shows, as `b >= 0` in `q = b >= 0 ? p + b : 0`, holds again where `q` is
tested not null, and where a check asks for bounds only of a pointer that is not null.

A register is what its instruction says (`t = left - 1`) only where that instruction has run on each way there: each
state holds the set of these registers, and a join takes what all its arms have. After a loop or a branch that may not
run, `t` is the value of an earlier `left`, or has none, and a proof does not replace it by `left - 1`.

A factor may also be replaced by its largest value, so `(j & 1) * w + k` with `k < w` stays inside `2 * w` elements. A
factor that is another value plus a constant is expanded where that sum does not wrap: rows of `w + 1` elements, as in
`(w + 1) * j + k`, need a bound on `w`.

A product of up to eight values is one product however it is grouped or ordered, where no part of it wraps. So `(j * w +
i) * c + k` is inside `h * (w * c)` elements where `j < h`, `i < w` and `k < c`. A part does not wrap where a larger
product by the same factors, each at least 1, does not. A factor may be below 0 where it is in a product known to be at
least 0, as in `d * c > 0`.

The bounds of a product by a constant above 0, or of a sum, that does not wrap bound its operands too. So where `n` and
`r` are in 1..4, `case 10` of `switch (n * 8 + r)` knows that `n` is 1 and `r` is 2.

At a loop head, a pointer or an index that steps with a counter is related to it. If both rise, the prover guesses that
`p - k * i` keeps its value from the loop's entry. If the counter falls, as in `while (n--) *p++ = 0`, it guesses that
`p + k * i` does. A guess is made once each time the loop is entered, and is lost if a later visit or the edge check
does not confirm it. So a row pointer `p = b + j * w * c` that steps by `c` for each `i < w` stays inside `b`. A guess
that starts at a variable needs a counter that a test compares, and one way into the loop.

The step may be a variable `n` that the loop does not change. The prover then guesses that `p - n * i` keeps its value.
Here the counter must start at 0, rise by 1 and be compared by a test, and `p + n` must not wrap. The range of `p` comes
from the range of that value and of `n * i`, so `n` and the counter's limit need known bounds (`n >= 1 && n <= 4`). A
counter that falls, or that starts elsewhere, is related to a constant step only.

A loop may add a variable step to a pointer or an index and take the same step from what is left, as in `while (left) {
k = left < 64 ? left : 64; use(p, k); p += k; left -= k; }`. The prover then keeps `p + left`, whatever `k` is each time,
so `p` stays inside a buffer that held `left` at the start. Both steps must be the same value on every way round the
loop, and neither may wrap.

A pointer that carries its bounds (`__indexable`, `__bidi_indexable`) and comes from a parameter, a load or a call gets
names for its offset and its size, where the function reads a pointer's bounds. So `__ptr_upper_bound(p) - p >= n` proves
an access to `n` bytes. Some things C programmers do not expect follow from what those pointers are:

- An `__indexable` pointer may be past its upper end, so its size may be negative. `(size_t)(__ptr_upper_bound(p) - p) >= n`
  proves nothing alone: a negative size becomes a large number. Compare the signed difference.
- The bounds of a pointer that comes from two objects of different sizes may be larger than the size the prover keeps, so
  their upper end is not known, unless a name states it.
- A step of an `__indexable` pointer, and a conversion to one, must be proven to stay inside its bounds or at most
  2 * 2^56 bytes past their end, so that its address never wraps around to below them. A parameter, a load and a call's
  result rely on it. So a step from a parameter needs a test first (`n >= 0 && n <= __ptr_upper_bound(p) - p`), also in a
  loop, or a counted number of steps from a known object. Upstream's run-time check stops a program that wraps.
- The lower end of an `__indexable` pointer is the pointer itself, so a step raises it. Within one function the prover
  still allows an access below the raised end, down to where the pointer's bounds started: it is in the same object. A
  run-time check would stop there.

A value tested not 0 stays so through what it came from: a call's guarded `_Post`, a flag (`int s = *p == '-'`), and a
conversion that is 0 only where its operand is. `(unsigned char)*p` is one. `(char)c` of an `int c` is not, as
`(char)256` is 0, unless `c` is known to be nearer to 0 than 256. So `while (isspace((unsigned char)*p)) p++` steps
over no terminator.

Where `a | b` is 0, both are. A narrower type may hold 0 for an `a | b` that is not 0, and then says nothing of either.
`a | b` is below each power of two that both are below.

`strlen(p)` is the distance to the first 0 of the string at `p`. Until a store or a call that may write the string,
`p[n]` is a 0 for `n = strlen(p)`, and `__unsafe_null_terminated_to_indexable(p)` gives `n + 1` bytes, the last of them
the 0.

`_Terminated(p + i)` says three things: `0 <= i`, `p` is not below its bounds, and some byte from `p + i` to the end of
`p`'s bounds is 0. So the bytes up to `p + i` are in bounds too. `i` is a sum as a comparison has, and may name `return`.
A scanner that takes an index and returns a later one states where the string still ends:

```c
static size_t line(const char *__bidi_indexable text, size_t from)
    _Pre(_Terminated(text + from))
    _Post(from <= return && _Terminated(text + return)) _Writes();
```

A 0 is kept as the count of bytes from an object's address to it. A store into the same object keeps it where the bytes
written are all before the 0 or all after it. So `text[out] = text[in]` with `out <= in` and `text[in] != 0` leaves the
string that starts at `text + in` as it was.

The proof of a function is a triple `{state} block {state} ! row` for each block. Finding the states, by joins, names and
widening, is a search, and its result is checked: each block runs once more from its final state, and for each edge the
state at its end must imply the state of the block it enters, with that block's names replaced by what the edge gives them
(`Edge`; `edgeStable` in the Lean judgment). If one edge does not hold, nothing in the function is proven.
So a fault in the search loses proofs and makes no wrong one. A fault in what the search and the check
share, such as the linear prover, is not caught. The check runs in every build.

A fact on a range of elements gives the value of an element loaded from inside it. A store to an element keeps the
fact where the value satisfies it or the index is outside it. Any other store leaves the parts before and after the
index, and adds the stored element as a range of its own; the index and the ends may be variables. A call that lists a
range leaves the parts outside it, and its `_Post` gives back what it says of the inside. A store to another field ends
none of these facts, and neither does a write of a type that cannot hold the struct. To prove a range, the prover joins
facts that each start where the last ended or before. A loop keeps a fact that holds on entry and after each pass, also
where an end moves with a counter; where it finds none, state the range in an `_Invariant`. The bounds that a loop's
`_Invariant` states are also ones that widening stops at, as those of a comparison are.

A condition over several variables that a contract states, such as `8 * k + left <= 32`, is tried at each place where
branches meet, the head of a loop among them, and is known after it where every way in proves it. The conditions are
those of a loop's `_Invariant` and of a `_Pre`, `_Post` or `_Invariant` that was not proven yet, at most 64 in a
function. Where a branch lacks a part of one, that part is tried at the joins before it, in at most 4 rounds.

A pointer that every pass of a loop moves by a multiple of one constant `k` is at the start of the loop plus a multiple
of `k`. A test `p < end` then leaves room for the rest of the last step, as in `do { } while (*++p == *++q && p < end);`
where the bytes from the start to `end` are a multiple of 2. The way in and each way back prove the distance; a guess
that one of them does not prove is dropped and the loop is taken again. An integer that counts so has no such fact,
since its sum may wrap.

A slot whose address escapes loses its facts at each call or store that may reach it. A callee that only reads an argument,
or that keeps no copy of it, does not make the slot escape.
A store to a slot keeps every fact on memory that is reached through the value a pointer parameter had at the call: the
slot was made later, so that value does not lead to it (`Row.bytes_apart`).

## What a proof trusts

1. The lowering, from the CFG and AST to the core.
2. That the C++ prover's rules for one instruction, for a branch and for an edge match the Lean ones (below). The search
   for the states is not trusted.
3. Ownership: each access is through a pointer that is `live`, so not to a dead frame or a freed block. The ownership
   check decides this, so a proof from a build with ownership off is not sound.
4. `__unsafe` code hands checked code no pointer to a `_Thread_variable`. Checked code cannot make one.
5. Safe C's cast rules: no integer load reads the bytes of a stored pointer, and `__unsafe` code hands checked code no
   `char *` into memory that holds pointers. The typed write rows rest on this. Checked code cannot cast `const` away,
   and `__unsafe` code writes through no pointer to const it was given: a string keeps its 0 across a store when only
   views to const of it are left.
6. Each `assume` no check proves: a types file's declarations, `__unsafe` code, C library results, the count of a
   `__counted_by` parameter, a `__single` pointer at a whole object, and no object above 2^56 bytes, which is all the
   address space a 64-bit processor gives a program.
   One of the declarations says that `isspace(0)` is 0. The C standard leaves that to the locale. It is so in the C
   locale and in every locale Apple's libc, glibc, musl, bionic and picolibc ship. `localedef` accepts a locale that
   says otherwise. Another says that `fgets` ends its buffer with a 0 where its result is not null, which includes that
   its result is null for a size that is not positive. Those five C libraries and FreeBSD's do so.
7. A function a library calls back (a `qsort` comparison, a stream's handler) keeps the program's invariants.

## Lean

safe-c-lean/SafeC/BoundsCore*.lean model the core and its rules.

| File | Holds |
|---|---|
| BoundsCore.lean | syntax, semantics, the judgment, one switch per rule |
| BoundsCoreSound.lean | `bounds_sound`: an accepted program reaches no failing check |
| BoundsCoreHoles.lean | for each switch, a program that goes wrong with it off |
| BoundsCoreRows.lean | effect rows, the frame rule, and the triple `{A} code {B} ! row` |
| BoundsCoreSegment.lean | ranges of elements: read, shrink, join, grow, store, a call that lists a range, and an edge, with a program state that breaks a wrong read, store, grow, call and alias rule |
| BoundsCoreStride.lean | a loop's pointer moves by a multiple of a constant: enter, step, the bound it lowers, and an edge, with a number that breaks the rule for a wrong step, a wrong entry and a counter that wraps |
| WriteRow.lean | `row_sound`: a row of writes checked after the last, with a program that goes wrong for each rule of a row, and for a handler that reads such a struct |
| CoreRow.lean | `holds_after`: after a row, exactly the ownership facts hold that no effect of it ends; and what a `free`, a move, a store, a `_Take` and a call end in Core.lean's checker, whose accepted programs reach no use after free (`core_sound`), is what their rows end. The preconditions, new borrows, joins, and a call that takes an owner only if it succeeds are not stated as rows |
| BoundsCoreCells, Facts, Keep, Mul, Terminated, Check, Alloc | the prover's kept facts, arithmetic, strings, and an allocator written in the core |

The model has one integer width, fixed-size slots and no types on memory; in the frame rule, which types a cell may hold is a
parameter. So variable length arrays, `or`, `xor`, `lower`, `upper`, pointer differences and indirect calls are outside it.
The ownership model is apart from the bounds one, and has no fields that are separate, no pools and no callbacks.
The theorems are about the rules, not about the C++ code: tests cover that link.

## Tests

- clang/test/Sema/safe-c-core-*.c: the lowering's output, and accepted and refused programs, each accepted access with a
  one-past twin that is refused.
- clang/test/Sema/safe-c-core-edges.c: a join made wrong with `-safe-c-bounds-join=false` proves nothing.
- safe-c-notes/ports/bounds-fuzz.py makes random programs from 'shapes', builds the accepted ones with run-time checks and
  runs them. A check that fires where the prover accepted is a wrong proof. Run it for each change to the prover, and add a
  shape for each hole it did not cover.
- safe-c-notes/ports/alias-fuzz.sh does the same for writes through aliases, against AddressSanitizer.
- safe-c-notes/ports/test-ports.sh builds heatshrink, minmea and lz4 with proven bounds.

## Limits

- A product of more than eight values, or one with a part that may wrap, is compared only as it is written. A product of
  exactly eight is expanded and its product with an index is not, so `j * p + i` is not proven for such a `p`. For a
  count of three factors, test that each is at least 1: a product that fits says nothing of its parts where a factor may
  be 0.
- A square is not expanded into bounds: `j * j + 2 * j` is not related to `(j + 1) * (j + 1)`.
- An index that starts at a variable with no known upper limit and steps with a counter is not related to the counter:
  their difference might wrap.
- A test `h <= MAX / w` counts only where `h >= 0` and `w >= 1` are known before it, so test the signs first.
- A variable is related to at most two rising and two falling counters of a loop: the one of the smallest step and the
  one of the largest step, where a counter that a comparison names comes first.
- `while (p < end) *p++ = 0` on an `int *__indexable` is not proven: its size need not be a multiple of the element, so
  the last element may be a part of one. `while (end - p >= 1)` is.
- An index that rises while the counter falls is related to it only if it is a pointer's offset.
- A pointer with bounds but no stated size (`__indexable`) holds nothing the prover can use until it is compared with
  `__ptr_upper_bound(p) - p`. A parameter can be declared `__counted_by(n)` instead.
- A range of elements is stated only of an array field that `f[]` bounds, and compares each element with one value: an
  order between elements, or a bound that differs by index, cannot be stated.
- Writing a flexible array member's count is rarely proven.
- After a call whose `_Post` is `return == 0 || _Terminated(p + i)` with an `i` that may not be 0, nothing is known of
  the 0. `_Terminated(p)` there is known.
- One 0 is known after each address. Of `_Terminated(p + i) && _Terminated(p + j)` the later one counts.
- A pointer variable of unknown bounds keeps the bytes up to the first 0 stated of it. So a 0 that a later call states
  further on does not make more of it usable. A parameter does not have this limit.
- A loop's `_Invariant` takes `_Terminated(p + i)` of a pointer variable, not of an array or a field.
- A string's terminator is known only from a string literal, a stored 0, `snprintf`, `fgets`, `strlen`, `_Terminated`,
  or `__unsafe_null_terminated_to_indexable`.
- `strlen(p) > 0` does not prove that `p++` is allowed. Test the byte: `*p != 0`.
- Only bounds and contracts: null, overflow, division and shift traps stay.
- Nothing is known of an integer wider than 128 bits: convert it to a narrower type, then test it.
- C only, and only for 64-bit addresses: on a 32-bit target a step of an `__indexable` pointer may wrap.
