-- Static bounds over the prover's core language (safe-c-notes/core-language.md). One flat address space
-- of cells, each an integer of one width or a pointer with its bounds; each function's frame is fixed cells, the
-- globals are fixed cells, and the allocator is code. Blocks end in `br`, `cond_br` or `ret`. Facts are any
-- predicate on the state; a store or a call keeps a fact only as its rule allows, and a call's rule reads the
-- callee's contract and keeps the cells of the caller's slots that do not escape. The escape set is a certificate
-- whose closure under each instruction is checked. A function with no body is trusted to meet its `_Post` and to
-- write only what its arguments and the globals reach (`Described`). The call graph has no cycle (`NoRec`).
-- An `assume` that is false ends the run in `trust`, which the theorem allows: the `assume`s are the trust.
namespace SafeC.BoundsCore

def upd {α : Type} (f : Nat → α) (x : Nat) (v : α) : Nat → α := fun y => if y = x then v else f y

def updI {α : Type} (f : Int → α) (x : Int) (v : α) : Int → α := fun y => if y = x then v else f y

def M : Int := 2 ^ 31

def wrap (z : Int) : Int := (z + M) % (2 * M) - M

/-- A cell's value: an integer, or a pointer at `a` that may reach the cells `[lo, hi)`. -/
inductive Val where
  | int (z : Int)
  | ptr (a lo hi : Int)
  deriving DecidableEq

def Val.toInt : Val → Int
  | .int z => z
  | .ptr a _ _ => a

/-- The pointer `v` may reach cell `y`. -/
def Val.Meets : Val → Int → Prop
  | .ptr _ lo hi, y => lo ≤ y ∧ y < hi
  | .int _, _ => False

inductive Opd where
  | reg (r : Nat)
  | lit (z : Int)

inductive Op where
  | add
  | sub
  | mul
  /-- C's `%`: the remainder of the division rounded toward 0; a divisor of 0 is undefined. -/
  | rem
  /-- C's `&` of two 32-bit integers, two's complement. -/
  | band
  /-- C's `|` of two 32-bit integers, two's complement. -/
  | bor
  /-- C's `/`: division rounded toward 0; a divisor of 0 is undefined. -/
  | div
  /-- C's `<<` of 32-bit integers: undefined for a negative operand or a count outside `[0, 32)`. -/
  | shl
  /-- C's `>>` of 32-bit integers, arithmetic: undefined for a count outside `[0, 32)`. -/
  | shr
  /-- A comparison of two integers: 1 where it holds, else 0, as C's. -/
  | lt
  | le
  | eq
  | ne

/-- What a `when` asks first. A pointer to address 0 with bounds is not null: null is the integer 0. -/
inductive Test where
  | nonnull (p : Opd)
  | le (a b : Opd)
  | ne (a b : Opd)

/-- A comparison of the values' integers, `a > b` and `a >= b` written as `lt b a` and `le b a`; or `bounds p n`:
`p` is a pointer, `n` an integer, and `[p, p + n)` lies inside `p`'s bounds. -/
inductive Cond where
  | lt (a b : Opd)
  | le (a b : Opd)
  | eq (a b : Opd)
  | ne (a b : Opd)
  | bounds (p n : Opd)
  /-- `p` is null (`.int 0`), or not below its lower bound: what a conversion to `__indexable` checks. -/
  | notBelow (p : Opd)
  /-- `n` bytes fit between `p` and its upper bound; a null `p` (`.int 0`) has room for none. -/
  | room (p n : Opd)
  /-- `p` is a pointer, and some cell from `p` up to `p`'s upper bound holds 0: a terminated string from `p`. -/
  | terminated (p : Opd)
  /-- No cell is within the bounds of both `p` and `q`: what a call checks of a `restrict` parameter's argument
  and each other pointer argument. -/
  | apart (p q : Opd)
  /-- `a + b`, or `a * b` where `mul`, is between `lo` and `hi`, its type's least and greatest values: what the
  run-time check of a count asks of the count's arithmetic. -/
  | fits (mul : Bool) (a b : Opd) (lo hi : Int)
  /-- `c` holds wherever the test `t` does. -/
  | when (t : Test) (c : Cond)

inductive Inst where
  | op (r : Nat) (o : Op) (a b : Opd)
  /-- `r := narrow(p, n)`: `[p, p + n)`, which must lie inside `p`'s bounds; a null `p` gives null. -/
  | narrow (r p : Nat) (n : Opd)
  | load (r a : Nat)
  | store (a : Nat) (v : Opd)
  | slot (r s : Nat)
  | global (r g : Nat)
  | havoc (r : Nat)
  /-- `r := length(p)`: the length of the null-terminated string `p` points to. -/
  | length (r p : Nat)
  | call (r f : Nat) (args : List Opd)
  | assume (c : Cond)
  | check (c : Cond)

inductive Term where
  | br (b : Nat)
  | condBr (c : Cond) (t e : Nat)
  | ret (v : Opd)

structure Block where
  insts : List Inst
  term : Term

/-- A function with a body. Slot `s < nslots` is the cells `[base + off s, base + off s + size s)`. Its contract
is over its arguments and its result. -/
structure Fn where
  base : Int
  off : Nat → Int
  size : Nat → Int
  nslots : Nat
  blocks : List Block
  pre : List Val → Prop
  post : List Val → Val → Prop

inductive Callee where
  | code (fn : Fn)
  /-- A function with no body: `impl` gives its result and the memory after it, `none` its UB. -/
  | ext (impl : List Val → (Int → Val) → Option (Val × (Int → Val))) (pre : List Val → Prop)
      (post : List Val → Val → Prop)

def Callee.pre : Callee → List Val → Prop
  | .code fn => fn.pre
  | .ext _ pre _ => pre

def Callee.post : Callee → List Val → Val → Prop
  | .code fn => fn.post
  | .ext _ _ post => post

/-- Global `g` is the cells `[gAt g, gAt g + gSize g)`. -/
structure Prog where
  fns : Nat → Callee
  gAt : Nat → Int
  gSize : Nat → Int

/-- The running function's registers, the memory, and how many `havoc`s have run. -/
structure St where
  reg : Nat → Val
  mem : Int → Val
  t : Nat

def St.set (st : St) (r : Nat) (v : Val) : St := { st with reg := upd st.reg r v }

def St.store (st : St) (x : Int) (v : Val) : St := { st with mem := updI st.mem x v }

def Opd.eval (st : St) : Opd → Val
  | .reg r => st.reg r
  | .lit z => .int z

def Test.eval (st : St) : Test → Bool
  | .nonnull p => decide (p.eval st ≠ .int 0)
  | .le a b => decide ((a.eval st).toInt ≤ (b.eval st).toInt)
  | .ne a b => decide ((a.eval st).toInt ≠ (b.eval st).toInt)

def Cond.eval (st : St) : Cond → Bool
  | .lt a b => decide ((a.eval st).toInt < (b.eval st).toInt)
  | .le a b => decide ((a.eval st).toInt ≤ (b.eval st).toInt)
  | .eq a b => decide ((a.eval st).toInt = (b.eval st).toInt)
  | .ne a b => decide ((a.eval st).toInt ≠ (b.eval st).toInt)
  | .bounds p n =>
    match p.eval st, n.eval st with
    | .ptr x lo hi, .int k => decide (0 ≤ k ∧ lo ≤ x ∧ x + k ≤ hi)
    | _, _ => false
  | .notBelow p =>
    match p.eval st with
    | .ptr x lo _ => decide (lo ≤ x)
    | .int z => decide (z = 0)
  | .room p n =>
    match p.eval st, n.eval st with
    | .ptr x _ hi, .int k => decide (x + k ≤ hi)
    | .int z, .int k => decide (z = 0 ∧ k ≤ 0)
    | _, _ => false
  | .terminated p =>
    match p.eval st with
    | .ptr x lo hi => decide (lo ≤ x) && (List.range (hi - x).toNat).any (fun i => st.mem (x + i) = .int 0)
    | _ => false
  | .apart p q =>
    match p.eval st, q.eval st with
    | .ptr _ lo hi, .ptr _ lo' hi' => decide (hi ≤ lo ∨ hi' ≤ lo' ∨ hi ≤ lo' ∨ hi' ≤ lo)
    | _, _ => true
  | .fits mul a b lo hi =>
    let x := (a.eval st).toInt
    let y := (b.eval st).toInt
    let v := if mul then x * y else x + y
    decide (lo ≤ v ∧ v ≤ hi)
  | .when t c => !t.eval st || c.eval st

def Op.apply : Op → Val → Val → Option Val
  | .add, .int x, .int y => some (.int (wrap (x + y)))
  | .sub, .int x, .int y => some (.int (wrap (x - y)))
  | .mul, .int x, .int y => some (.int (wrap (x * y)))
  | .rem, .int x, .int y => if y = 0 then none else some (.int (wrap (x.tmod y)))
  | .band, .int x, .int y => some (.int (BitVec.ofInt 32 x &&& BitVec.ofInt 32 y).toInt)
  | .bor, .int x, .int y => some (.int (BitVec.ofInt 32 x ||| BitVec.ofInt 32 y).toInt)
  | .div, .int x, .int y => if y = 0 then none else some (.int (wrap (x.tdiv y)))
  | .shl, .int x, .int y => if 0 ≤ x ∧ 0 ≤ y ∧ y < 32 then some (.int (wrap (x * 2 ^ y.toNat))) else none
  | .shr, .int x, .int y => if 0 ≤ y ∧ y < 32 then some (.int (wrap (x.fdiv (2 ^ y.toNat)))) else none
  | .add, .ptr a lo hi, .int y => some (.ptr (a + y) lo hi)
  | .sub, .ptr a lo hi, .int y => some (.ptr (a - y) lo hi)
  | .lt, .int x, .int y => some (.int (if x < y then 1 else 0))
  | .le, .int x, .int y => some (.int (if x ≤ y then 1 else 0))
  | .eq, .int x, .int y => some (.int (if x = y then 1 else 0))
  | .ne, .int x, .int y => some (.int (if x ≠ y then 1 else 0))
  | _, _, _ => none

/-- The length of the string at `x` inside `[lo, hi)`: the least `n` with a 0 at `x + n` in `[lo, hi)`, or 0
when there is none. -/
def strLen (m : Int → Val) (x lo hi : Int) : Int :=
  match (List.range (hi - x).toNat).find? (fun i : Nat => decide (lo ≤ x + i) && decide (m (x + i) = .int 0)) with
  | some n => (n : Int)
  | none => 0

/-- The cell a `load` or `store` through register `a` reaches, when it lies inside the pointer's bounds. -/
def St.access (st : St) (a : Nat) : Option Int :=
  match st.reg a with
  | .ptr x lo hi => if lo ≤ x ∧ x < hi then some x else none
  | .int _ => none

def Fn.slotPtr (fn : Fn) (s : Nat) : Val :=
  .ptr (fn.base + fn.off s) (fn.base + fn.off s) (fn.base + fn.off s + fn.size s)

def Prog.globalPtr (P : Prog) (g : Nat) : Val := .ptr (P.gAt g) (P.gAt g) (P.gAt g + P.gSize g)

def St.entry (st : St) (args : List Val) : St := { st with reg := fun k => args.getD k (.int 0) }

inductive Out where
  | ok (st : St)
  | ret (st : St) (v : Val)
  | ub
  | fail
  | trust
  | outOfFuel

def Out.then (o : Out) (f : St → Out) : Out :=
  match o with
  | .ok st => f st
  | o => o

/-- One instruction of `fn`; `run` is the call of a function with a body, from its entry block. -/
def step (P : Prog) (ω : Nat → Int) (fn : Fn) (run : Fn → St → Out) (st : St) : Inst → Out
  | .op r o a b =>
    match o.apply (a.eval st) (b.eval st) with
    | some v => .ok (st.set r v)
    | none => .ub
  | .narrow r p n =>
    match st.reg p, n.eval st with
    | .ptr x lo hi, .int k => if 0 ≤ k ∧ lo ≤ x ∧ x + k ≤ hi then .ok (st.set r (.ptr x x (x + k))) else .ub
    | .int z, .int _ => if z = 0 then .ok (st.set r (.int 0)) else .ub
    | _, _ => .ub
  | .load r a =>
    match st.access a with
    | some x => .ok (st.set r (st.mem x))
    | none => .ub
  | .store a v =>
    match st.access a with
    | some x => .ok (st.store x (v.eval st))
    | none => .ub
  | .slot r s => .ok (st.set r (fn.slotPtr s))
  | .global r g => .ok (st.set r (P.globalPtr g))
  | .havoc r => .ok { st.set r (.int (ω st.t)) with t := st.t + 1 }
  | .length r p =>
    match st.reg p with
    | .ptr x lo hi => .ok (st.set r (.int (strLen st.mem x lo hi)))
    | .int _ => .ub
  | .call r f args =>
    match P.fns f with
    | .code g =>
      match run g (st.entry (args.map (·.eval st))) with
      | .ret st' v => .ok ({ st with mem := st'.mem, t := st'.t }.set r v)
      | .ok _ => .ub
      | o => o
    | .ext impl _ _ =>
      match impl (args.map (·.eval st)) st.mem with
      | some (v, m) => .ok ({ st with mem := m }.set r v)
      | none => .ub
  | .assume c => if c.eval st then .ok st else .trust
  | .check c => if c.eval st then .ok st else .fail

def steps (P : Prog) (ω : Nat → Int) (fn : Fn) (run : Fn → St → Out) : List Inst → St → Out
  | [], st => .ok st
  | i :: is, st => (step P ω fn run st i).then (steps P ω fn run is)

/-- Run `fn` from block `b`; `ω` gives each `havoc`'s value. -/
def run (P : Prog) (ω : Nat → Int) : Nat → Fn → Nat → St → Out
  | 0, _, _, _ => .outOfFuel
  | n + 1, fn, b, st =>
    match fn.blocks[b]? with
    | none => .ub
    | some blk =>
      (steps P ω fn (fun g st => run P ω n g 0 st) blk.insts st).then fun st' =>
        match blk.term with
        | .br b' => run P ω n fn b' st'
        | .condBr c t e => run P ω n fn (if c.eval st' then t else e) st'
        | .ret v => .ret st' (v.eval st')

/-! ## The escape set -/

/-- `D r s`: register `r` may hold an address derived from slot `s`; `E s`: slot `s` escapes. -/
structure Esc where
  D : Nat → Nat → Prop
  E : Nat → Prop

def Opd.Derived (e : Esc) (s : Nat) : Opd → Prop
  | .reg r => e.D r s
  | .lit _ => False

/-- The certificate is closed under each instruction of `fn`: an address derived from a slot is the result of
`slot`, `op` or `narrow` on a derived address, and the slot escapes when a derived address is stored as a value,
passed to a call or returned. -/
def Esc.Closed (e : Esc) (fn : Fn) : Prop :=
  ∀ blk ∈ fn.blocks, (∀ i ∈ blk.insts, ∀ s, match i with
      | .slot r s' => s' = s → e.D r s
      | .op r _ a b => a.Derived e s ∨ b.Derived e s → e.D r s
      | .narrow r p _ => e.D p s → e.D r s
      | .store _ v => v.Derived e s → e.E s
      | .call _ _ args => (∃ a ∈ args, a.Derived e s) → e.E s
      | _ => True) ∧
    ∀ s, match blk.term with
      | .ret v => v.Derived e s → e.E s
      | _ => True

def Fn.Cell (fn : Fn) (s : Nat) (y : Int) : Prop :=
  s < fn.nslots ∧ fn.base + fn.off s ≤ y ∧ y < fn.base + fn.off s + fn.size s

/-- The cells of `fn`'s slots that the rules keep across a call: those of slots that do not escape, or, with the
escape set not asked, of every slot. -/
def Prot (fn : Fn) (e : Esc) (asked : Bool) (y : Int) : Prop :=
  ∃ s, fn.Cell s y ∧ (asked = false ∨ ¬ e.E s)

/-- What the rules may assume of every state of `fn`: no cell, and no register the certificate does not derive
from it, holds a pointer that reaches a kept cell of a slot. -/
def Fence (fn : Fn) (e : Esc) (asked : Bool) (st : St) : Prop :=
  ∀ s y, fn.Cell s y → (asked = false ∨ ¬ e.E s) →
    (∀ x, ¬ (st.mem x).Meets y) ∧ ∀ r, ¬ e.D r s → ¬ (st.reg r).Meets y

/-! ## The checker -/

/-- One switch per rule that keeps a program from being accepted (core-language.md). -/
structure Rules where
  /-- A store drops every fact whose footprint meets the cells it writes. -/
  storeKills : Bool
  /-- A call or a store through a pointer may write the escaped slots. -/
  escapeAsked : Bool
  /-- A call writes the memory a pointer may reach. -/
  callWrites : Bool
  /-- A `check` is proven from the facts. -/
  checkProved : Bool
  /-- An edge proves its target's predicate, the edge from a block to itself included. -/
  edgeStable : Bool
  /-- An `op` is exact in the facts only where they show it does not wrap. -/
  noWrap : Bool
  /-- A call proves the callee's `_Pre`. -/
  callProvesPre : Bool
  /-- A `ret` proves the function's `_Post`. -/
  bodyProvesPost : Bool

def Rules.full : Rules := ⟨true, true, true, true, true, true, true, true⟩

abbrev Assn := St → Prop

/-- The memory after a call agrees with the memory before it on the caller's kept cells; with `callWrites`
off, everywhere. -/
def Agree (R : Rules) (fn : Fn) (e : Esc) (m m' : Int → Val) : Prop :=
  if R.callWrites then ∀ y, Prot fn e R.escapeAsked y → m' y = m y else m' = m

/-- `OkI R P fn e A i B`: instruction `i` of `fn`, started in a state with facts `A`, is accepted and ends with
`B`. Each premise may use `Fence`. -/
inductive OkI (R : Rules) (P : Prog) (fn : Fn) (e : Esc) : Assn → Inst → Assn → Prop
  | op : (∀ st, A st → Fence fn e R.escapeAsked st →
        ∃ v, o.apply (a.eval st) (b.eval st) = some v ∧ B (st.set r v)) →
      OkI R P fn e A (.op r o a b) B
  | opExact : R.noWrap = false → (∀ st, A st → Fence fn e R.escapeAsked st →
        ∃ x y, a.eval st = .int x ∧ b.eval st = .int y ∧ B (st.set r (.int (x + y)))) →
      OkI R P fn e A (.op r .add a b) B
  | narrow : (∀ st, A st → Fence fn e R.escapeAsked st → (∃ x lo hi k, st.reg p = .ptr x lo hi ∧
        n.eval st = .int k ∧ 0 ≤ k ∧ lo ≤ x ∧ x + k ≤ hi ∧ B (st.set r (.ptr x x (x + k)))) ∨
        (∃ k, st.reg p = .int 0 ∧ n.eval st = .int k ∧ B (st.set r (.int 0)))) →
      OkI R P fn e A (.narrow r p n) B
  | load : (∀ st, A st → Fence fn e R.escapeAsked st → ∃ x, st.access a = some x ∧ B (st.set r (st.mem x))) →
      OkI R P fn e A (.load r a) B
  | store : (∀ st, A st → Fence fn e R.escapeAsked st → ∃ x, st.access a = some x ∧ B (st.store x (v.eval st))) →
      OkI R P fn e A (.store a v) B
  | storeKeeps : R.storeKills = false → (∀ st, A st → Fence fn e R.escapeAsked st → (st.access a).isSome) →
      OkI R P fn e A (.store a v) A
  | slot : s < fn.nslots → OkI R P fn e (fun st => B (st.set r (fn.slotPtr s))) (.slot r s) B
  | global : OkI R P fn e (fun st => B (st.set r (P.globalPtr g))) (.global r g) B
  | havoc : OkI R P fn e (fun st => ∀ z, B { st.set r (.int z) with t := st.t + 1 }) (.havoc r) B
  | length : (∀ st, A st → Fence fn e R.escapeAsked st →
        ∃ x lo hi, st.reg p = .ptr x lo hi ∧ B (st.set r (.int (strLen st.mem x lo hi)))) →
      OkI R P fn e A (.length r p) B
  | call : (R.callProvesPre = true → ∀ st, A st → Fence fn e R.escapeAsked st →
        (P.fns f).pre (args.map (·.eval st))) →
      (∀ st m t v, A st → Fence fn e R.escapeAsked st → (P.fns f).post (args.map (·.eval st)) v →
        Agree R fn e st.mem m → B ({ st with mem := m, t := t }.set r v)) →
      OkI R P fn e A (.call r f args) B
  | assume : OkI R P fn e A (.assume c) (fun st => A st ∧ c.eval st = true)
  | check : (∀ st, A st → Fence fn e R.escapeAsked st → c.eval st = true) → OkI R P fn e A (.check c) A
  | checkUnproved : R.checkProved = false → OkI R P fn e A (.check c) A
  | conseq : (∀ st, A' st → A st) → OkI R P fn e A i B → (∀ st, B st → B' st) → OkI R P fn e A' i B'

inductive OkL (R : Rules) (P : Prog) (fn : Fn) (e : Esc) : Assn → List Inst → Assn → Prop
  | nil : OkL R P fn e A [] A
  | cons : OkI R P fn e A i B → OkL R P fn e B is C → OkL R P fn e A (i :: is) C

/-- The edge from block `b` to block `b'`, in a state with facts `A`, proves `b'`'s predicate. -/
def Edge (R : Rules) (fn : Fn) (e : Esc) (pred : Nat → Assn) (b b' : Nat) (A : Assn) : Prop :=
  (R.edgeStable = false ∧ b' = b) ∨
    b' < fn.blocks.length ∧ ∀ st, A st → Fence fn e R.escapeAsked st → pred b' st

def OkT (R : Rules) (fn : Fn) (e : Esc) (args : List Val) (pred : Nat → Assn) (b : Nat) (A : Assn) : Term → Prop
  | .br b' => Edge R fn e pred b b' A
  | .condBr c t f =>
    Edge R fn e pred b t (fun st => A st ∧ c.eval st = true) ∧
    Edge R fn e pred b f (fun st => A st ∧ c.eval st = false)
  | .ret v => R.bodyProvesPost = false ∨
    ∀ st, A st → Fence fn e R.escapeAsked st → fn.post args (v.eval st)

/-- `fn` is accepted with predicates `pred args b` at each block `b`: the entry block's predicate holds of the
arguments under `_Pre`, and each block's instructions and terminator are accepted from its predicate. -/
def FnOk (R : Rules) (P : Prog) (fn : Fn) (e : Esc) (pred : List Val → Nat → Assn) : Prop :=
  e.Closed fn ∧ 0 < fn.blocks.length ∧
  (∀ args (st : St), fn.pre args → pred args 0 (st.entry args)) ∧
  ∀ args b blk, fn.blocks[b]? = some blk →
    ∃ A, OkL R P fn e (pred args b) blk.insts A ∧ OkT R fn e args (pred args) b A blk.term

/-- Every function with a body is accepted. -/
def Checked (R : Rules) (P : Prog) (esc : Nat → Esc) (pred : Nat → List Val → Nat → Assn) : Prop :=
  ∀ f fn, P.fns f = .code fn → FnOk R P fn (esc f) (pred f)

/-! ## The premises -/

def Prog.GCell (P : Prog) (g : Nat) (y : Int) : Prop := P.gAt g ≤ y ∧ y < P.gAt g + P.gSize g

/-- The cells a function with no body may reach from its arguments `args` in memory `m`: those its arguments
and the globals reach, and those a pointer in a reached cell reaches. -/
inductive Reach (P : Prog) (args : List Val) (m : Int → Val) : Int → Prop
  | arg : v ∈ args → v.Meets y → Reach P args m y
  | glob : P.GCell g y → Reach P args m y
  | mem : Reach P args m x → (m x).Meets y → Reach P args m y

/-- Each function with no body, from `_Pre`, returns without UB a result with `_Post`, writes only cells its
arguments reach, and every pointer it writes or returns reaches only such cells. -/
def Described (P : Prog) : Prop :=
  ∀ f impl pre post, P.fns f = .ext impl pre post → ∀ args m, pre args →
    ∃ v m', impl args m = some (v, m') ∧ post args v ∧
      (∀ y, ¬ Reach P args m y → m' y = m y) ∧
      (∀ y z, m' y ≠ m y → (m' y).Meets z → Reach P args m z) ∧
      ∀ z, v.Meets z → Reach P args m z

/-- The frames of functions with bodies and the globals are disjoint, and so are the slots of one frame. -/
def Layout (P : Prog) : Prop :=
  (∀ f g fn gn s s' y, P.fns f = .code fn → P.fns g = .code gn → fn.Cell s y → gn.Cell s' y → f = g ∧ s = s') ∧
  ∀ f fn s g y, P.fns f = .code fn → fn.Cell s y → ¬ P.GCell g y

/-- No cycle in the call graph: a callee's rank is below its caller's. -/
def NoRec (P : Prog) (rank : Nat → Nat) : Prop :=
  ∀ f fn blk r g args, P.fns f = .code fn → blk ∈ fn.blocks → Inst.call r g args ∈ blk.insts → rank g < rank f

/-- At the start of a run, memory and the arguments hold pointers only into the globals. -/
def InitClean (P : Prog) (m : Int → Val) (args : List Val) : Prop :=
  (∀ x y, (m x).Meets y → ∃ g, P.GCell g y) ∧ ∀ v ∈ args, ∀ y, v.Meets y → ∃ g, P.GCell g y

def Out.Safe (post : Val → Prop) : Out → Prop
  | .ret _ v => post v
  | .ub => False
  | .fail => False
  | _ => True

/-- A guarded condition whose test holds, holds. -/
theorem Cond.when_test {st : St} {t : Test} {c : Cond} (h : (Cond.when t c).eval st = true)
    (ht : t.eval st = true) : c.eval st = true := by
  simpa [Cond.eval, ht] using h

/-- A condition that holds, holds under any test. -/
theorem Cond.when_of {st : St} {t : Test} {c : Cond} (h : c.eval st = true) : (Cond.when t c).eval st = true := by
  simp [Cond.eval, h]

/-- A pointer tested not null in C passes the test. -/
theorem Test.nonnull_of_ne {st : St} {p : Opd} (h : (Cond.ne p (.lit 0)).eval st = true) :
    (Test.nonnull p).eval st = true := by
  simp only [Cond.eval, Test.eval, decide_eq_true_eq] at h ⊢
  intro h0; rw [h0] at h; simp [Opd.eval, Val.toInt] at h

/-- A pointer in bounds passes the test. -/
theorem Test.nonnull_of_bounds {st : St} {p n : Opd} (h : (Cond.bounds p n).eval st = true) :
    (Test.nonnull p).eval st = true := by
  simp only [Cond.eval, Test.eval, decide_eq_true_eq] at h ⊢
  intro h0; rw [h0] at h; simp at h

/-- `terminated` under a test of a result holds after a step that keeps the pointer, the test and the bytes of the
pointer's window: what the prover needs to keep snprintf's fact across a store or a call that cannot reach the
buffer. -/
theorem Cond.when_terminated_frame {st st' : St} {t : Test} {p : Opd} {x lo hi : Int}
    (hp : p.eval st = .ptr x lo hi) (hp' : p.eval st' = p.eval st) (ht : t.eval st' = t.eval st)
    (hm : ∀ y, x ≤ y → y < hi → st'.mem y = st.mem y)
    (h : (Cond.when t (.terminated p)).eval st = true) : (Cond.when t (.terminated p)).eval st' = true := by
  simp only [Cond.eval, hp', ht, hp, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
    List.any_eq_true, List.mem_range] at h ⊢
  rcases h with h | ⟨hlo, i, hi_lt, h0⟩
  · exact Or.inl h
  · refine Or.inr ⟨hlo, i, hi_lt, ?_⟩
    rw [hm (x + i) (by omega) (by omega)]
    exact h0

/-- A store of 0 inside a pointer's window terminates it. -/
theorem Cond.terminated_store_zero {st : St} {p : Opd} {x lo hi y : Int}
    (hp : p.eval (st.store y (.int 0)) = .ptr x lo hi) (hlo : lo ≤ x) (hx : x ≤ y) (hy : y < hi) :
    (Cond.terminated p).eval (st.store y (.int 0)) = true := by
  simp only [Cond.eval, hp, decide_eq_true_eq, Bool.and_eq_true, List.any_eq_true, List.mem_range]
  refine ⟨hlo, (y - x).toNat, by omega, ?_⟩
  have hxy : x + max (y - x) 0 = y := by omega
  simp [St.store, updI, hxy]

/-- A pointer null or in bounds for `k` bytes is null or in bounds for any `k'` from 0 to `k`. -/
theorem Cond.when_bounds_mono {st : St} {t : Test} {p n m : Opd} {k k' : Int} (hn : n.eval st = .int k)
    (hm : m.eval st = .int k') (h0 : 0 ≤ k') (hk : k' ≤ k)
    (h : (Cond.when t (.bounds p n)).eval st = true) : (Cond.when t (.bounds p m)).eval st = true := by
  simp only [Cond.eval, hn, hm] at h ⊢
  revert h
  cases t.eval st <;> cases p.eval st <;> simp <;> omega

/-- Null is null or in bounds for any count. -/
theorem Cond.when_nonnull_null {st : St} {p : Opd} {c : Cond} (hp : p.eval st = .int 0) :
    (Cond.when (.nonnull p) c).eval st = true := by
  simp [Cond.eval, Test.eval, hp]

/-- A `narrow` keeps its pointer's address, so its result is null exactly when its pointer is: the guards of a
null-or-bounds value are its `narrow` sources and results, and a null test of one at offset 0 tells all. -/
theorem step_narrow_toInt {P : Prog} {ω : Nat → Int} {fn : Fn} {run : Fn → St → Out} {st st' : St} {r p : Nat}
    {n : Opd} (h : step P ω fn run st (.narrow r p n) = .ok st') : (st'.reg r).toInt = (st.reg p).toInt := by
  simp only [step] at h
  split at h
  · split at h <;> simp_all [St.set, Val.toInt] <;> (subst h; simp [upd])
  · split at h <;> simp_all [St.set, Val.toInt] <;> (subst h; simp [upd])
  · simp at h

/-- A `narrow` of a pointer that is null or in bounds for the narrow's own size does not fault, and its result is
null or in bounds for that size: the prover's held size, recorded from `assume when nonnull(p): bounds(p, n)`, passes a
`narrow p, n` that the pointer's own value cannot. -/
theorem step_narrow_when {P : Prog} {ω : Nat → Int} {fn : Fn} {run : Fn → St → Out} {st : St} {r p : Nat}
    {n : Opd} (h : (Cond.when (.nonnull (.reg p)) (.bounds (.reg p) n)).eval st = true)
    (hk : ∃ k, n.eval st = .int k) (hn : ∀ q, n = .reg q → q ≠ r) :
    ∃ st', step P ω fn run st (.narrow r p n) = .ok st' ∧
      (Cond.when (.nonnull (.reg r)) (.bounds (.reg r) n)).eval st' = true := by
  have hn' : n.eval (st.set r (.int 0)) = n.eval st ∧ ∀ v, n.eval (st.set r v) = n.eval st := by
    constructor <;> (try intro v) <;> cases n with
    | reg q => simp [Opd.eval, St.set, upd, hn q rfl]
    | lit z => simp [Opd.eval]
  obtain ⟨k, hk⟩ := hk
  have hr : ∀ s : St, ∀ q, (Opd.reg q).eval s = s.reg q := fun _ _ => rfl
  simp only [Cond.eval, Test.eval, hr, hk] at h
  simp only [step, hk]
  cases hp : st.reg p with
  | ptr x lo hi =>
    simp [hp] at h
    exact ⟨_, ite_eq_left h, by simp only [Cond.eval, Test.eval, hr, hn'.2, hk]; simp [St.set, upd, h.1]⟩
  | int z =>
    by_cases hz : z = 0
    · exact ⟨_, ite_eq_left hz, by simp [Cond.eval, Test.eval, hr, St.set, upd]⟩
    · simp [hp, hz] at h

/-- A `call` of a function with no body whose `impl` writes only the cells `W` names for its arguments and memory
(its row) keeps every register but its result and every cell outside `W`: a fact on such a place holds after the
call. -/
theorem step_call_frame {P : Prog} {ω : Nat → Int} {fn : Fn} {run : Fn → St → Out} {st st' : St} {r f : Nat}
    {args : List Opd} {impl pre post} {W : List Val → (Int → Val) → Int → Prop}
    (hf : P.fns f = .ext impl pre post)
    (hw : ∀ vs m v m', impl vs m = some (v, m') → ∀ y, ¬ W vs m y → m' y = m y)
    (h : step P ω fn run st (.call r f args) = .ok st') :
    (∀ q, q ≠ r → st'.reg q = st.reg q) ∧
      ∀ y, ¬ W (args.map (·.eval st)) st.mem y → st'.mem y = st.mem y := by
  simp only [step, hf] at h
  split at h
  · rename_i v m hi
    simp only [Out.ok.injEq] at h
    subst h
    exact ⟨fun q hq => by simp [St.set, upd, hq], fun y hy => by simp [St.set]; exact hw _ _ _ _ hi y hy⟩
  · simp at h

/-- A `wrap` inside a sum leaves the sum's `wrap` as it is. -/
theorem wrap_wrap_add (y z : Int) : wrap (wrap y + z) = wrap (y + z) := by
  simp only [wrap, M]; omega

/-- An `add` of 0 to a pointer gives the same pointer, so the sum keeps the pointer's offset term. -/
theorem op_add_ptr_zero {a lo hi : Int} : Op.apply .add (.ptr a lo hi) (.int 0) = some (.ptr a lo hi) := by
  simp [Op.apply]

/-- Two `add`s whose amounts sum to 0 bring a null or a pointer back to its address, so the result is null exactly
when the first value is: an `add` at net offset 0 keeps its value's guards. -/
theorem op_add_net_zero {v w u : Val} {y z : Int} (hv : v = .int 0 ∨ ∃ a lo hi, v = .ptr a lo hi)
    (hyz : y + z = 0) (h1 : Op.apply .add v (.int y) = some w) (h2 : Op.apply .add w (.int z) = some u) :
    u.toInt = v.toInt := by
  rcases hv with rfl | ⟨a, lo, hi, rfl⟩
  · simp only [Op.apply, Option.some.injEq] at h1; subst h1
    simp only [Op.apply, Option.some.injEq] at h2; subst h2
    simp only [Val.toInt]; rw [wrap_wrap_add, show 0 + y + z = 0 by omega]; simp [wrap, M]
  · simp only [Op.apply, Option.some.injEq] at h1; subst h1
    simp only [Op.apply, Option.some.injEq] at h2; subst h2
    simp only [Val.toInt]; omega

/-- A `mul` of a value at least 0 by a constant at least 1, in either order, whose product does not wrap is at
least the value: the prover's fact that a scaled factor is at most its product. -/
theorem op_mul_scaled_ge {x k : Int} {v : Val} (hx : 0 ≤ x) (hk : 1 ≤ k) (hfit : x * k < M)
    (h : Op.apply .mul (.int x) (.int k) = some v ∨ Op.apply .mul (.int k) (.int x) = some v) :
    ∃ r, v = .int r ∧ x ≤ r := by
  have hv : v = .int (wrap (x * k)) := by
    rcases h with h | h <;> simp only [Op.apply, Option.some.injEq] at h <;> subst h
    · rfl
    · rw [Int.mul_comm]
  subst hv
  have hxk : x ≤ x * k := by
    have := Int.mul_nonneg hx (show 0 ≤ k - 1 by omega)
    rw [Int.mul_sub, Int.mul_one] at this
    omega
  refine ⟨_, rfl, ?_⟩
  generalize x * k = y at hxk hfit ⊢
  simp only [wrap, M] at hfit ⊢
  omega

/-- An `add` of two values whose sum does not wrap is their sum: the prover's fact that the sum less one
operand lies within the other operand's bounds. -/
theorem op_add_exact {x y : Int} {v : Val} (hlo : -M ≤ x + y) (hhi : x + y < M)
    (h : Op.apply .add (.int x) (.int y) = some v) : v = .int (x + y) := by
  simp only [Op.apply, Option.some.injEq] at h
  subst h
  generalize x + y = z at hlo hhi ⊢
  simp only [wrap, M] at hlo hhi ⊢
  congr 1
  omega

/-- A `sub` of two values whose difference does not wrap is their difference: a numbered term for it stands for
the mathematical difference. -/
theorem op_sub_exact {x y : Int} {v : Val} (hlo : -M ≤ x - y) (hhi : x - y < M)
    (h : Op.apply .sub (.int x) (.int y) = some v) : v = .int (x - y) := by
  simp only [Op.apply, Option.some.injEq] at h
  subst h
  generalize x - y = z at hlo hhi ⊢
  simp only [wrap, M] at hlo hhi ⊢
  congr 1
  omega

/-- `x % y` with a divisor in `(0, M]` is below the divisor, and in `[0, x]` where `x` is not negative: the
prover's facts on a `rem`. -/
theorem op_rem_lt {x y : Int} {v : Val} (hy : 0 < y) (hyM : y ≤ M)
    (h : Op.apply .rem (.int x) (.int y) = some v) :
    ∃ r, v = .int r ∧ r < y ∧ (0 ≤ x → 0 ≤ r ∧ r ≤ x) := by
  have hy' : ¬ y = 0 := by omega
  simp only [Op.apply, hy', ↓reduceIte, Option.some.injEq] at h
  subst h
  have hlt := Int.tmod_lt_of_pos x hy
  have hgt := Int.lt_tmod_of_pos x hy
  have hw : wrap (x.tmod y) = x.tmod y := by
    generalize x.tmod y = z at hlt hgt ⊢
    simp only [wrap, M] at hyM ⊢
    omega
  refine ⟨_, rfl, by omega, fun hx => ?_⟩
  have hn := Int.tmod_nonneg y hx
  have hy0 : (0 : Int) ≤ y := by omega
  have hq := Int.mul_nonneg hy0 (Int.ediv_nonneg hx hy0)
  have hd := Int.emod_add_mul_ediv x y
  rw [Int.tmod_eq_emod_of_nonneg hx] at hn hw ⊢
  generalize y * (x / y) = q at hq hd
  omega

/-- `x & y` with `y` in `[0, M)` lies in `[0, y]`: the prover's facts on an `and`. -/
theorem op_band_le {x y : Int} {v : Val} (hy : 0 ≤ y) (hyM : y < M)
    (h : Op.apply .band (.int x) (.int y) = some v) : ∃ r, v = .int r ∧ 0 ≤ r ∧ r ≤ y := by
  simp only [Op.apply, Option.some.injEq] at h
  subst h
  have hyn : (BitVec.ofInt 32 y).toNat = y.toNat := by
    rw [BitVec.toNat_ofInt]; simp [M] at hyM; omega
  have hand : (BitVec.ofInt 32 x &&& BitVec.ofInt 32 y).toNat ≤ y.toNat := by
    rw [BitVec.toNat_and, hyn]; exact Nat.and_le_right
  have hlt : 2 * (BitVec.ofInt 32 x &&& BitVec.ofInt 32 y).toNat < 2 ^ 32 := by
    simp [M] at hyM; omega
  refine ⟨_, rfl, ?_⟩
  rw [BitVec.toInt_eq_toNat_cond]; simp only [hlt, ↓reduceIte]
  omega

/-- `x & y` is `y & x`: the facts of `op_band_le` hold for either operand in `[0, M)`. -/
theorem op_band_comm {x y : Int} : Op.apply .band (.int x) (.int y) = Op.apply .band (.int y) (.int x) := by
  simp only [Op.apply, BitVec.and_comm]

/-- `x | y` is not below the lesser of `x` and `y`, and it is below each power of two that both are below: the
prover's facts on an `or`. -/
theorem op_bor_range {x y lo : Int} {n : Nat} {v : Val} (hx : -M ≤ x ∧ x < M) (hy : -M ≤ y ∧ y < M)
    (hlx : lo ≤ x) (hly : lo ≤ y) (hxn : x < 2 ^ n) (hyn : y < 2 ^ n)
    (h : Op.apply .bor (.int x) (.int y) = some v) : ∃ r, v = .int r ∧ lo ≤ r ∧ r < 2 ^ n := by
  simp only [Op.apply, Option.some.injEq] at h
  subst h
  refine ⟨_, rfl, ?_⟩
  have hp : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  have hc : ((2 ^ n : Nat) : Int) = 2 ^ n := by simp
  simp only [M] at hx hy
  have ex : ((BitVec.ofInt 32 x).toNat : Int) = if 0 ≤ x then x else x + 2 ^ 32 := by
    rw [BitVec.toNat_ofInt]; split <;> omega
  have ey : ((BitVec.ofInt 32 y).toNat : Int) = if 0 ≤ y then y else y + 2 ^ 32 := by
    rw [BitVec.toNat_ofInt]; split <;> omega
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_or]
  generalize (BitVec.ofInt 32 x).toNat = a at ex ⊢
  generalize (BitVec.ofInt 32 y).toNat = b at ey ⊢
  have ha : a ≤ a ||| b := Nat.left_le_or
  have hb : b ≤ a ||| b := Nat.right_le_or
  have hw : a ||| b < 2 ^ 32 := Nat.or_lt_two_pow (by split at ex <;> omega) (by split at ey <;> omega)
  by_cases h0 : 0 ≤ x ∧ 0 ≤ y
  · simp only [h0.1, h0.2, ↓reduceIte] at ex ey
    have h31 : a ||| b < 2 ^ 31 := Nat.or_lt_two_pow (by omega) (by omega)
    have hn : a ||| b < 2 ^ n := Nat.or_lt_two_pow (by omega) (by omega)
    split <;> omega
  · split at ex <;> split at ey <;> split <;> omega

/-- `x | y` is 0 only where both are: the prover's facts where an `or` is 0. By `wrap_eq_zero` they hold where a
conversion of it is 0, if its values are near enough to 0. -/
theorem op_bor_eq_zero {x y : Int} (hx : -M ≤ x ∧ x < M) (hy : -M ≤ y ∧ y < M)
    (h : Op.apply .bor (.int x) (.int y) = some (.int 0)) : x = 0 ∧ y = 0 := by
  simp only [Op.apply, Option.some.injEq, Val.int.injEq] at h
  have hz : BitVec.ofInt 32 x ||| BitVec.ofInt 32 y = 0#32 := BitVec.eq_of_toInt_eq (by simpa using h)
  have hn := congrArg BitVec.toNat hz
  rw [BitVec.toNat_or] at hn
  have ha : (BitVec.ofInt 32 x).toNat ≤ _ := Nat.left_le_or (m := (BitVec.ofInt 32 y).toNat)
  have hb : (BitVec.ofInt 32 y).toNat ≤ _ := Nat.right_le_or (n := (BitVec.ofInt 32 x).toNat)
  rw [hn] at ha hb
  rw [BitVec.toNat_ofInt] at ha hb
  simp only [M] at hx hy
  simp at ha hb
  omega

/-- A `div` of `x` in `[xl, xh]` by `y` in `[yl, yh]`, for `0 ≤ xl` and `1 ≤ yl`, is in `[xl / yh, xh / yl]`, and
at most `x`. -/
theorem op_div_range {x y xl xh yl yh : Int} {v : Val} (h0 : 0 ≤ xl) (hxl : xl ≤ x) (hxh : x ≤ xh) (hM : x < M)
    (h1 : 1 ≤ yl) (hyl : yl ≤ y) (hyh : y ≤ yh) (h : Op.apply .div (.int x) (.int y) = some v) :
    ∃ r, v = .int r ∧ xl / yh ≤ r ∧ r ≤ xh / yl ∧ r ≤ x := by
  have hy : ¬ y = 0 := by omega
  have hx : 0 ≤ x := by omega
  simp only [Op.apply, hy, ↓reduceIte, Option.some.injEq] at h
  subst h
  rw [Int.tdiv_eq_ediv_of_nonneg hx]
  have hle : x / y ≤ x := Int.ediv_le_self y hx
  have hge : 0 ≤ x / y := Int.ediv_nonneg hx (by omega)
  have hw : wrap (x / y) = x / y := by
    generalize x / y = z at hle hge ⊢
    simp only [wrap, M] at hM ⊢
    omega
  refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> rw [hw]
  · have hq : xl / yh * yh ≤ xl := Int.ediv_mul_le xl (by omega)
    have hq0 : 0 ≤ xl / yh := Int.ediv_nonneg h0 (by omega)
    apply Int.le_ediv_of_mul_le (by omega)
    have := Int.mul_le_mul_of_nonneg_left hyh hq0
    omega
  · have hq : x / y * y ≤ x := Int.ediv_mul_le x (by omega)
    apply Int.le_ediv_of_mul_le (by omega)
    have := Int.mul_le_mul_of_nonneg_left hyl hge
    omega
  · exact hle

/-- A `shl` with a result is the `mul` by the power of 2: the prover reads its count's range as a factor's. -/
theorem op_shl_mul {x y : Int} {v : Val} (h : Op.apply .shl (.int x) (.int y) = some v) :
    Op.apply .mul (.int x) (.int (2 ^ y.toNat)) = some v := by
  simp only [Op.apply] at h ⊢
  split at h
  · exact h
  · cases h

/-- A `shr` of `x ≥ 0` with a result is the `div` by the power of 2. -/
theorem op_shr_div {x y : Int} {v : Val} (hx : 0 ≤ x) (h : Op.apply .shr (.int x) (.int y) = some v) :
    Op.apply .div (.int x) (.int (2 ^ y.toNat)) = some v := by
  have hp : (0 : Int) < 2 ^ y.toNat := Int.pow_pos (by omega)
  have hne : ¬ (2 : Int) ^ y.toNat = 0 := by omega
  simp only [Op.apply, hne, ↓reduceIte] at h ⊢
  split at h
  · rw [Int.tdiv_eq_ediv_of_nonneg hx, ← Int.fdiv_eq_ediv_of_nonneg x (Int.le_of_lt hp)]; exact h
  · cases h

/-- A larger count gives a larger power of 2. -/
theorem pow_two_mono {a b : Int} (h : a ≤ b) : (2 : Int) ^ a.toNat ≤ 2 ^ b.toNat := by
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Int.toNat_le_toNat h)

/-- A comparison's result is not 0 exactly where the comparison holds: the prover's fact on each edge of a
branch on the result. -/
theorem op_lt_ne_zero {x y : Int} {v : Val} (h : Op.apply .lt (.int x) (.int y) = some v) :
    v.toInt ≠ 0 ↔ x < y := by
  simp only [Op.apply, Option.some.injEq] at h
  subst h
  by_cases hxy : x < y <;> simp [hxy, Val.toInt]

theorem op_le_ne_zero {x y : Int} {v : Val} (h : Op.apply .le (.int x) (.int y) = some v) :
    v.toInt ≠ 0 ↔ x ≤ y := by
  simp only [Op.apply, Option.some.injEq] at h
  subst h
  by_cases hxy : x ≤ y <;> simp [hxy, Val.toInt]

theorem op_eq_ne_zero {x y : Int} {v : Val} (h : Op.apply .eq (.int x) (.int y) = some v) :
    v.toInt ≠ 0 ↔ x = y := by
  simp only [Op.apply, Option.some.injEq] at h
  subst h
  by_cases hxy : x = y <;> simp [hxy, Val.toInt]

theorem op_ne_ne_zero {x y : Int} {v : Val} (h : Op.apply .ne (.int x) (.int y) = some v) :
    v.toInt ≠ 0 ↔ x ≠ y := by
  simp only [Op.apply, Option.some.injEq] at h
  subst h
  by_cases hxy : x = y <;> simp [hxy, Val.toInt]

/-- The guarded set, made where a comparison's value is stored: the facts `P` of the state, with the
comparison `Q`, hold wherever the value is not 0; `op_lt_ne_zero` and its siblings give `hQ`. -/
theorem guarded_store {v : Val} {P Q : Prop} (hP : P) (hQ : v.toInt ≠ 0 ↔ Q) : v.toInt ≠ 0 → P ∧ Q :=
  fun hv => ⟨hP, hQ.mp hv⟩

example {x y : Int} {v : Val} {P : Prop} (hP : P) (h : Op.apply .ne (.int x) (.int y) = some v) :
    v.toInt ≠ 0 → P ∧ x ≠ y :=
  guarded_store hP (op_ne_ne_zero h)

/-- A conversion, an `add` of 0, of a value that fits is the value: it is not 0 exactly where the value is not
0, so a converted comparison's value keeps the comparison. -/
theorem op_add_zero_ne_zero {z : Int} {w : Val} (hlo : -M ≤ z) (hhi : z < M)
    (h : Op.apply .add (.int z) (.int 0) = some w) : w.toInt ≠ 0 ↔ z ≠ 0 := by
  have hw := op_add_exact (by simpa using hlo) (by simpa using hhi) h
  subst hw
  simp [Val.toInt]

/-- A conversion of a value nearer to 0 than what it wraps at is 0 only where the value is. The two bounds are
needed: a value of 2 * M converts to 0. -/
theorem wrap_eq_zero {z : Int} (hlo : -(2 * M) < z) (hhi : z < 2 * M) : wrap z = 0 ↔ z = 0 := by
  simp only [wrap, M] at hlo hhi ⊢; omega

example : wrap (2 * M) = 0 ∧ 2 * M ≠ 0 := by decide

/-- At a join, a name `n` that an arm sets to `o`: the arm's facts `P`, with `o`'s set `G`, give the set `H` the
join keeps, wherever `n` is not 0. -/
theorem guarded_arm {n o : Val} {P G H : Prop} (hn : n = o) (hP : P) (hG : o.toInt ≠ 0 → G) (hH : P → G → H) :
    n.toInt ≠ 0 → H :=
  fun h => hH hP (hG (hn ▸ h))

/-- An arm that sets the name to 0 gives every set: none, the identity of the join's hull. -/
theorem guarded_arm_zero {n : Val} {H : Prop} (hn : n = .int 0) : n.toInt ≠ 0 → H := by
  intro h; subst hn; exact absurd rfl h

/-- A set stays across a step that keeps its key's value and its facts: an instruction that does not define the
key, and removes the facts on any register it defines. -/
theorem guarded_kept {v w : Val} {G G' : Prop} (hg : v.toInt ≠ 0 → G) (hvw : w = v) (hG : G → G') :
    w.toInt ≠ 0 → G' :=
  fun h => hG (hg (hvw ▸ h))

/-- A set stores only the facts the state does not give: a fact `P` the state gives holds on every path, so
wherever the key's value is not 0, and reading the set with the state's facts loses nothing sound. -/
theorem guarded_given {v : Val} {P : Prop} (hP : P) : v.toInt ≠ 0 → P :=
  fun _ => hP

/-- Two operations of one kind on equal operands give equal results: one numbered term serves both registers. -/
theorem op_apply_same {o : Op} {a b v w : Val} (hv : Op.apply o a b = some v) (hw : Op.apply o a b = some w) :
    v = w := by
  rw [hv] at hw
  exact Option.some.inj hw

/-- A bound on an exact difference bounds its operands' difference. -/
theorem sub_le_of_le_diff {x y r c : Int} (h : r = x - y) (hc : c ≤ r) :
    y - x ≤ -c := by omega

theorem sub_le_of_diff_le {x y r d : Int} (h : r = x - y) (hd : r ≤ d) :
    x - y ≤ d := by omega

/-- The linear proof's substitution: a bound on `y` by an exact difference `z - x` bounds the sum `x + y` by `z`. -/
theorem sum_le_of_le_sub {x y z d : Int} (h : y - (z - x) ≤ d) : x + y - z ≤ d := by
  omega

/-- What follows a check runs only where the check passed, proven or not. -/
theorem check_passed {P : Prog} {ω : Nat → Int} {fn : Fn} {run : Fn → St → Out} {st st' : St} {c : Cond}
    (h : step P ω fn run st (.check c) = .ok st') : c.eval st = true ∧ st' = st := by
  simp only [step] at h
  split at h
  · next hc => exact ⟨hc, by cases h; rfl⟩
  · cases h

/-- A join's arm names a pointer's offset, or its size: where the bytes are `u * (v + c)`, some `o` counts them in
units of `u`, and each bound of the arm on `v` bounds `o`, moved by `c`. -/
theorem measure_arm {u v c n : Int} (h : n = u * (v + c)) :
    ∃ o, n = u * o ∧ (∀ y d, v - y ≤ d → o - y ≤ d + c) ∧ ∀ y d, y - v ≤ d → y - o ≤ d - c :=
  ⟨v + c, h, fun _ _ _ => by omega, fun _ _ _ => by omega⟩

/-- An access of `k` units at an offset of `o` units ends within a size of `z` units, `o + k ≤ z`. -/
theorem measure_within {u o z k a lo hi : Int} (hu : 0 ≤ u) (ha : a - lo = u * o) (hs : u * z ≤ hi - lo)
    (h : o - z ≤ -k) : a + u * k ≤ hi := by
  have h1 : u * (o + k) ≤ u * z := Int.mul_le_mul_of_nonneg_left (by omega) hu
  rw [Int.mul_add] at h1
  omega

/-- Two values of a type of `2 * M` values from `lo` that differ by a multiple of its size are one value. -/
theorem window {v w lo : Int} (hv : lo ≤ v ∧ v < lo + 2 * M) (hw : lo ≤ w ∧ w < lo + 2 * M)
    (h : (v - w) % (2 * M) = 0) : v = w := by
  simp only [M] at *
  omega

/-- A join's arm names a sum: where the arm's operands are a constant step from operands whose sum `n` it knows,
and `n` moved by both steps is in the type's range, the arm's sum is that. -/
theorem carried_sum {x y a b n v lo : Int} (hn : (n - (x + y)) % (2 * M) = 0)
    (hv : (v - (x + a + (y + b))) % (2 * M) = 0) (hr : lo ≤ v ∧ v < lo + 2 * M)
    (hs : lo ≤ n + (a + b) ∧ n + (a + b) < lo + 2 * M) : v = n + (a + b) :=
  window hr hs (by simp only [M] at *; omega)

/-- The same for a difference. -/
theorem carried_difference {x y a b n v lo : Int} (hn : (n - (x - y)) % (2 * M) = 0)
    (hv : (v - (x + a - (y + b))) % (2 * M) = 0) (hr : lo ≤ v ∧ v < lo + 2 * M)
    (hs : lo ≤ n + (a - b) ∧ n + (a - b) < lo + 2 * M) : v = n + (a - b) :=
  window hr hs (by simp only [M] at *; omega)

/-- What a sum that does not wrap says of an operand once the other's lower bound is known: the prover states it
at each comparison that touches the sum or an operand. -/
theorem sum_operand {t x y l : Int} (ht : t = x + y) (hl : l ≤ y) : x - t ≤ -l := by
  omega

/-- Two pointers whose bounds have one lower end are ordered as their offsets in units of `u`, and so are their
addresses: each offset is within its bounds, so neither address wrapped. -/
theorem pointer_order {u a b lo x y : Int} (hu : 0 < u) (ha : a - lo = u * x) (hb : b - lo = u * y) :
    (a < b ↔ x < y) ∧ (a ≤ b ↔ x ≤ y) := by
  have h : a - b = u * (x - y) := by rw [Int.mul_sub]; omega
  constructor <;> constructor <;> intro hab
  · exact Int.lt_of_mul_lt_mul_left (a := u) (by omega) (Int.le_of_lt hu)
  · have := Int.mul_lt_mul_of_pos_left hab hu; omega
  · exact Int.le_of_mul_le_mul_left (a := u) (by omega) hu
  · have := Int.mul_le_mul_of_nonneg_left hab (Int.le_of_lt hu); omega

/-- Their difference in bytes, divided by `u`, is the difference of the offsets. -/
theorem pointer_difference {u a b lo x y : Int} (hu : 0 < u) (ha : a - lo = u * x) (hb : b - lo = u * y) :
    (a - b).tdiv u = x - y := by
  have h : a - b = u * (x - y) := by rw [Int.mul_sub]; omega
  rw [h, Int.mul_tdiv_cancel_left _ (by omega)]

/-- A step back by `y` is a step by `-y`: the bounds stay, and `-y` joins the terms the offset is the sum of. -/
theorem op_sub_ptr {a lo hi y : Int} :
    Op.apply .sub (.ptr a lo hi) (.int y) = Op.apply .add (.ptr a lo hi) (.int (-y)) := by
  simp [Op.apply, Int.sub_eq_add_neg]

/-- Two steps of a pointer by integers are one step by their mathematical sum: a pointer's offset term is the sum
of its addends, with no wrap, unlike an integer `add`. -/
theorem op_add_ptr_twice {a lo hi x y : Int} {q v : Val} (hq : Op.apply .add (.ptr a lo hi) (.int x) = some q)
    (hv : Op.apply .add q (.int y) = some v) : v = .ptr (a + (x + y)) lo hi := by
  simp only [Op.apply, Option.some.injEq] at hq
  subst hq
  simp only [Op.apply, Option.some.injEq] at hv
  subst hv
  rw [Int.add_assoc]

/-- On the edge where two integers differ, an order between them that holds is strict: the prover's fact
that `x - y ≤ -1` on a `ne` edge where `x - y ≤ 0`. -/
theorem ne_le_lt {x y : Int} (hne : x ≠ y) (hle : x - y ≤ 0) : x - y ≤ -1 := by
  omega

/-- `terminated` holds for any pointer at the same address whose bounds reach as far: it reads the cells from
the address up, so a window that starts at the address and ends at or past the first pointer's end holds the
same 0. A full-size `narrow` and the prover's check of a literal's pointer are this case. -/
theorem Cond.terminated_mono {st : St} {p q : Opd} {x lo hi lo' hi' : Int} (hp : p.eval st = .ptr x lo hi)
    (hq : q.eval st = .ptr x lo' hi') (hlo : lo' ≤ x) (hhi : hi ≤ hi')
    (ht : (Cond.terminated p).eval st = true) : (Cond.terminated q).eval st = true := by
  simp only [Cond.eval, hp, hq, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
    at ht ⊢
  obtain ⟨_, i, hi_lt, h0⟩ := ht
  exact ⟨hlo, i, by omega, h0⟩

/-- `terminated p` where a cell between `p` and its upper bound holds 0: a byte loaded from or stored to `y`,
not written since, as far from the common start as `q`'s offset says. -/
theorem Cond.terminated_at {st : St} {p : Opd} {x lo hi y : Int} (hp : p.eval st = .ptr x lo hi) (hlo : lo ≤ x)
    (hx : x ≤ y) (hy : y < hi) (h0 : st.mem y = .int 0) : (Cond.terminated p).eval st = true := by
  simp only [Cond.eval, hp, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  exact ⟨hlo, (y - x).toNat, by omega, by rw [show x + ((y - x).toNat : Int) = y by omega]; exact h0⟩

/-- The length of a terminated string is where its first 0 is: that cell is inside the pointer's bounds and
holds 0, so the bytes up to and with it are inside them too. -/
theorem strLen_spec {st : St} {p : Opd} {x lo hi : Int} (hp : p.eval st = .ptr x lo hi)
    (ht : (Cond.terminated p).eval st = true) :
    0 ≤ strLen st.mem x lo hi ∧ x + strLen st.mem x lo hi < hi ∧ st.mem (x + strLen st.mem x lo hi) = .int 0 := by
  simp only [Cond.eval, hp, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at ht
  obtain ⟨hlo, i, hi_lt, h0⟩ := ht
  unfold strLen
  cases hf : (List.range (hi - x).toNat).find? fun i : Nat =>
      decide (lo ≤ x + i) && decide (st.mem (x + i) = .int 0) with
  | none =>
    have := List.find?_eq_none.mp hf i (List.mem_range.mpr hi_lt)
    simp [h0] at this; omega
  | some n =>
    have h1 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have h2 := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    simp only [Option.map_some]
    exact ⟨by omega, by omega, h2.2⟩

/-- The pointer at a string's length, and any before it that is not below the string, is terminated. -/
theorem Cond.terminated_length {st : St} {p q : Opd} {x lo hi k : Int} (hp : p.eval st = .ptr x lo hi)
    (hq : q.eval st = .ptr (x + k) lo hi) (hlo : lo ≤ x) (h0 : 0 ≤ k) (hk : k ≤ strLen st.mem x lo hi)
    (ht : (Cond.terminated p).eval st = true) : (Cond.terminated q).eval st = true :=
  have h := strLen_spec hp ht
  Cond.terminated_at hq (by omega) (by omega) h.2.1 h.2.2

/-- A difference that does not wrap is at most the most its left operand is less the least its right one is. -/
theorem difference_most {n x y h l : Int} (hn : n = x - y) (hx : x ≤ h) (hy : l ≤ y) : n ≤ h - l := by
  omega

/-- A sum over a base `x` where the step is at most `e - x + d`, with `e - x` a difference that does not wrap, is
at most `e + d`: a forward step behind a test of the room left. -/
theorem below_end {t x y e r d : Int} (ht : t = x + y) (hr : r = e - x) (hy : y ≤ r + d) : t ≤ e + d := by
  omega

/-- The mirror for a step back that is at most `x - b + d`. -/
theorem above_start {t x y b r d : Int} (ht : t = x - y) (hr : r = x - b) (hy : y ≤ r + d) : b ≤ t + d := by
  omega

/-- A term that one arm of a join pins to a constant `k` is related there to every term with a lower bound. -/
theorem pinned {x y k l : Int} (hx : x = k) (hy : l ≤ y) : x - y ≤ k - l := by
  omega

end SafeC.BoundsCore
