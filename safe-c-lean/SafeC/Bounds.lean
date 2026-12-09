-- Static bounds (static-bounds.md, R12), static mode only: no access is checked at run time, so one out of
-- bounds is UB. The checker is the ideal one: an access is accepted when its facts, any predicate on the
-- state, entail the index is in bounds; that Safe C's prover accepts no more is not proved here. Program
-- `+` and `-` wrap at one width (static-bounds.md:58, -fwrapv); a run has no overflow trap.
-- `_Pre` and `_Post` are predicates over a function's entry state and result (iteration 2).
namespace SafeC.Bounds

def upd {α : Type} (f : Nat → α) (x : Nat) (v : α) : Nat → α := fun y => if y = x then v else f y

/-- Integer locals `x_k`, and arrays `a_k` whose lengths never change. -/
structure St where
  v : Nat → Int
  len : Nat → Nat

def St.set (st : St) (x : Nat) (z : Int) : St := { st with v := upd st.v x z }

def M : Int := 2 ^ 31

def wrap (z : Int) : Int := (z + M) % (2 * M) - M

inductive Expr where
  | var (x : Nat)
  | lit (z : Int)
  | add (a b : Expr)
  | sub (a b : Expr)

def Expr.eval (st : St) : Expr → Int
  | .var x => st.v x
  | .lit z => z
  | .add a b => wrap (a.eval st + b.eval st)
  | .sub a b => wrap (a.eval st - b.eval st)

inductive Stmt where
  | skip
  | assign (x : Nat) (e : Expr)
  /-- `a_k[i]`, read or written: the one obligation kind of the model. -/
  | access (k : Nat) (i : Expr)
  | seq (s t : Stmt)
  /-- `if (a < b) s else t` -/
  | ite (a b : Expr) (s t : Stmt)
  /-- `while (a < b) s` -/
  | loop (a b : Expr) (s : Stmt)
  /-- `x = f(args)`, a direct call. -/
  | call (x f : Nat) (args : List Expr)

/-- A function with a contract over its entry state `e`: `_Pre` is `pre e`, and `_Post` is `post e r` for the
result `r`, the value of `ret` at the end of `body`. -/
structure Fn where
  body : Stmt
  ret : Nat
  pre : St → Prop
  post : St → Int → Prop

def St.entry (st : St) (args : List Expr) : St := ⟨fun k => (args.getD k (.lit 0)).eval st, st.len⟩

/-- No `trap`: under R12 there is no check to stop at. -/
inductive Out where
  | ok (st : St)
  | ub
  | outOfFuel

def Out.isUB : Out → Bool
  | .ub => true
  | _ => false

def Out.then (o : Out) (f : St → Out) : Out :=
  match o with
  | .ok st => f st
  | .ub => .ub
  | .outOfFuel => .outOfFuel

def exec (Γ : Nat → Fn) : Nat → St → Stmt → Out
  | 0, _, _ => .outOfFuel
  | n + 1, st, s =>
    match s with
    | .skip => .ok st
    | .assign x e => .ok (st.set x (e.eval st))
    | .access k i => if 0 ≤ i.eval st ∧ i.eval st < st.len k then .ok st else .ub
    | .seq s t => (exec Γ n st s).then fun st' => exec Γ n st' t
    | .ite a b s t => if a.eval st < b.eval st then exec Γ n st s else exec Γ n st t
    | .loop a b s =>
      if a.eval st < b.eval st then (exec Γ n st s).then fun st' => exec Γ n st' (.loop a b s) else .ok st
    | .call x f args =>
      (exec Γ n (st.entry args) (Γ f).body).then fun st' => .ok (st.set x (st'.v (Γ f).ret))

/-- One switch per rule of S this model has that keeps a program from being accepted. -/
structure Rules where
  /-- static-bounds.md:4-5, :72: an access the facts do not prove in bounds is an error. -/
  accessProved : Bool
  /-- static-bounds.md:41: an assignment drops the facts on its variable. -/
  assignKills : Bool
  /-- static-bounds.md:45: the facts at a loop's head are those stable across the back edge. -/
  loopStable : Bool
  /-- static-bounds.md:58: a sum is exact in facts only where the facts show it does not wrap. -/
  noWrap : Bool
  /-- static-bounds.md:148: each direct call proves the callee's `_Pre`. -/
  callProvesPre : Bool
  /-- static-bounds.md:154: each `return` proves the `_Post`. It gates `Checked`, not a constructor (as
  Core.lean `pOk`): the obligation is the end of a body's derivation, which no constructor of `Ok` carries. -/
  bodyProvesPost : Bool

def Rules.full : Rules := ⟨true, true, true, true, true, true⟩

abbrev Assn := St → Prop

/-- The checker: `Ok R P s Q` when `s`, started in a state with facts `P`, is accepted and ends with `Q`.
A branch adds its condition on the edge taken (static-bounds.md:31-33). -/
inductive Ok (R : Rules) (Γ : Nat → Fn) : Assn → Stmt → Assn → Prop
  | skip : Ok R Γ P .skip P
  | assign : Ok R Γ (fun st => Q (st.set x (e.eval st))) (.assign x e) Q
  | assignKeeps : R.assignKills = false → Ok R Γ P (.assign x e) P
  | assignExact : R.noWrap = false →
      Ok R Γ (fun st => Q (st.set x (a.eval st + b.eval st))) (.assign x (.add a b)) Q
  | access : (∀ st, P st → 0 ≤ i.eval st ∧ i.eval st < st.len k) → Ok R Γ P (.access k i) P
  | accessUnproved : R.accessProved = false → Ok R Γ P (.access k i) P
  | seq : Ok R Γ P s Q → Ok R Γ Q t S → Ok R Γ P (.seq s t) S
  | ite : Ok R Γ (fun st => P st ∧ a.eval st < b.eval st) s Q →
      Ok R Γ (fun st => P st ∧ ¬ a.eval st < b.eval st) t Q → Ok R Γ P (.ite a b s t) Q
  | loop : Ok R Γ (fun st => P st ∧ a.eval st < b.eval st) s P →
      Ok R Γ P (.loop a b s) (fun st => P st ∧ ¬ a.eval st < b.eval st)
  | loopUnstable : R.loopStable = false → Ok R Γ (fun st => P st ∧ a.eval st < b.eval st) s Q →
      Ok R Γ P (.loop a b s) (fun st => P st ∧ ¬ a.eval st < b.eval st)
  | call : (∀ st, P st → (Γ f).pre (st.entry args)) →
      (∀ st r, P st → (Γ f).post (st.entry args) r → Q (st.set x r)) → Ok R Γ P (.call x f args) Q
  | callUnproved : R.callProvesPre = false →
      (∀ st r, P st → (Γ f).post (st.entry args) r → Q (st.set x r)) → Ok R Γ P (.call x f args) Q
  | conseq : (∀ st, P' st → P st) → Ok R Γ P s Q → (∀ st, Q st → Q' st) → Ok R Γ P' s Q'

/-- Every function is accepted: its body, started in an entry state `e` with `_Pre`, ends with `_Post`. -/
def Checked (R : Rules) (Γ : Nat → Fn) : Prop :=
  ∀ f e, (Γ f).pre e →
    Ok R Γ (fun st => st = e) (Γ f).body (fun st => R.bodyProvesPost = false ∨ (Γ f).post e (st.v (Γ f).ret))

/-! ## Soundness -/

/-- What a run may end in when it started in `P`: never UB, and `Q` when it ends. -/
def Safe (Q : Assn) : Out → Prop
  | .ok st => Q st
  | .ub => False
  | .outOfFuel => True

theorem Safe.mono {Q Q' : Assn} (h : ∀ st, Q st → Q' st) : ∀ {o : Out}, Safe Q o → Safe Q' o
  | .ok st, s => h st s
  | .ub, s => s
  | .outOfFuel, _ => trivial

theorem Safe.then {Q S : Assn} {o : Out} {f : St → Out} (ho : Safe Q o)
    (hf : ∀ st, Q st → Safe S (f st)) : Safe S (o.then f) := by
  cases o with
  | ok st => exact hf st ho
  | ub => exact ho.elim
  | outOfFuel => trivial

theorem sound {Γ : Nat → Fn} (hΓ : Checked Rules.full Γ) :
    ∀ (fuel : Nat) {P Q : Assn} {s : Stmt}, Ok Rules.full Γ P s Q →
      ∀ (st : St), P st → Safe Q (exec Γ fuel st s) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _; trivial
  | succ n ihn =>
    intro P Q s h
    induction h with
    | skip => intro st hP; simp [exec, Safe, hP]
    | assign => intro st hP; simp [exec, Safe, hP]
    | assignKeeps h => exact absurd h (by decide)
    | assignExact h => exact absurd h (by decide)
    | access hb => intro st hP; simp only [exec, hb st hP, and_self, ↓reduceIte]; exact hP
    | accessUnproved h => exact absurd h (by decide)
    | seq h1 h2 _ _ =>
      intro st hP; exact Safe.then (ihn h1 st hP) fun st' h' => ihn h2 st' h'
    | ite h1 h2 _ _ =>
      intro st hP; simp only [exec]; split
      · exact ihn h1 st ⟨hP, by assumption⟩
      · exact ihn h2 st ⟨hP, by assumption⟩
    | loop hb _ =>
      intro st hP; simp only [exec]; split
      · exact Safe.then (ihn hb st ⟨hP, by assumption⟩) fun st' h' => ihn (.loop hb) st' h'
      · exact ⟨hP, by assumption⟩
    | loopUnstable h => exact absurd h (by decide)
    | call hpre hpost =>
      intro st hP
      exact Safe.then (ihn (hΓ _ _ (hpre st hP)) _ rfl) fun _ h' =>
        hpost st _ hP (Or.resolve_left h' (by decide))
    | callUnproved h => exact absurd h (by decide)
    | conseq hP _ hQ ih => intro st h; exact Safe.mono hQ (ih st (hP st h))

/-- R2 for bounds and contracts: an accepted program, started in a state its facts hold in, never reaches UB.
R3 and R4 hold by the form of `Ok.call` and `Checked`, not by this theorem. -/
theorem bounds_sound {Γ : Nat → Fn} (hΓ : Checked Rules.full Γ) {P Q : Assn} {s : Stmt}
    (h : Ok Rules.full Γ P s Q) (fuel : Nat) (st : St) (hP : P st) : (exec Γ fuel st s).isUB = false := by
  have := sound hΓ fuel h st hP
  revert this; cases exec Γ fuel st s <;> simp [Safe, Out.isUB]

/-- A program that reaches UB from a state its facts hold in has no derivation under the full rules. -/
theorem rejected {Γ : Nat → Fn} (hΓ : Checked Rules.full Γ) {P Q : Assn} {s : Stmt} {fuel : Nat} {st : St}
    (hP : P st) (hub : (exec Γ fuel st s).isUB = true) : ¬ Ok Rules.full Γ P s Q := fun h => by
  rw [bounds_sound hΓ h fuel st hP] at hub; exact absurd hub (by decide)

def noFns : Nat → Fn := fun _ => ⟨.skip, 0, fun _ => True, fun _ _ => True⟩

theorem noFns_checked : Checked Rules.full noFns := fun _ _ _ =>
  .conseq (fun _ h => h) .skip fun _ _ => Or.inr trivial

/-! ## Coherence: the rules accept a program that accesses an array -/

@[simp] theorem St.set_v (st : St) (x : Nat) (z : Int) (y : Nat) :
    (st.set x z).v y = if y = x then z else st.v y := rfl
@[simp] theorem St.set_len (st : St) (x : Nat) (z : Int) : (st.set x z).len = st.len := rfl

/-- `for (i = 0; i < n; i++) a[i];` with `n` the length of `a` (`int *__counted_by(n) a`). -/
def scan : Stmt :=
  .seq (.assign 0 (.lit 0))
    (.loop (.var 0) (.var 1) (.seq (.access 0 (.var 0)) (.assign 0 (.add (.var 0) (.lit 1)))))

def scanPre : Assn := fun st => st.v 1 = st.len 0 ∧ (st.len 0 : Int) < M

theorem scan_ok : Ok Rules.full noFns scanPre scan (fun _ => True) := by
  let I : Assn := fun st => 0 ≤ st.v 0 ∧ st.v 1 = st.len 0 ∧ (st.len 0 : Int) < M
  refine .seq (Q := I) (.conseq (fun st (h : scanPre st) => ?_) .assign fun _ h => h) ?_
  · simpa [I, Expr.eval, scanPre] using h
  · refine .conseq (fun _ h => h) (.loop ?_) fun _ _ => trivial
    refine .seq (.access fun st h => ?_) (.conseq (fun st h => ?_) .assign fun _ h => h)
    · obtain ⟨⟨h0, h1, _⟩, h2⟩ := h; simp only [Expr.eval] at h2 ⊢; omega
    · obtain ⟨⟨h0, h1, h3⟩, h2⟩ := h
      simp only [Expr.eval] at h2
      simp only [I, Expr.eval, St.set_v, St.set_len, ↓reduceIte]
      simp only [wrap, M] at *
      omega

def scanStart : St := ⟨upd (fun _ => 0) 1 3, fun _ => 3⟩

theorem scanStart_pre : scanPre scanStart := by simp [scanPre, scanStart, upd, M]

theorem scan_runs : (match exec noFns 20 scanStart scan with | .ok _ => true | _ => false) = true := by decide

/-! ## Each rule is needed: relaxed, it accepts a program that reaches UB -/

/-- `int a[1]; a[5];` -/
def unproved : Stmt := .access 0 (.lit 5)
def lenOne : St := ⟨fun _ => 0, fun _ => 1⟩

theorem need_accessProved :
    Ok { Rules.full with accessProved := false } noFns (fun _ => True) unproved (fun _ => True) ∧
    (exec noFns 5 lenOne unproved).isUB = true ∧ ¬ Ok Rules.full noFns (fun _ => True) unproved (fun _ => True) :=
  ⟨.accessUnproved rfl, by decide, rejected noFns_checked (fuel := 5) (st := lenOne) trivial (by decide)⟩

/-- `int a[1]; i = 0; i = 5; a[i];`, with `i = 0` kept across `i = 5`. -/
def stale : Stmt := .seq (.assign 0 (.lit 5)) (.access 0 (.var 0))
def zeroAndOne : Assn := fun st => st.v 0 = 0 ∧ st.len 0 = 1

theorem need_assignKills :
    Ok { Rules.full with assignKills := false } noFns zeroAndOne stale zeroAndOne ∧
    (exec noFns 5 lenOne stale).isUB = true ∧ ¬ Ok Rules.full noFns zeroAndOne stale zeroAndOne :=
  ⟨.seq (.assignKeeps rfl) (.access fun st h => by
      simp only [zeroAndOne] at h; simp only [Expr.eval, h.1, h.2]; decide),
   by decide, rejected noFns_checked (fuel := 5) (st := lenOne) ⟨rfl, rfl⟩ (by decide)⟩

/-- `int a[1]; i = 0; while (i < 3) { a[i]; i++; }`, with `i = 0` assumed at the head on every pass. -/
def unstable : Stmt :=
  .loop (.var 0) (.lit 3) (.seq (.access 0 (.var 0)) (.assign 0 (.add (.var 0) (.lit 1))))

theorem need_loopStable :
    Ok { Rules.full with loopStable := false } noFns zeroAndOne unstable
      (fun st => zeroAndOne st ∧ ¬ (Expr.var 0).eval st < (Expr.lit 3).eval st) ∧
    (exec noFns 10 lenOne unstable).isUB = true ∧
    ¬ Ok Rules.full noFns zeroAndOne unstable
      (fun st => zeroAndOne st ∧ ¬ (Expr.var 0).eval st < (Expr.lit 3).eval st) :=
  ⟨.loopUnstable rfl (.seq (.access fun st h => by
      simp only [zeroAndOne] at h; simp only [Expr.eval, h.1.1, h.1.2]; decide)
      (.conseq (fun _ _ => trivial) (Ok.assign (Q := fun _ => True)) fun _ _ => trivial)),
   by decide, rejected noFns_checked (fuel := 10) (st := lenOne) ⟨rfl, rfl⟩ (by decide)⟩

/-- `int a[4]; if (1 < i) { j = i + 1; if (j < 4) a[j]; }`, with `i + 1` taken as exact: at `i = M - 1`
it wraps to `-M`. -/
def signedWrap : Stmt :=
  .ite (.lit 1) (.var 0)
    (.seq (.assign 1 (.add (.var 0) (.lit 1))) (.ite (.var 1) (.lit 4) (.access 0 (.var 1)) .skip)) .skip
def lenFour : Assn := fun st => st.len 0 = 4
def atMax : St := ⟨upd (fun _ => 0) 0 (M - 1), fun _ => 4⟩

theorem need_noWrap :
    Ok { Rules.full with noWrap := false } noFns lenFour signedWrap (fun _ => True) ∧
    (exec noFns 6 atMax signedWrap).isUB = true ∧ ¬ Ok Rules.full noFns lenFour signedWrap (fun _ => True) := by
  refine ⟨?_, by decide, rejected noFns_checked (fuel := 6) (st := atMax) rfl (by decide)⟩
  refine .ite ?_ (.conseq (fun _ _ => trivial) .skip fun _ _ => trivial)
  refine .seq (Q := fun st => st.len 0 = 4 ∧ 3 ≤ st.v 1)
    (.conseq (fun st h => ?_) (.assignExact rfl) fun _ h => h) ?_
  · obtain ⟨h1, h2⟩ := h; simp only [Expr.eval] at h2; simp [Expr.eval, lenFour] at h1 ⊢
    exact ⟨h1, by omega⟩
  · refine .ite (.conseq (fun _ h => h) (.access fun st h => ?_) fun _ _ => trivial)
      (.conseq (fun _ _ => trivial) .skip fun _ _ => trivial)
    obtain ⟨⟨h1, h2⟩, h3⟩ := h; simp only [Expr.eval] at h3 ⊢; omega

/-! ## Contracts: a call proves `_Pre` and gets `_Post` -/

@[simp] theorem St.entry_v (st : St) (args : List Expr) (k : Nat) :
    (st.entry args).v k = (args.getD k (.lit 0)).eval st := rfl
@[simp] theorem St.entry_len (st : St) (args : List Expr) : (st.entry args).len = st.len := rfl

/-- `int last(int n) _Pre(1 <= n) _Post(0 <= return && return < n) { int r = n - 1; return r; }` -/
def last : Fn :=
  ⟨.assign 1 (.sub (.var 0) (.lit 1)), 1, fun e => 1 ≤ e.v 0 ∧ e.v 0 < M,
   fun e r => 0 ≤ r ∧ r < e.v 0⟩

theorem last_checked : Checked Rules.full (fun _ => last) := fun _ e hpre =>
  .conseq (fun st (h : st = e) => by
      subst h; simp only [last, Expr.eval, St.set_v, ↓reduceIte] at hpre ⊢
      simp only [wrap, M] at *; right; omega)
    .assign fun _ h => h

/-- `int a[n]; if (0 < n) { x = last(n); a[x]; }` -/
def lastCall : Stmt :=
  .ite (.lit 0) (.var 0) (.seq (.call 1 0 [.var 0]) (.access 0 (.var 1))) .skip
def lastPre : Assn := fun st => st.v 0 = st.len 0 ∧ (st.len 0 : Int) < M

theorem lastCall_ok : Ok Rules.full (fun _ => last) lastPre lastCall (fun _ => True) := by
  refine .ite (.seq (Q := fun st => 0 ≤ st.v 1 ∧ st.v 1 < st.len 0) (.call ?_ ?_) ?_)
    (.conseq (fun _ _ => trivial) .skip fun _ _ => trivial)
  · intro st ⟨⟨h1, h2⟩, h3⟩; simp only [Expr.eval] at h3; simp [last, Expr.eval]; omega
  · intro st r ⟨⟨h1, h2⟩, _⟩ hpost
    simp [last, Expr.eval] at hpost; simp; omega
  · exact .conseq (fun _ h => h) (.access fun st h => by simp only [Expr.eval]; omega) fun _ _ => trivial

def lastStart : St := ⟨upd (fun _ => 0) 0 3, fun _ => 3⟩

theorem lastStart_pre : lastPre lastStart := by simp [lastPre, lastStart, upd, M]

theorem lastCall_runs :
    (match exec (fun _ => last) 10 lastStart lastCall with | .ok st => st.v 1 == 2 | _ => false) = true := by
  decide

/-- `void at(int p) _Pre(0 <= p && p < 1) { a[p]; }` called as `at(5)`, with `int a[1]`. -/
def atFn : Fn := ⟨.access 0 (.var 0), 0, fun e => 0 ≤ e.v 0 ∧ e.v 0 < e.len 0, fun _ _ => True⟩
def callAt : Stmt := .call 1 0 [.lit 5]

theorem atFn_checked (R : Rules) : Checked R (fun _ => atFn) := fun _ e hpre =>
  .conseq (fun st (h : st = e) => h) (.access fun st h => by subst h; exact hpre) fun _ _ => Or.inr trivial

theorem need_callProvesPre :
    (Checked { Rules.full with callProvesPre := false } (fun _ => atFn) ∧
      Ok { Rules.full with callProvesPre := false } (fun _ => atFn) (fun _ => True) callAt (fun _ => True)) ∧
    (exec (fun _ => atFn) 5 lenOne callAt).isUB = true ∧
    ¬ Ok Rules.full (fun _ => atFn) (fun _ => True) callAt (fun _ => True) :=
  ⟨⟨atFn_checked _, .callUnproved rfl fun _ _ _ _ => trivial⟩, by decide,
   rejected (atFn_checked _) (fuel := 5) (st := lenOne) trivial (by decide)⟩

/-- `int five(void) _Post(0 <= return && return < 1) { int r = 5; return r; }`, then `x = five(); a[x];`
with `int a[1]`. -/
def five : Fn := ⟨.assign 0 (.lit 5), 0, fun _ => True, fun _ r => 0 ≤ r ∧ r < 1⟩
def callFive : Stmt := .seq (.call 1 0 []) (.access 0 (.var 1))
def lenOneA : Assn := fun st => st.len 0 = 1

theorem need_bodyProvesPost :
    (Checked { Rules.full with bodyProvesPost := false } (fun _ => five) ∧
      Ok { Rules.full with bodyProvesPost := false } (fun _ => five) lenOneA callFive (fun _ => True)) ∧
    (exec (fun _ => five) 5 lenOne callFive).isUB = true ∧
    ¬ Checked Rules.full (fun _ => five) := by
  refine ⟨⟨fun _ _ _ => .conseq (fun _ _ => trivial) (Ok.assign (Q := fun _ => True))
      fun _ _ => Or.inl rfl, ?_⟩, by decide, fun h => ?_⟩
  · refine .seq (Q := fun st => 0 ≤ st.v 1 ∧ st.v 1 < st.len 0)
      (.call (fun _ _ => trivial) fun st r h hpost => ?_)
      (.conseq (fun _ h => h) (.access fun st h => by simp only [Expr.eval]; omega) fun _ _ => trivial)
    simp only [five] at hpost; simp only [lenOneA] at h; simp [h]; omega
  · have := sound h 2 (h 0 lenOne trivial) lenOne rfl
    simp [exec, Safe, five, Expr.eval] at this
    exact absurd this (by decide)

#print axioms bounds_sound

end SafeC.Bounds
