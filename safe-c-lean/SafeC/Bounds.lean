-- Static bounds (static-bounds.md, R12), static mode only: no access is checked at run time, so one out of
-- bounds is UB. The checker is the ideal one: an access is accepted when its facts, any predicate on the
-- state, entail the index is in bounds; that Safe C's prover accepts no more is not proved here. Program
-- `+` and `-` wrap at one width (static-bounds.md:58, -fwrapv); a run has no overflow trap.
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

def exec : Nat → St → Stmt → Out
  | 0, _, _ => .outOfFuel
  | n + 1, st, s =>
    match s with
    | .skip => .ok st
    | .assign x e => .ok (st.set x (e.eval st))
    | .access k i => if 0 ≤ i.eval st ∧ i.eval st < st.len k then .ok st else .ub
    | .seq s t => (exec n st s).then fun st' => exec n st' t
    | .ite a b s t => if a.eval st < b.eval st then exec n st s else exec n st t
    | .loop a b s =>
      if a.eval st < b.eval st then (exec n st s).then fun st' => exec n st' (.loop a b s) else .ok st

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

def Rules.full : Rules := ⟨true, true, true, true⟩

abbrev Assn := St → Prop

/-- The checker: `Ok R P s Q` when `s`, started in a state with facts `P`, is accepted and ends with `Q`.
A branch adds its condition on the edge taken (static-bounds.md:31-33). -/
inductive Ok (R : Rules) : Assn → Stmt → Assn → Prop
  | skip : Ok R P .skip P
  | assign : Ok R (fun st => Q (st.set x (e.eval st))) (.assign x e) Q
  | assignKeeps : R.assignKills = false → Ok R P (.assign x e) P
  | assignExact : R.noWrap = false →
      Ok R (fun st => Q (st.set x (a.eval st + b.eval st))) (.assign x (.add a b)) Q
  | access : (∀ st, P st → 0 ≤ i.eval st ∧ i.eval st < st.len k) → Ok R P (.access k i) P
  | accessUnproved : R.accessProved = false → Ok R P (.access k i) P
  | seq : Ok R P s Q → Ok R Q t S → Ok R P (.seq s t) S
  | ite : Ok R (fun st => P st ∧ a.eval st < b.eval st) s Q →
      Ok R (fun st => P st ∧ ¬ a.eval st < b.eval st) t Q → Ok R P (.ite a b s t) Q
  | loop : Ok R (fun st => P st ∧ a.eval st < b.eval st) s P →
      Ok R P (.loop a b s) (fun st => P st ∧ ¬ a.eval st < b.eval st)
  | loopUnstable : R.loopStable = false → Ok R (fun st => P st ∧ a.eval st < b.eval st) s Q →
      Ok R P (.loop a b s) (fun st => P st ∧ ¬ a.eval st < b.eval st)
  | conseq : (∀ st, P' st → P st) → Ok R P s Q → (∀ st, Q st → Q' st) → Ok R P' s Q'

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

theorem sound {P Q : Assn} {s : Stmt} (h : Ok Rules.full P s Q) :
    ∀ (fuel : Nat) (st : St), P st → Safe Q (exec fuel st s) := by
  induction h with
  | skip => intro fuel st hP; cases fuel <;> simp [exec, Safe, hP]
  | assign => intro fuel st hP; cases fuel <;> simp [exec, Safe, hP]
  | assignKeeps h => exact absurd h (by decide)
  | assignExact h => exact absurd h (by decide)
  | access hb =>
    intro fuel st hP; cases fuel with
    | zero => trivial
    | succ n => simp only [exec, hb st hP, and_self, ↓reduceIte]; exact hP
  | accessUnproved h => exact absurd h (by decide)
  | seq _ _ ih1 ih2 =>
    intro fuel st hP; cases fuel with
    | zero => trivial
    | succ n => exact Safe.then (ih1 n st hP) fun st' h' => ih2 n st' h'
  | ite _ _ ih1 ih2 =>
    intro fuel st hP; cases fuel with
    | zero => trivial
    | succ n =>
      simp only [exec]; split
      · exact ih1 n st ⟨hP, by assumption⟩
      · exact ih2 n st ⟨hP, by assumption⟩
  | @loop P a b s _ ih =>
    intro fuel; induction fuel with
    | zero => intro _ _; trivial
    | succ n ihn =>
      intro st hP; simp only [exec]; split
      · exact Safe.then (ih n st ⟨hP, by assumption⟩) fun st' h' => ihn st' h'
      · exact ⟨hP, by assumption⟩
  | loopUnstable h => exact absurd h (by decide)
  | conseq hP _ hQ ih => intro fuel st h; exact Safe.mono hQ (ih fuel st (hP st h))

/-- R2 and R12 for bounds: an accepted program, started in a state its facts hold in, never reaches UB. -/
theorem bounds_sound {P Q : Assn} {s : Stmt} (h : Ok Rules.full P s Q) (fuel : Nat) (st : St)
    (hP : P st) : (exec fuel st s).isUB = false := by
  have := sound h fuel st hP
  revert this; cases exec fuel st s <;> simp [Safe, Out.isUB]

/-- A program that reaches UB from a state its facts hold in has no derivation under the full rules. -/
theorem rejected {P Q : Assn} {s : Stmt} {fuel : Nat} {st : St} (hP : P st)
    (hub : (exec fuel st s).isUB = true) : ¬ Ok Rules.full P s Q := fun h => by
  rw [bounds_sound h fuel st hP] at hub; exact absurd hub (by decide)

/-! ## Coherence: the rules accept a program that accesses an array -/

@[simp] theorem St.set_v (st : St) (x : Nat) (z : Int) (y : Nat) :
    (st.set x z).v y = if y = x then z else st.v y := rfl
@[simp] theorem St.set_len (st : St) (x : Nat) (z : Int) : (st.set x z).len = st.len := rfl

/-- `for (i = 0; i < n; i++) a[i];` with `n` the length of `a` (`int *__counted_by(n) a`). -/
def scan : Stmt :=
  .seq (.assign 0 (.lit 0))
    (.loop (.var 0) (.var 1) (.seq (.access 0 (.var 0)) (.assign 0 (.add (.var 0) (.lit 1)))))

def scanPre : Assn := fun st => st.v 1 = st.len 0 ∧ (st.len 0 : Int) < M

theorem scan_ok : Ok Rules.full scanPre scan (fun _ => True) := by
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

theorem scan_runs : (match exec 20 scanStart scan with | .ok _ => true | _ => false) = true := by decide

/-! ## Each rule is needed: relaxed, it accepts a program that reaches UB -/

/-- `int a[1]; a[5];` -/
def unproved : Stmt := .access 0 (.lit 5)
def lenOne : St := ⟨fun _ => 0, fun _ => 1⟩

theorem need_accessProved :
    Ok { Rules.full with accessProved := false } (fun _ => True) unproved (fun _ => True) ∧
    (exec 5 lenOne unproved).isUB = true ∧ ¬ Ok Rules.full (fun _ => True) unproved (fun _ => True) :=
  ⟨.accessUnproved rfl, by decide, rejected (fuel := 5) (st := lenOne) trivial (by decide)⟩

/-- `int a[1]; i = 0; i = 5; a[i];`, with `i = 0` kept across `i = 5`. -/
def stale : Stmt := .seq (.assign 0 (.lit 5)) (.access 0 (.var 0))
def zeroAndOne : Assn := fun st => st.v 0 = 0 ∧ st.len 0 = 1

theorem need_assignKills :
    Ok { Rules.full with assignKills := false } zeroAndOne stale zeroAndOne ∧
    (exec 5 lenOne stale).isUB = true ∧ ¬ Ok Rules.full zeroAndOne stale zeroAndOne :=
  ⟨.seq (.assignKeeps rfl) (.access fun st h => by
      simp only [zeroAndOne] at h; simp only [Expr.eval, h.1, h.2]; decide),
   by decide, rejected (fuel := 5) (st := lenOne) ⟨rfl, rfl⟩ (by decide)⟩

/-- `int a[1]; i = 0; while (i < 3) { a[i]; i++; }`, with `i = 0` assumed at the head on every pass. -/
def unstable : Stmt :=
  .loop (.var 0) (.lit 3) (.seq (.access 0 (.var 0)) (.assign 0 (.add (.var 0) (.lit 1))))

theorem need_loopStable :
    Ok { Rules.full with loopStable := false } zeroAndOne unstable
      (fun st => zeroAndOne st ∧ ¬ (Expr.var 0).eval st < (Expr.lit 3).eval st) ∧
    (exec 10 lenOne unstable).isUB = true ∧
    ¬ Ok Rules.full zeroAndOne unstable
      (fun st => zeroAndOne st ∧ ¬ (Expr.var 0).eval st < (Expr.lit 3).eval st) :=
  ⟨.loopUnstable rfl (.seq (.access fun st h => by
      simp only [zeroAndOne] at h; simp only [Expr.eval, h.1.1, h.1.2]; decide)
      (.conseq (fun _ _ => trivial) (Ok.assign (Q := fun _ => True)) fun _ _ => trivial)),
   by decide, rejected (fuel := 10) (st := lenOne) ⟨rfl, rfl⟩ (by decide)⟩

/-- `int a[4]; if (1 < i) { j = i + 1; if (j < 4) a[j]; }`, with `i + 1` taken as exact: at `i = M - 1`
it wraps to `-M`. -/
def signedWrap : Stmt :=
  .ite (.lit 1) (.var 0)
    (.seq (.assign 1 (.add (.var 0) (.lit 1))) (.ite (.var 1) (.lit 4) (.access 0 (.var 1)) .skip)) .skip
def lenFour : Assn := fun st => st.len 0 = 4
def atMax : St := ⟨upd (fun _ => 0) 0 (M - 1), fun _ => 4⟩

theorem need_noWrap :
    Ok { Rules.full with noWrap := false } lenFour signedWrap (fun _ => True) ∧
    (exec 6 atMax signedWrap).isUB = true ∧ ¬ Ok Rules.full lenFour signedWrap (fun _ => True) := by
  refine ⟨?_, by decide, rejected (fuel := 6) (st := atMax) rfl (by decide)⟩
  refine .ite ?_ (.conseq (fun _ _ => trivial) .skip fun _ _ => trivial)
  refine .seq (Q := fun st => st.len 0 = 4 ∧ 3 ≤ st.v 1)
    (.conseq (fun st h => ?_) (.assignExact rfl) fun _ h => h) ?_
  · obtain ⟨h1, h2⟩ := h; simp only [Expr.eval] at h2; simp [Expr.eval, lenFour] at h1 ⊢
    exact ⟨h1, by omega⟩
  · refine .ite (.conseq (fun _ h => h) (.access fun st h => ?_) fun _ _ => trivial)
      (.conseq (fun _ _ => trivial) .skip fun _ _ => trivial)
    obtain ⟨⟨h1, h2⟩, h3⟩ := h; simp only [Expr.eval] at h3 ⊢; omega

#print axioms bounds_sound

end SafeC.Bounds
