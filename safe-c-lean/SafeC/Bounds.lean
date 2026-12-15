-- Static bounds (static-bounds.md, R12), static mode only: no access is checked at run time, so one out of
-- bounds is UB. The checker is the ideal one: an access is accepted when its facts, any predicate on the
-- state, entail the index is in bounds; that Safe C's prover accepts no more is not proved here. Program
-- `+` and `-` wrap at one width (static-bounds.md:58, -fwrapv); a run has no overflow trap.
-- `_Pre` and `_Post` are predicates over a function's entry state and result (iteration 2). A library is
-- trusted to meet its types file (W1, iteration 3); one with no types file has `_Pre` False.
namespace SafeC.Bounds

def upd {α : Type} (f : Nat → α) (x : Nat) (v : α) : Nat → α := fun y => if y = x then v else f y

/-- Integer locals `x_k`, and arrays `a_k` whose lengths never change, with elements `a_k[i]` = `mem k i`. -/
structure St where
  v : Nat → Int
  len : Nat → Nat
  mem : Nat → Nat → Int

def St.set (st : St) (x : Nat) (z : Int) : St := { st with v := upd st.v x z }

def St.store (st : St) (k i : Nat) (z : Int) : St := { st with mem := upd st.mem k (upd (st.mem k) i z) }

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
  /-- `x = a_k[i]` -/
  | load (x k : Nat) (i : Expr)
  /-- `a_k[i] = e` -/
  | store (k : Nat) (i e : Expr)
  | seq (s t : Stmt)
  /-- `if (a < b) s else t` -/
  | ite (a b : Expr) (s t : Stmt)
  /-- `while (a < b) s` -/
  | loop (a b : Expr) (s : Stmt)
  /-- `x = f(args)`, a direct call. -/
  | call (x f : Nat) (args : List Expr)
  /-- `_Invariant(a < b);` in a loop body (closing-fact-gaps.md, R7): no effect at run time. -/
  | invariant (a b : Expr)

/-- A function with a contract over its entry state `e`: `_Pre` is `pre e`, and `_Post` is `post e r` for the
result `r`. -/
inductive Fn where
  /-- Safe C code: `r` is the value of `ret` at the end of `body`. -/
  | code (body : Stmt) (ret : Nat) (pre : St → Prop) (post : St → Int → Prop)
  /-- A library a types file describes: `impl` is the real library, `none` its UB. -/
  | lib (impl : St → Option Int) (pre : St → Prop) (post : St → Int → Prop)

def Fn.pre : Fn → St → Prop
  | .code _ _ pre _ => pre
  | .lib _ pre _ => pre

def Fn.post : Fn → St → Int → Prop
  | .code _ _ _ post => post
  | .lib _ _ post => post

def St.entry (st : St) (args : List Expr) : St := ⟨fun k => (args.getD k (.lit 0)).eval st, st.len, st.mem⟩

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
    | .load x k i =>
      if 0 ≤ i.eval st ∧ i.eval st < st.len k then .ok (st.set x (st.mem k (i.eval st).toNat)) else .ub
    | .store k i e =>
      if 0 ≤ i.eval st ∧ i.eval st < st.len k then .ok (st.store k (i.eval st).toNat (e.eval st)) else .ub
    | .seq s t => (exec Γ n st s).then fun st' => exec Γ n st' t
    | .ite a b s t => if a.eval st < b.eval st then exec Γ n st s else exec Γ n st t
    | .loop a b s =>
      if a.eval st < b.eval st then (exec Γ n st s).then fun st' => exec Γ n st' (.loop a b s) else .ok st
    | .call x f args =>
      match Γ f with
      | .code body ret _ _ =>
        (exec Γ n (st.entry args) body).then fun st' => .ok ({ st with mem := st'.mem }.set x (st'.v ret))
      | .lib impl _ _ => match impl (st.entry args) with
        | some r => .ok (st.set x r)
        | none => .ub
    | .invariant _ _ => .ok st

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
  /-- static-bounds.md:272: a store to an element an invariant names is proven to keep it. -/
  storeProved : Bool
  /-- closing-fact-gaps.md, R7: a loop's `_Invariant(cond);` is proven where it is written. -/
  invariantProved : Bool

def Rules.full : Rules := ⟨true, true, true, true, true, true, true, true⟩

abbrev Assn := St → Prop

/-- The checker: `Ok R P s Q` when `s`, started in a state with facts `P`, is accepted and ends with `Q`.
A branch adds its condition on the edge taken (static-bounds.md:31-33). `I k` bounds every element of `a_k`
(`_Invariant(... a[] ...)`); a call may store to any element, so it keeps no fact on `mem`. -/
inductive Ok (R : Rules) (Γ : Nat → Fn) (I : Nat → Int → Prop) : Assn → Stmt → Assn → Prop
  | skip : Ok R Γ I P .skip P
  | assign : Ok R Γ I (fun st => Q (st.set x (e.eval st))) (.assign x e) Q
  | assignKeeps : R.assignKills = false → Ok R Γ I P (.assign x e) P
  | assignExact : R.noWrap = false →
      Ok R Γ I (fun st => Q (st.set x (a.eval st + b.eval st))) (.assign x (.add a b)) Q
  | access : (∀ st, P st → 0 ≤ i.eval st ∧ i.eval st < st.len k) → Ok R Γ I P (.access k i) P
  | accessUnproved : R.accessProved = false → Ok R Γ I P (.access k i) P
  | load : (∀ st, P st → 0 ≤ i.eval st ∧ i.eval st < st.len k ∧ ∀ z, I k z → Q (st.set x z)) →
      Ok R Γ I P (.load x k i) Q
  | store : (∀ st, P st → 0 ≤ i.eval st ∧ i.eval st < st.len k ∧ I k (e.eval st) ∧
        Q (st.store k (i.eval st).toNat (e.eval st))) → Ok R Γ I P (.store k i e) Q
  | storeUnproved : R.storeProved = false → (∀ st, P st → 0 ≤ i.eval st ∧ i.eval st < st.len k ∧
        Q (st.store k (i.eval st).toNat (e.eval st))) → Ok R Γ I P (.store k i e) Q
  | seq : Ok R Γ I P s Q → Ok R Γ I Q t S → Ok R Γ I P (.seq s t) S
  | ite : Ok R Γ I (fun st => P st ∧ a.eval st < b.eval st) s Q →
      Ok R Γ I (fun st => P st ∧ ¬ a.eval st < b.eval st) t Q → Ok R Γ I P (.ite a b s t) Q
  | loop : Ok R Γ I (fun st => P st ∧ a.eval st < b.eval st) s P →
      Ok R Γ I P (.loop a b s) (fun st => P st ∧ ¬ a.eval st < b.eval st)
  | loopUnstable : R.loopStable = false → Ok R Γ I (fun st => P st ∧ a.eval st < b.eval st) s Q →
      Ok R Γ I P (.loop a b s) (fun st => P st ∧ ¬ a.eval st < b.eval st)
  | call : (∀ st, P st → (Γ f).pre (st.entry args)) →
      (∀ st r m, P st → (Γ f).post (st.entry args) r → Q ({ st with mem := m }.set x r)) →
      Ok R Γ I P (.call x f args) Q
  | callUnproved : R.callProvesPre = false →
      (∀ st r m, P st → (Γ f).post (st.entry args) r → Q ({ st with mem := m }.set x r)) →
      Ok R Γ I P (.call x f args) Q
  | invariant : (∀ st, P st → a.eval st < b.eval st) →
      Ok R Γ I P (.invariant a b) (fun st => P st ∧ a.eval st < b.eval st)
  | invariantUnproved : R.invariantProved = false →
      Ok R Γ I P (.invariant a b) (fun st => P st ∧ a.eval st < b.eval st)
  | conseq : (∀ st, P' st → P st) → Ok R Γ I P s Q → (∀ st, Q st → Q' st) → Ok R Γ I P' s Q'

/-- Every function is accepted: its body, started in an entry state `e` with `_Pre`, ends with `_Post`. -/
def Checked (R : Rules) (Γ : Nat → Fn) (I : Nat → Int → Prop) : Prop :=
  ∀ f body ret pre post, Γ f = .code body ret pre post → ∀ e, pre e →
    Ok R Γ I (fun st => st = e) body (fun st => R.bodyProvesPost = false ∨ post e (st.v ret))

/-- Every element of every array `a_k` satisfies `I k`. -/
def Inv (I : Nat → Int → Prop) (st : St) : Prop := ∀ k i, I k (st.mem k i)

/-- W1: every types file is true of its library: from `_Pre` it returns, without UB, a result with `_Post`. -/
def Described (Γ : Nat → Fn) : Prop :=
  ∀ f impl pre post, Γ f = .lib impl pre post → ∀ e, pre e → ∃ r, impl e = some r ∧ post e r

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

theorem Inv.store {I : Nat → Int → Prop} {st : St} {k i : Nat} {z : Int} (hI : Inv I st) (hz : I k z) :
    Inv I (st.store k i z) := fun k' i' => by
  unfold St.store upd; dsimp only
  split
  · subst_vars; dsimp only; split
    · exact hz
    · exact hI _ _
  · exact hI _ _

theorem sound_inv {Γ : Nat → Fn} {I : Nat → Int → Prop} (hΓ : Checked Rules.full Γ I) (hW : Described Γ) :
    ∀ (fuel : Nat) {P Q : Assn} {s : Stmt}, Ok Rules.full Γ I P s Q →
      ∀ (st : St), P st → Inv I st → Safe (fun st' => Q st' ∧ Inv I st') (exec Γ fuel st s) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _; trivial
  | succ n ihn =>
    intro P Q s h
    induction h with
    | skip => intro st hP hI; exact ⟨hP, hI⟩
    | assign => intro st hP hI; exact ⟨hP, hI⟩
    | assignKeeps h => exact absurd h (by decide)
    | assignExact h => exact absurd h (by decide)
    | access hb => intro st hP hI; simp only [exec, hb st hP, and_self, ↓reduceIte]; exact ⟨hP, hI⟩
    | accessUnproved h => exact absurd h (by decide)
    | load hb =>
      intro st hP hI
      obtain ⟨h0, h1, hQ⟩ := hb st hP
      simp only [exec, h0, h1, and_self, ↓reduceIte]
      exact ⟨hQ _ (hI _ _), hI⟩
    | store hb =>
      intro st hP hI
      obtain ⟨h0, h1, hz, hQ⟩ := hb st hP
      simp only [exec, h0, h1, and_self, ↓reduceIte]
      exact ⟨hQ, hI.store hz⟩
    | storeUnproved h => exact absurd h (by decide)
    | seq h1 h2 _ _ =>
      intro st hP hI; exact Safe.then (ihn h1 st hP hI) fun st' h' => ihn h2 st' h'.1 h'.2
    | ite h1 h2 _ _ =>
      intro st hP hI; simp only [exec]; split
      · exact ihn h1 st ⟨hP, by assumption⟩ hI
      · exact ihn h2 st ⟨hP, by assumption⟩ hI
    | loop hb _ =>
      intro st hP hI; simp only [exec]; split
      · exact Safe.then (ihn hb st ⟨hP, by assumption⟩ hI) fun st' h' => ihn (.loop hb) st' h'.1 h'.2
      · exact ⟨⟨hP, by assumption⟩, hI⟩
    | loopUnstable h => exact absurd h (by decide)
    | call hpre hpost =>
      intro st hP hI
      have hp := hpre st hP
      simp only [exec]
      split
      · rename_i body ret pre post hf
        rw [hf] at hp hpost
        exact Safe.then (ihn (hΓ _ body ret pre post hf _ hp) _ rfl hI) fun st' h' =>
          ⟨hpost st _ st'.mem hP (Or.resolve_left h'.1 (by decide)), h'.2⟩
      · rename_i impl pre post hf
        rw [hf] at hp hpost
        obtain ⟨r, hr, hpo⟩ := hW _ impl pre post hf _ hp
        simp only [hr]; exact ⟨hpost st r st.mem hP hpo, hI⟩
    | callUnproved h => exact absurd h (by decide)
    | invariant hc => intro st hP hI; exact ⟨⟨hP, hc st hP⟩, hI⟩
    | invariantUnproved h => exact absurd h (by decide)
    | conseq hP _ hQ ih => intro st h hI; exact Safe.mono (fun _ h' => ⟨hQ _ h'.1, h'.2⟩) (ih st (hP st h) hI)

theorem sound {Γ : Nat → Fn} {I : Nat → Int → Prop} (hΓ : Checked Rules.full Γ I) (hW : Described Γ) :
    ∀ (fuel : Nat) {P Q : Assn} {s : Stmt}, Ok Rules.full Γ I P s Q →
      ∀ (st : St), P st → Inv I st → Safe Q (exec Γ fuel st s) :=
  fun fuel _ _ _ h st hP hI => Safe.mono (fun _ h' => h'.1) (sound_inv hΓ hW fuel h st hP hI)

/-- An accepted program, started in a state its facts and `Inv` hold in, keeps `Inv` in every state it returns:
every store, in it or in a function it calls, is proven to keep `I`. -/
theorem preserves {Γ : Nat → Fn} {I : Nat → Int → Prop} (hΓ : Checked Rules.full Γ I) (hW : Described Γ)
    {P Q : Assn} {s : Stmt} (h : Ok Rules.full Γ I P s Q) (fuel : Nat) (st st' : St) (hP : P st) (hI : Inv I st)
    (hrun : exec Γ fuel st s = .ok st') : Inv I st' := by
  have := sound_inv hΓ hW fuel h st hP hI
  rw [hrun] at this; exact this.2

/-- R2 for bounds and contracts: an accepted program, started in a state its facts hold in, never reaches UB.
R3 and R4 hold by the form of `Ok.call` and `Checked`, not by this theorem. -/
theorem bounds_sound {Γ : Nat → Fn} {I : Nat → Int → Prop} (hΓ : Checked Rules.full Γ I) (hW : Described Γ)
    {P Q : Assn} {s : Stmt} (h : Ok Rules.full Γ I P s Q) (fuel : Nat) (st : St) (hP : P st) (hI : Inv I st) :
    (exec Γ fuel st s).isUB = false := by
  have := sound hΓ hW fuel h st hP hI
  revert this; cases exec Γ fuel st s <;> simp [Safe, Out.isUB]

/-- A program that reaches UB from a state its facts hold in has no derivation under the full rules. -/
theorem rejected {Γ : Nat → Fn} {I : Nat → Int → Prop} (hΓ : Checked Rules.full Γ I) (hW : Described Γ)
    {P Q : Assn} {s : Stmt} {fuel : Nat} {st : St} (hP : P st) (hI : Inv I st)
    (hub : (exec Γ fuel st s).isUB = true) : ¬ Ok Rules.full Γ I P s Q :=
  fun h => by rw [bounds_sound hΓ hW h fuel st hP hI] at hub; exact absurd hub (by decide)

theorem codeOnly_described {Γ : Nat → Fn} (h : ∀ f, ∃ body ret pre post, Γ f = .code body ret pre post) :
    Described Γ := fun f _ _ _ hf => by obtain ⟨_, _, _, _, h⟩ := h f; rw [h] at hf; cases hf

def noFns : Nat → Fn := fun _ => .code .skip 0 (fun _ => True) (fun _ _ => True)

def noBound : Nat → Int → Prop := fun _ _ => True

theorem noBound_inv (st : St) : Inv noBound st := fun _ _ => trivial

theorem noFns_checked {I : Nat → Int → Prop} : Checked Rules.full noFns I := fun _ _ _ _ _ hf _ _ => by
  cases hf; exact .conseq (fun _ h => h) .skip fun _ _ => Or.inr trivial

theorem noFns_described : Described noFns := codeOnly_described fun _ => ⟨_, _, _, _, rfl⟩

/-! ## Coherence: the rules accept a program that accesses an array -/

@[simp] theorem St.set_v (st : St) (x : Nat) (z : Int) (y : Nat) :
    (st.set x z).v y = if y = x then z else st.v y := rfl
@[simp] theorem St.set_len (st : St) (x : Nat) (z : Int) : (st.set x z).len = st.len := rfl

/-- `for (i = 0; i < n; i++) a[i];` with `n` the length of `a` (`int *__counted_by(n) a`). -/
def scan : Stmt :=
  .seq (.assign 0 (.lit 0))
    (.loop (.var 0) (.var 1) (.seq (.access 0 (.var 0)) (.assign 0 (.add (.var 0) (.lit 1)))))

def scanPre : Assn := fun st => st.v 1 = st.len 0 ∧ (st.len 0 : Int) < M

theorem scan_ok : Ok Rules.full noFns noBound scanPre scan (fun _ => True) := by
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

def scanStart : St := ⟨upd (fun _ => 0) 1 3, fun _ => 3, fun _ _ => 0⟩

theorem scanStart_pre : scanPre scanStart := by simp [scanPre, scanStart, upd, M]

theorem scan_runs : (match exec noFns 20 scanStart scan with | .ok _ => true | _ => false) = true := by decide

def pickRead : Stmt := .seq (.load 0 0 (.lit 0)) (.access 1 (.var 0))
/-- `order[0] = z; n = order[0]; comp[n];` with `int order[4] _Invariant(0 <= order[] && order[] < 4)` and
`int comp[4]`. -/
def pick (z : Int) : Stmt := .seq (.store 0 (.lit 0) (.lit z)) pickRead
def orderBound : Nat → Int → Prop := fun k z => k = 0 → 0 ≤ z ∧ z < 4
def pickPre : Assn := fun st => 1 ≤ st.len 0 ∧ st.len 1 = 4

theorem pickRead_ok (R : Rules) : Ok R noFns orderBound pickPre pickRead (fun _ => True) :=
  .seq (Q := fun st => 0 ≤ st.v 0 ∧ st.v 0 < st.len 1)
    (.load fun st ⟨h1, h2⟩ => ⟨by simp [Expr.eval], by simp only [Expr.eval]; omega, fun z hz => by
      have := hz rfl; simp only [St.set_v, St.set_len, ↓reduceIte]; omega⟩)
    (.conseq (fun _ h => h) (.access fun st h => by simp only [Expr.eval]; omega) fun _ _ => trivial)

theorem pick_ok : Ok Rules.full noFns orderBound pickPre (pick 3) (fun _ => True) :=
  .seq (.store fun st ⟨h1, h2⟩ => ⟨by simp [Expr.eval], by simp only [Expr.eval]; omega, fun _ => by simp [Expr.eval],
      ⟨h1, h2⟩⟩)
    (pickRead_ok _)

def pickStart : St := ⟨fun _ => 0, fun _ => 4, fun _ _ => 0⟩

theorem pickStart_pre : pickPre pickStart := ⟨by decide, rfl⟩

theorem pickStart_inv : Inv orderBound pickStart := fun _ _ _ => by simp [pickStart]

theorem pick_runs : (match exec noFns 10 pickStart (pick 3) with | .ok st => st.v 0 == 3 | _ => false) = true := by
  decide

/-! ## Each rule is needed: relaxed, it accepts a program that reaches UB -/

/-- `int a[1]; a[5];` -/
def unproved : Stmt := .access 0 (.lit 5)
def lenOne : St := ⟨fun _ => 0, fun _ => 1, fun _ _ => 0⟩

theorem need_accessProved :
    Ok { Rules.full with accessProved := false } noFns noBound (fun _ => True) unproved (fun _ => True) ∧
    (exec noFns 5 lenOne unproved).isUB = true ∧ ¬ Ok Rules.full noFns noBound (fun _ => True) unproved (fun _ => True) :=
  ⟨.accessUnproved rfl, by decide,
   rejected noFns_checked noFns_described (fuel := 5) (st := lenOne) trivial (noBound_inv _) (by decide)⟩

/-- `int a[1]; i = 0; i = 5; a[i];`, with `i = 0` kept across `i = 5`. -/
def stale : Stmt := .seq (.assign 0 (.lit 5)) (.access 0 (.var 0))
def zeroAndOne : Assn := fun st => st.v 0 = 0 ∧ st.len 0 = 1

theorem need_assignKills :
    Ok { Rules.full with assignKills := false } noFns noBound zeroAndOne stale zeroAndOne ∧
    (exec noFns 5 lenOne stale).isUB = true ∧ ¬ Ok Rules.full noFns noBound zeroAndOne stale zeroAndOne :=
  ⟨.seq (.assignKeeps rfl) (.access fun st h => by
      simp only [zeroAndOne] at h; simp only [Expr.eval, h.1, h.2]; decide),
   by decide, rejected noFns_checked noFns_described (fuel := 5) (st := lenOne) ⟨rfl, rfl⟩ (noBound_inv _) (by decide)⟩

/-- `int a[1]; i = 0; while (i < 3) { a[i]; i++; }`, with `i = 0` assumed at the head on every pass. -/
def unstable : Stmt :=
  .loop (.var 0) (.lit 3) (.seq (.access 0 (.var 0)) (.assign 0 (.add (.var 0) (.lit 1))))

theorem need_loopStable :
    Ok { Rules.full with loopStable := false } noFns noBound zeroAndOne unstable
      (fun st => zeroAndOne st ∧ ¬ (Expr.var 0).eval st < (Expr.lit 3).eval st) ∧
    (exec noFns 10 lenOne unstable).isUB = true ∧
    ¬ Ok Rules.full noFns noBound zeroAndOne unstable
      (fun st => zeroAndOne st ∧ ¬ (Expr.var 0).eval st < (Expr.lit 3).eval st) :=
  ⟨.loopUnstable rfl (.seq (.access fun st h => by
      simp only [zeroAndOne] at h; simp only [Expr.eval, h.1.1, h.1.2]; decide)
      (.conseq (fun _ _ => trivial) (Ok.assign (Q := fun _ => True)) fun _ _ => trivial)),
   by decide,
   rejected noFns_checked noFns_described (fuel := 10) (st := lenOne) ⟨rfl, rfl⟩ (noBound_inv _) (by decide)⟩

/-- `int a[4]; if (1 < i) { j = i + 1; if (j < 4) a[j]; }`, with `i + 1` taken as exact: at `i = M - 1`
it wraps to `-M`. -/
def signedWrap : Stmt :=
  .ite (.lit 1) (.var 0)
    (.seq (.assign 1 (.add (.var 0) (.lit 1))) (.ite (.var 1) (.lit 4) (.access 0 (.var 1)) .skip)) .skip
def lenFour : Assn := fun st => st.len 0 = 4
def atMax : St := ⟨upd (fun _ => 0) 0 (M - 1), fun _ => 4, fun _ _ => 0⟩

theorem need_noWrap :
    Ok { Rules.full with noWrap := false } noFns noBound lenFour signedWrap (fun _ => True) ∧
    (exec noFns 6 atMax signedWrap).isUB = true ∧ ¬ Ok Rules.full noFns noBound lenFour signedWrap (fun _ => True) := by
  refine ⟨?_, by decide,
    rejected noFns_checked noFns_described (fuel := 6) (st := atMax) rfl (noBound_inv _) (by decide)⟩
  refine .ite ?_ (.conseq (fun _ _ => trivial) .skip fun _ _ => trivial)
  refine .seq (Q := fun st => st.len 0 = 4 ∧ 3 ≤ st.v 1)
    (.conseq (fun st h => ?_) (.assignExact rfl) fun _ h => h) ?_
  · obtain ⟨h1, h2⟩ := h; simp only [Expr.eval] at h2; simp [Expr.eval, lenFour] at h1 ⊢
    exact ⟨h1, by omega⟩
  · refine .ite (.conseq (fun _ h => h) (.access fun st h => ?_) fun _ _ => trivial)
      (.conseq (fun _ _ => trivial) .skip fun _ _ => trivial)
    obtain ⟨⟨h1, h2⟩, h3⟩ := h; simp only [Expr.eval] at h3 ⊢; omega

theorem need_storeProved :
    Ok { Rules.full with storeProved := false } noFns orderBound pickPre (pick 4) (fun _ => True) ∧
    (exec noFns 10 pickStart (pick 4)).isUB = true ∧
    ¬ Ok Rules.full noFns orderBound pickPre (pick 4) (fun _ => True) :=
  ⟨.seq (.storeUnproved rfl fun st ⟨h1, h2⟩ =>
      ⟨by simp [Expr.eval], by simp only [Expr.eval]; omega, ⟨h1, h2⟩⟩)
    (pickRead_ok _), by decide,
   rejected noFns_checked noFns_described (fuel := 10) (st := pickStart) pickStart_pre pickStart_inv (by decide)⟩

def pickBad : St := ⟨fun _ => 0, fun _ => 4, fun _ _ => 7⟩

theorem need_inv :
    Ok Rules.full noFns orderBound pickPre pickRead (fun _ => True) ∧ pickPre pickBad ∧
    ¬ Inv orderBound pickBad ∧ (exec noFns 10 pickBad pickRead).isUB = true :=
  ⟨pickRead_ok _, ⟨by decide, rfl⟩, fun h => by have := h 0 0 rfl; simp [pickBad] at this, by decide⟩

/-- `int a[1]; _Invariant(i < 1); _Invariant(-1 < i); a[i];` with `i = 5`. -/
def assumed : Stmt := .seq (.invariant (.var 0) (.lit 1)) (.seq (.invariant (.lit (-1)) (.var 0)) (.access 0 (.var 0)))
def lenOneAtFive : St := ⟨upd (fun _ => 0) 0 5, fun _ => 1, fun _ _ => 0⟩

theorem need_invariantProved :
    Ok { Rules.full with invariantProved := false } noFns noBound (fun st => st.len 0 = 1) assumed (fun _ => True) ∧
    (exec noFns 5 lenOneAtFive assumed).isUB = true ∧
    ¬ Ok Rules.full noFns noBound (fun st => st.len 0 = 1) assumed (fun _ => True) :=
  ⟨.seq (.invariantUnproved rfl) (.seq (.invariantUnproved rfl)
      (.conseq (fun _ h => h) (.access fun st h => by
        obtain ⟨⟨h1, h2⟩, h3⟩ := h; simp only [Expr.eval] at h2 h3 ⊢; omega) fun _ _ => trivial)),
   by decide,
   rejected noFns_checked noFns_described (fuel := 5) (st := lenOneAtFive) rfl (noBound_inv _) (by decide)⟩

/-! ## Loop invariants: proven on each arrival, assumed after (R7) -/

/-- R7's cut, `while (a < b) { _Invariant(c < d); s }`: the invariant is proven on each arrival, from the
entry facts `E` and from the facts `B` at the end of a pass, each with the loop test; the body is checked from
the join `H` of the two with the test and the invariant added, and `H` alone need not imply the invariant. -/
theorem loop_cut {R : Rules} {Γ : Nat → Fn} {I : Nat → Int → Prop} {E B H : Assn} {a b c d : Expr} {s : Stmt}
    (hE : ∀ st, E st → H st) (hB : ∀ st, B st → H st)
    (pE : ∀ st, E st → a.eval st < b.eval st → c.eval st < d.eval st)
    (pB : ∀ st, B st → a.eval st < b.eval st → c.eval st < d.eval st)
    (hs : Ok R Γ I (fun st => (H st ∧ a.eval st < b.eval st) ∧ c.eval st < d.eval st) s B) :
    Ok R Γ I E (.loop a b (.seq (.invariant c d) s)) (fun st => H st ∧ ¬ a.eval st < b.eval st) := by
  refine .conseq (P := fun st => E st ∨ B st) (fun _ h => .inl h) (.loop ?_)
    fun st h => ⟨h.1.elim (hE st) (hB st), h.2⟩
  refine .seq (.invariant fun st h => ?_) (.conseq (fun st h => ?_) hs fun _ h => .inr h)
  · obtain ⟨h, hab⟩ := h
    exact h.elim (fun h => pE st h hab) (fun h => pB st h hab)
  · obtain ⟨⟨h, hab⟩, hcd⟩ := h
    exact ⟨⟨h.elim (hE st) (hB st), hab⟩, hcd⟩

/-! ## Contracts: a call proves `_Pre` and gets `_Post` -/

@[simp] theorem St.entry_v (st : St) (args : List Expr) (k : Nat) :
    (st.entry args).v k = (args.getD k (.lit 0)).eval st := rfl
@[simp] theorem St.entry_len (st : St) (args : List Expr) : (st.entry args).len = st.len := rfl

/-- `int last(int n) _Pre(1 <= n) _Post(0 <= return && return < n) { int r = n - 1; return r; }` -/
def last : Fn :=
  .code (.assign 1 (.sub (.var 0) (.lit 1))) 1 (fun e => 1 ≤ e.v 0 ∧ e.v 0 < M)
    (fun e r => 0 ≤ r ∧ r < e.v 0)

theorem last_checked {I : Nat → Int → Prop} : Checked Rules.full (fun _ => last) I := fun _ _ _ _ _ hf e hpre => by
  cases hf
  exact .conseq (fun st (h : st = e) => by
      subst h; simp only [Expr.eval, St.set_v, ↓reduceIte] at hpre ⊢
      simp only [wrap, M] at *; right; omega)
    .assign fun _ h => h

/-- `int a[n]; if (0 < n) { x = last(n); a[x]; }` -/
def lastCall : Stmt :=
  .ite (.lit 0) (.var 0) (.seq (.call 1 0 [.var 0]) (.access 0 (.var 1))) .skip
def lastPre : Assn := fun st => st.v 0 = st.len 0 ∧ (st.len 0 : Int) < M

theorem lastCall_ok : Ok Rules.full (fun _ => last) noBound lastPre lastCall (fun _ => True) := by
  refine .ite (.seq (Q := fun st => 0 ≤ st.v 1 ∧ st.v 1 < st.len 0) (.call ?_ ?_) ?_)
    (.conseq (fun _ _ => trivial) .skip fun _ _ => trivial)
  · intro st ⟨⟨h1, h2⟩, h3⟩; simp only [Expr.eval] at h3; simp [last, Fn.pre, Expr.eval]; omega
  · intro st r _ ⟨⟨h1, h2⟩, _⟩ hpost
    simp [last, Fn.post, Expr.eval] at hpost; simp; omega
  · exact .conseq (fun _ h => h) (.access fun st h => by simp only [Expr.eval]; omega) fun _ _ => trivial

def lastStart : St := ⟨upd (fun _ => 0) 0 3, fun _ => 3, fun _ _ => 0⟩

theorem lastStart_pre : lastPre lastStart := by simp [lastPre, lastStart, upd, M]

theorem lastCall_runs :
    (match exec (fun _ => last) 10 lastStart lastCall with | .ok st => st.v 1 == 2 | _ => false) = true := by
  decide

/-- `void at(int p) _Pre(0 <= p && p < 1) { a[p]; }` called as `at(5)`, with `int a[1]`. -/
def atFn : Fn := .code (.access 0 (.var 0)) 0 (fun e => 0 ≤ e.v 0 ∧ e.v 0 < e.len 0) (fun _ _ => True)
def callAt : Stmt := .call 1 0 [.lit 5]

theorem atFn_checked (R : Rules) {I : Nat → Int → Prop} : Checked R (fun _ => atFn) I := fun _ _ _ _ _ hf e hpre => by
  cases hf
  exact .conseq (fun st (h : st = e) => h) (.access fun st h => by subst h; exact hpre) fun _ _ => Or.inr trivial

theorem atFn_described : Described (fun _ => atFn) := codeOnly_described fun _ => ⟨_, _, _, _, rfl⟩

theorem need_callProvesPre :
    (Checked { Rules.full with callProvesPre := false } (fun _ => atFn) noBound ∧
      Ok { Rules.full with callProvesPre := false } (fun _ => atFn) noBound (fun _ => True) callAt (fun _ => True)) ∧
    (exec (fun _ => atFn) 5 lenOne callAt).isUB = true ∧
    ¬ Ok Rules.full (fun _ => atFn) noBound (fun _ => True) callAt (fun _ => True) :=
  ⟨⟨atFn_checked _, .callUnproved rfl fun _ _ _ _ _ => trivial⟩, by decide,
   rejected (atFn_checked _) atFn_described (fuel := 5) (st := lenOne) trivial (noBound_inv _) (by decide)⟩

/-- `int five(void) _Post(0 <= return && return < 1) { int r = 5; return r; }`, then `x = five(); a[x];`
with `int a[1]`. -/
def five : Fn := .code (.assign 0 (.lit 5)) 0 (fun _ => True) (fun _ r => 0 ≤ r ∧ r < 1)
def callFive : Stmt := .seq (.call 1 0 []) (.access 0 (.var 1))
def lenOneA : Assn := fun st => st.len 0 = 1

theorem need_bodyProvesPost :
    (Checked { Rules.full with bodyProvesPost := false } (fun _ => five) noBound ∧
      Ok { Rules.full with bodyProvesPost := false } (fun _ => five) noBound lenOneA callFive (fun _ => True)) ∧
    (exec (fun _ => five) 5 lenOne callFive).isUB = true ∧
    ¬ Checked Rules.full (fun _ => five) noBound := by
  refine ⟨⟨fun _ _ _ _ _ hf _ _ => by
      cases hf; exact .conseq (fun _ _ => trivial) (Ok.assign (Q := fun _ => True)) fun _ _ => Or.inl rfl,
    ?_⟩, by decide, fun h => ?_⟩
  · refine .seq (Q := fun st => 0 ≤ st.v 1 ∧ st.v 1 < st.len 0)
      (.call (fun _ _ => trivial) fun st r _ h hpost => ?_)
      (.conseq (fun _ h => h) (.access fun st h => by simp only [Expr.eval]; omega) fun _ _ => trivial)
    simp only [five, Fn.post] at hpost; simp only [lenOneA] at h; simp [h]; omega
  · have := sound h (codeOnly_described fun _ => ⟨_, _, _, _, rfl⟩) 2
      (h 0 _ _ _ _ rfl lenOne trivial) lenOne rfl (noBound_inv _)
    simp [exec, Safe, Expr.eval] at this
    exact absurd this (by decide)

/-! ## Libraries: a types file is assumed true (W1); with none, nothing is -/

/-- `poke()`, a library no types file describes, which writes out of bounds. -/
def undescribed : Fn := .lib (fun _ => none) (fun _ => False) (fun _ _ => True)
def callLib : Stmt := .call 1 0 []

theorem undescribed_described : Described (fun _ => undescribed) := fun _ _ _ _ hf _ hpre => by
  cases hf; exact hpre.elim

theorem undescribed_checked (R : Rules) {I : Nat → Int → Prop} : Checked R (fun _ => undescribed) I :=
  fun _ _ _ _ _ hf => by cases hf

theorem undescribed_rejected :
    Ok { Rules.full with callProvesPre := false } (fun _ => undescribed) noBound (fun _ => True) callLib
      (fun _ => True) ∧
    (exec (fun _ => undescribed) 2 lenOne callLib).isUB = true ∧
    ¬ Ok Rules.full (fun _ => undescribed) noBound (fun _ => True) callLib (fun _ => True) :=
  ⟨.callUnproved rfl fun _ _ _ _ _ => trivial, by decide,
   rejected (undescribed_checked _) undescribed_described (fuel := 2) (st := lenOne) trivial (noBound_inv _) (by decide)⟩

/-- `int last_index(void) _Pre(1 <= len(a)) _Post(0 <= return && return < len(a));` in a types file, called as
`x = last_index(); a[x];`. -/
def lastIndex : Fn :=
  .lib (fun e => some ((e.len 0 : Int) - 1)) (fun e => 1 ≤ e.len 0) (fun e r => 0 ≤ r ∧ r < e.len 0)
def lenPos : Assn := fun st => 1 ≤ st.len 0

theorem lastIndex_described : Described (fun _ => lastIndex) := fun _ _ _ _ hf e hpre => by
  cases hf; exact ⟨_, rfl, by omega, by omega⟩

theorem lastIndex_checked {I : Nat → Int → Prop} : Checked Rules.full (fun _ => lastIndex) I := fun _ _ _ _ _ hf => by
  cases hf

theorem callLastIndex_ok :
    Ok Rules.full (fun _ => lastIndex) noBound lenPos (.seq callLib (.access 0 (.var 1))) (fun _ => True) :=
  .seq (Q := fun st => 0 ≤ st.v 1 ∧ st.v 1 < st.len 0)
    (.call (fun st h => by simpa [lastIndex, Fn.pre, lenPos] using h) fun st r _ _ hpost => by
      simpa [lastIndex, Fn.post] using hpost)
    (.conseq (fun _ h => h) (.access fun st h => by simp only [Expr.eval]; omega) fun _ _ => trivial)

theorem lenPos_lastStart : lenPos lastStart := by simp [lenPos, lastStart]

theorem callLastIndex_runs :
    (match exec (fun _ => lastIndex) 3 lastStart (.seq callLib (.access 0 (.var 1))) with
      | .ok st => st.v 1 == 2 | _ => false) = true := by
  decide

/-- R13: a call to a library with no types file is accepted only where no state reaches it. -/
theorem undescribed_unreachable {Γ : Nat → Fn} {I : Nat → Int → Prop} {P Q : Assn} {s : Stmt}
    (h : Ok Rules.full Γ I P s Q) :
    ∀ x f args, s = .call x f args → ∀ impl post, Γ f = .lib impl (fun _ => False) post → ∀ st, ¬ P st := by
  induction h with
  | call hpre _ =>
    intro x f args hs impl post hf st hP
    cases hs; have := hpre st hP; rw [hf] at this; exact this
  | callUnproved h => exact absurd h (by decide)
  | conseq hP _ _ ih => intro x f args hs impl post hf st h; exact ih x f args hs impl post hf st (hP st h)
  | _ => intro _ _ _ hs; cases hs

#print axioms bounds_sound

end SafeC.Bounds
