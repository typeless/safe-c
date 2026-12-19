-- The `terminated` condition in use: a string literal's global holds "abc" and its 0 (`a`, global 0, 4 cells),
-- the literal's `assume terminated` stands for that, and `check(terminated(q))` with `q = narrow(a, n)` is
-- accepted for `n = 4` and rejected for `n = 3`, whose window leaves the 0 out. And snprintf's
-- `terminatedOrNeg`: a check of its buffer is accepted behind a test that the result is at least 0, and
-- rejected without one. And design 21's stored 0: a check of the buffer is accepted after a store of 0 into it,
-- and rejected after a store of 1 over cells that hold no 0.
import SafeC.BoundsCoreCheck

namespace SafeC.BoundsCore

/-- `a = "abc"; assume terminated(a); q = narrow(a, n); check(terminated(q));` -/
def literalQ (n : Int) : Fn :=
  ⟨0, fun _ => 0, fun _ => 0, 0,
    [⟨[.global 0 0, .assume (.terminated (.reg 0)), .narrow 1 0 (.lit n), .check (.terminated (.reg 1))],
      .ret (.lit 0)⟩],
    fun _ => True, fun _ _ => True⟩

/-- The literal's cells: `'a'`, `'b'`, `'c'` and the 0. -/
def abc : St := ⟨fun _ => .int 0, fun k => if k = 3 then .int 0 else .int 1, 0⟩

theorem literalQ_premises (n : Int) :
    Described (oneFn (literalQ n) 4) ∧ Layout (oneFn (literalQ n) 4) ∧ NoRec (oneFn (literalQ n) 4) fun _ => 0 :=
  oneFn_premises rfl (by simp [literalQ])

theorem literalQ_ok : FnOk Rules.full (oneFn (literalQ 4) 4) (literalQ 4) escNone (noPred 0) := by
  refine ⟨escNone_closed fun blk hb i hi r s => ?_, by decide, fun _ _ _ => trivial, fun args b blk hb => ?_⟩
  · simp [literalQ] at hb; subst hb; simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp
  · rcases b with _ | b <;> simp [literalQ] at hb; subst hb
    refine ⟨fun st => st.reg 1 = .ptr 0 0 4 ∧ (Cond.terminated (.reg 1)).eval st = true, ?_, Or.inr fun _ _ _ => trivial⟩
    refine .cons (B := fun st => st.reg 0 = .ptr 0 0 4)
      (.conseq (fun _ _ => by simp [Prog.globalPtr, oneFn]) .global fun _ h => h) ?_
    refine .cons (B := fun st => st.reg 0 = .ptr 0 0 4 ∧ (Cond.terminated (.reg 0)).eval st = true) .assume ?_
    refine .cons (B := fun st => st.reg 1 = .ptr 0 0 4 ∧ (Cond.terminated (.reg 1)).eval st = true)
      (.narrow fun st h _ => .inl ⟨0, 0, 4, 4, h.1, rfl, by decide, by decide, by decide,
        by simp [St.set, upd],
        Cond.terminated_mono (p := .reg 0) (q := .reg 1) (x := 0) (lo := 0) (hi := 4) (lo' := 0) (hi' := 4) (by simp [Opd.eval, St.set, upd, h.1])
          (by simp [Opd.eval, St.set, upd]) (Int.le_refl 0) (Int.le_refl 4)
          (by have h2 := h.2; simp only [Cond.eval, Opd.eval, h.1] at h2
              simpa [Cond.eval, Opd.eval, St.set, upd, h.1] using h2)⟩) ?_
    exact .cons (.check fun st h _ => h.2) .nil

/-- With `n = 3` the `check` fails, so no certificate and predicates are accepted. -/
theorem literalQ_short_rejected : ∀ esc pred, ¬ Checked Rules.full (oneFn (literalQ 3) 4) esc pred :=
  have hp := literalQ_premises 3
  rejected hp.1 hp.2.1 hp.2.2 (ω := ω0) (n := 2) (f := 0) rfl (args := []) (st := abc) trivial
    ⟨fun x _ hm => by simp only [abc] at hm; split at hm <;> exact (hm : False).elim,
     fun _ hv => by simp at hv⟩ (by decide +kernel)

/-- `a = buf; r = snprintf(...); assume terminatedOrNeg(a, r);`, then with `guarded` `if (0 <= r) check(terminated(a));`,
without it `check(terminated(a));`: the result stands for a `havoc`. -/
def snprintfQ (guarded : Bool) : Fn :=
  ⟨0, fun _ => 0, fun _ => 0, 0,
    [⟨[.global 0 0, .havoc 1, .assume (.terminatedOrNeg (.reg 0) (.reg 1))],
      if guarded then .condBr (.le (.lit 0) (.reg 1)) 1 2 else .br 1⟩,
     ⟨[.check (.terminated (.reg 0))], .ret (.lit 0)⟩,
     ⟨[], .ret (.lit 0)⟩],
    fun _ => True, fun _ _ => True⟩

/-- The buffer's cells hold no 0: only a negative result lets the `assume` hold. -/
def ones : St := ⟨fun _ => .int 0, fun _ => .int 1, 0⟩

/-- Block 1 runs only where the buffer is terminated. -/
def snprintfPred : List Val → Nat → Assn := fun _ b st =>
  b = 1 → st.reg 0 = .ptr 0 0 4 ∧ (Cond.terminated (.reg 0)).eval st = true

theorem snprintfQ_premises (g : Bool) :
    Described (oneFn (snprintfQ g) 4) ∧ Layout (oneFn (snprintfQ g) 4) ∧ NoRec (oneFn (snprintfQ g) 4) fun _ => 0 :=
  oneFn_premises rfl (by cases g <;> simp [snprintfQ])

theorem snprintfQ_ok : FnOk Rules.full (oneFn (snprintfQ true) 4) (snprintfQ true) escNone snprintfPred := by
  refine ⟨escNone_closed fun blk hb i hi r s => ?_, by decide, fun _ _ _ h => by simp at h, fun args b blk hb => ?_⟩
  · simp [snprintfQ] at hb
    rcases hb with rfl | rfl | rfl <;> simp at hi <;> (try rcases hi with rfl | rfl | rfl) <;> simp_all
  · rcases b with _ | _ | _ | b <;> simp [snprintfQ] at hb <;> subst hb
    · refine ⟨fun st => st.reg 0 = .ptr 0 0 4 ∧ (Cond.terminatedOrNeg (.reg 0) (.reg 1)).eval st = true, ?_, ?_⟩
      · refine .cons (B := fun st => st.reg 0 = .ptr 0 0 4)
          (.conseq (fun _ _ => by simp [Prog.globalPtr, oneFn]) .global fun _ h => h) ?_
        refine .cons (B := fun st => st.reg 0 = .ptr 0 0 4)
          (.conseq (fun st h z => by simp [St.set, upd, h]) .havoc fun _ h => h) ?_
        exact .cons (.conseq (fun _ h => h) .assume fun _ h => h) .nil
      · refine ⟨Or.inr ⟨by decide, fun st h _ _ => ⟨h.1.1, ?_⟩⟩, Or.inr ⟨by decide, fun _ _ _ h => by simp at h⟩⟩
        exact Cond.terminatedOrNeg_nonneg h.1.2 h.2
    · exact ⟨_, .cons (.check fun st h _ => (h rfl).2) .nil, Or.inr fun _ _ _ => trivial⟩
    · exact ⟨_, .nil, Or.inr fun _ _ _ => trivial⟩

/-- Without the test of the result, a result of -1 over cells that hold no 0 meets the `assume` and fails the
`check`, so no certificate and predicates are accepted. -/
theorem snprintfQ_unguarded_rejected : ∀ esc pred, ¬ Checked Rules.full (oneFn (snprintfQ false) 4) esc pred :=
  have hp := snprintfQ_premises false
  rejected hp.1 hp.2.1 hp.2.2 (ω := fun _ => -1) (n := 3) (f := 0) rfl (args := []) (st := ones) trivial
    ⟨fun _ _ hm => (hm : False).elim, fun _ hv => by simp at hv⟩ (by decide +kernel)

/-- `a = buf; *a = v; check(terminated(a));` -/
def storedQ (v : Int) : Fn :=
  ⟨0, fun _ => 0, fun _ => 0, 0,
    [⟨[.global 0 0, .store 0 (.lit v), .check (.terminated (.reg 0))], .ret (.lit 0)⟩],
    fun _ => True, fun _ _ => True⟩

theorem storedQ_premises (v : Int) :
    Described (oneFn (storedQ v) 4) ∧ Layout (oneFn (storedQ v) 4) ∧ NoRec (oneFn (storedQ v) 4) fun _ => 0 :=
  oneFn_premises rfl (by simp [storedQ])

theorem storedQ_ok : FnOk Rules.full (oneFn (storedQ 0) 4) (storedQ 0) escNone (noPred 0) := by
  refine ⟨escNone_closed fun blk hb i hi r s => ?_, by decide, fun _ _ _ => trivial, fun args b blk hb => ?_⟩
  · simp [storedQ] at hb; subst hb; simp at hi; rcases hi with rfl | rfl | rfl <;> simp
  · rcases b with _ | b <;> simp [storedQ] at hb; subst hb
    refine ⟨fun st => st.reg 0 = .ptr 0 0 4 ∧ (Cond.terminated (.reg 0)).eval st = true, ?_, Or.inr fun _ _ _ => trivial⟩
    refine .cons (B := fun st => st.reg 0 = .ptr 0 0 4)
      (.conseq (fun _ _ => by simp [Prog.globalPtr, oneFn]) .global fun _ h => h) ?_
    refine .cons (B := fun st => st.reg 0 = .ptr 0 0 4 ∧ (Cond.terminated (.reg 0)).eval st = true)
      (.store fun st h _ => ⟨0, by simp [St.access, h], ?_⟩) ?_
    · have hp : (Opd.reg 0).eval (st.store 0 ((Opd.lit 0).eval st)) = .ptr 0 0 4 := by
        simp [Opd.eval, St.store, h]
      refine ⟨by simpa [Opd.eval] using hp, ?_⟩
      exact Cond.terminatedOrNeg_nonneg (r := .lit 0)
        (Cond.terminatedOrNeg_store_zero (y := 0) (by simpa [Opd.eval] using hp) (by decide) (by decide) (by decide))
        (by simp [Cond.eval, Opd.eval, Val.toInt])
    · exact .cons (.check fun st h _ => h.2) .nil

/-- A store of 1 over cells that hold no 0 leaves none, so the `check` fails. -/
theorem storedQ_one_rejected : ∀ esc pred, ¬ Checked Rules.full (oneFn (storedQ 1) 4) esc pred :=
  have hp := storedQ_premises 1
  rejected hp.1 hp.2.1 hp.2.2 (ω := ω0) (n := 2) (f := 0) rfl (args := []) (st := ones) trivial
    ⟨fun _ _ hm => (hm : False).elim, fun _ hv => by simp at hv⟩ (by decide +kernel)

end SafeC.BoundsCore
