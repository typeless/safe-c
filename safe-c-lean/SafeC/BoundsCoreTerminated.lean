-- The `terminated` condition in use: a string literal's global holds "abc" and its 0 (`a`, global 0, 4 cells),
-- the literal's `assume terminated` stands for that, and `check(terminated(q))` with `q = narrow(a, n)` is
-- accepted for `n = 4` and rejected for `n = 3`, whose window leaves the 0 out.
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

end SafeC.BoundsCore
