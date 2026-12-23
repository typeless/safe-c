-- The `bounds` condition in use: the full rules accept a `check(bounds(q, n))` proven from the facts that `narrow`
-- and pointer arithmetic leave. `a` is `int a[8]` (global 0); `q = narrow(a, 4) + 1` has 3 cells left in its
-- bounds, so `check(bounds(q, 3))` is accepted and `check(bounds(q, 4))` fails at run time and is rejected.
import SafeC.BoundsCoreHoles

namespace SafeC.BoundsCore

/-- `int a[8]; int *q = narrow(a, 4) + 1; check(bounds(q, n));` -/
def boundsQ (n : Int) : Fn :=
  ⟨0, fun _ => 0, fun _ => 0, 0,
    [⟨[.global 0 0, .narrow 1 0 (.lit 4), .op 2 .add (.reg 1) (.lit 1), .check (.bounds (.reg 2) (.lit n))],
      .ret (.lit 0)⟩],
    fun _ => True, fun _ _ => True⟩

theorem boundsQ_premises (n : Int) :
    Described (oneFn (boundsQ n) 8) ∧ Layout (oneFn (boundsQ n) 8) ∧ NoRec (oneFn (boundsQ n) 8) fun _ => 0 :=
  oneFn_premises rfl (by simp [boundsQ])

theorem boundsQ_ok : FnOk Rules.full (oneFn (boundsQ 3) 8) (boundsQ 3) escNone (noPred 0) := by
  refine ⟨escNone_closed fun blk hb i hi r s => ?_, by decide, fun _ _ _ => trivial, fun args b blk hb => ?_⟩
  · simp [boundsQ] at hb; subst hb; simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp
  · rcases b with _ | b <;> simp [boundsQ] at hb; subst hb
    refine ⟨fun st => st.reg 2 = .ptr 1 0 4, ?_, Or.inr fun _ _ _ => trivial⟩
    refine .cons (B := fun st => st.reg 0 = .ptr 0 0 8)
      (.conseq (fun _ _ => by simp [Prog.globalPtr, oneFn]) .global fun _ h => h) ?_
    refine .cons (B := fun st => st.reg 1 = .ptr 0 0 4)
      (.narrow fun st h _ => .inl ⟨0, 0, 8, 4, h, rfl, by decide, by decide, by decide, by simp⟩) ?_
    refine .cons (B := fun st => st.reg 2 = .ptr 1 0 4)
      (.op fun st h _ => ⟨.ptr 1 0 4, by simp [Opd.eval, h, Op.apply], by simp⟩) ?_
    exact .cons (.check fun st h _ => by simp [Cond.eval, Opd.eval, h]) .nil

theorem boundsQ_checked : Checked Rules.full (oneFn (boundsQ 3) 8) (fun _ => escNone) noPred := by
  intro f fn hf
  simp only [oneFn, Callee.code.injEq] at hf; subst hf
  exact boundsQ_ok

/-- With `n = 3` the program reaches no UB and no failed `check`: `bounds_sound` applied to it. -/
theorem boundsQ_safe (ω : Nat → Int) (k : Nat) (st : St) (hclean : InitClean (oneFn (boundsQ 3) 8) st.mem []) :
    (run (oneFn (boundsQ 3) 8) ω k (boundsQ 3) 0 (st.entry [])).Safe ((boundsQ 3).post []) :=
  have hp := boundsQ_premises 3
  bounds_sound boundsQ_checked hp.1 hp.2.1 hp.2.2 ω k 0 (boundsQ 3) rfl [] st trivial hclean

/-- With `n = 3` the run returns. -/
theorem boundsQ_runs :
    (match run (oneFn (boundsQ 3) 8) ω0 2 (boundsQ 3) 0 (st0.entry []) with | .ret _ _ => true | _ => false) =
      true := by
  decide +kernel

/-- With `n = 4` the `check` fails, so no certificate and predicates are accepted. -/
theorem boundsQ_one_past_rejected : ∀ esc pred, ¬ Checked Rules.full (oneFn (boundsQ 4) 8) esc pred :=
  have hp := boundsQ_premises 4
  rejected hp.1 hp.2.1 hp.2.2 (ω := ω0) (n := 2) (f := 0) rfl (args := []) (st := st0) trivial
    (st0_clean _ (by simp)) (by decide +kernel)

end SafeC.BoundsCore
