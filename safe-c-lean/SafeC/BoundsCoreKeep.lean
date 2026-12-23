-- The escape rule in use: the full rules accept a program that keeps a fact on a slot that does not escape
-- across a call that writes a slot that does. `x` (slot 0) holds an index into `int a[4]` (global 0); `y`
-- (slot 1) escapes to `poke`, a function with no body that writes through its argument. After the call the
-- program loads `x` and reads `a[x]`; `Agree` keeps `x`'s cell because the certificate does not mark slot 0
-- escaped.
import SafeC.BoundsCoreAlloc

namespace SafeC.BoundsCore

/-- `int a[4]; int x = 2; int y; poke(&y); a[x];` -/
def keepX : Fn :=
  ⟨100, fun s => s, fun _ => 1, 2,
    [⟨.slot 4 0 :: .store 4 (.lit 2) :: .slot 5 1 :: .call 6 1 [.reg 5] :: .load 0 4 :: index, .ret (.lit 0)⟩],
    fun _ => True, fun _ _ => True⟩

def keepXProg : Prog := withLib keepX pokeImpl (fun _ => 0) (fun _ => 4)

/-- Register 4 holds the address of `x` and register 5 that of `y`; `y` escapes. -/
def escK : Esc := ⟨fun r s => (r = 4 ∧ s = 0) ∨ (r = 5 ∧ s = 1), fun s => s = 1⟩

theorem keepX_premises : Described keepXProg ∧ Layout keepXProg ∧ NoRec keepXProg rank01 :=
  withLib_premises (fun args m => pokeImpl_described _ args m)
    (fun s s' y h h' => by obtain ⟨h0, h1, h2⟩ := h; obtain ⟨h0', h1', h2'⟩ := h'; simp [keepX] at *; omega)
    (fun s g y h hg => by simp [Fn.Cell, keepX, Prog.GCell, withLib] at h hg; omega)
    (fun blk hb r g args hi => by simp [keepX, index] at hb hi; subst hb; simp at hi; omega)

theorem keepX_ok : FnOk Rules.full keepXProg keepX escK (noPred 0) := by
  refine ⟨fun blk hb => ?_, by decide, fun _ _ _ => trivial, fun args b blk hb => ?_⟩
  · simp [keepX] at hb; subst hb
    refine ⟨fun i hi s => ?_, fun s => by simp [Opd.Derived]⟩
    simp [index] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [escK, Opd.Derived] <;> omega
  · rcases b with _ | b <;> simp [keepX] at hb; subst hb
    let K1 : Assn := fun st => st.reg 4 = .ptr 100 100 101
    let K2 : Assn := fun st => st.reg 4 = .ptr 100 100 101 ∧ st.mem 100 = .int 2
    refine ⟨fun _ => True, ?_, Or.inr fun _ _ _ => trivial⟩
    refine .cons (B := K1) (.conseq (fun st _ => show K1 _ by simp [K1, Fn.slotPtr, keepX]) (.slot (by decide))
      fun _ h => h) ?_
    refine .cons (B := K2) (.store fun st h _ => ⟨100, by simp [St.access, K1] at h ⊢; simp [h], ?_⟩) ?_
    · simp [K2, St.store, updI, Opd.eval]; exact h
    refine .cons (B := K2) (.conseq (fun st h => show K2 _ by simpa [K2] using h) (.slot (by decide))
      fun _ h => h) ?_
    refine .cons (B := K2) (.call (fun _ _ _ _ => trivial) fun st m t v h _ _ hag => ?_) ?_
    · have hm := hag (100 : Int) ⟨0, ⟨by decide, by decide, by decide⟩, Or.inr (by simp [escK])⟩
      simp [K2] at h ⊢; exact ⟨h.1, hm ▸ h.2⟩
    refine .cons (B := fun st => ∃ p, st.reg 0 = .int p ∧ 0 ≤ p ∧ p < 4)
      (.load fun st h _ => ⟨100, by simp [St.access, h.1], 2, by simp [h.2], by decide, by decide⟩) ?_
    exact index_ok (by simp [Prog.globalPtr, keepXProg, withLib])

theorem keepXProg_checked : Checked Rules.full keepXProg (fun _ => escK) noPred := by
  intro f fn hf
  by_cases hf0 : f = 0 <;> simp [keepXProg, withLib, hf0] at hf
  subst hf; exact keepX_ok

/-- The program, started with memory that holds pointers only into the globals, reaches no UB and no failed
`check`: `bounds_sound` applied to it. -/
theorem keepX_safe (ω : Nat → Int) (n : Nat) (st : St) (hclean : InitClean keepXProg st.mem []) :
    (run keepXProg ω n keepX 0 (st.entry [])).Safe (keepX.post []) :=
  bounds_sound keepXProg_checked keepX_premises.1 keepX_premises.2.1 keepX_premises.2.2 ω n 0 keepX rfl [] st
    trivial hclean

/-- The run returns. -/
theorem keepX_runs :
    (match run keepXProg ω0 2 keepX 0 (st0.entry []) with | .ret _ _ => true | _ => false) = true := by
  decide +kernel

end SafeC.BoundsCore
