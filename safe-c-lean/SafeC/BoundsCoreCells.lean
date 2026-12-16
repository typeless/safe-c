-- The prover's kept cells over the core (core-language.md, increment 2): the C++ prover holds, per block, an
-- interval for each cell of a slot that does not escape, keeps it across a store whose address the escape set
-- does not derive from that slot, reads a load of it as the held value, and joins two arms by the hull. Each rule
-- here is derived from `OkI` and `Edge` under `Fence`, so a prover that applies only these rules is an instance of
-- the checker `bounds_sound` covers. A pointer `havoc` has no rule: `step` gives every havoc an integer.
import SafeC.BoundsCoreSound

namespace SafeC.BoundsCore

/-- Cell `y` holds an integer in `[lo, hi]`. -/
def CellIn (y lo hi : Int) : Assn := fun st => ∃ z, st.mem y = .int z ∧ lo ≤ z ∧ z ≤ hi

/-- A store through register `a` writes no cell of slot `s` when the escape set does not derive `a` from `s` and
`s` is kept. -/
theorem store_misses_kept {fn : Fn} {e : Esc} {asked : Bool} {st : St} {s a : Nat} {x y : Int} {v : Val}
    (hF : Fence fn e asked st) (hc : fn.Cell s y) (hk : asked = false ∨ ¬ e.E s) (hD : ¬ e.D a s)
    (hx : st.access a = some x) : (st.store x v).mem y = st.mem y := by
  have hne : x ≠ y := fun h => (hF s y hc hk).2 a hD (h ▸ St.access_meets hx)
  simp [St.store, updI, Ne.symm hne]

/-- The store rule with a kept cell: the cell's fact survives the store. -/
theorem OkI.storeKeepsCell {R : Rules} {P : Prog} {fn : Fn} {e : Esc} {A Q : Assn} {s a : Nat} {v : Opd}
    {y lo hi : Int} (hc : fn.Cell s y) (hk : R.escapeAsked = false ∨ ¬ e.E s) (hD : ¬ e.D a s)
    (h : ∀ st, A st → Fence fn e R.escapeAsked st → ∃ x, st.access a = some x ∧ Q (st.store x (v.eval st))) :
    OkI R P fn e (fun st => A st ∧ CellIn y lo hi st) (.store a v) (fun st => Q st ∧ CellIn y lo hi st) :=
  .store fun st ⟨hA, z, hz, hlo, hhi⟩ hF => by
    obtain ⟨x, hx, hQ⟩ := h st hA hF
    exact ⟨x, hx, hQ, z, by rw [store_misses_kept hF hc hk hD hx]; exact hz, hlo, hhi⟩

/-- The store rule through the kept cell's own address: the cell holds the stored integer afterwards. -/
theorem OkI.storeSetsCell {R : Rules} {P : Prog} {fn : Fn} {e : Esc} {A Q : Assn} {a : Nat} {v : Opd}
    {y lo hi : Int}
    (h : ∀ st, A st → Fence fn e R.escapeAsked st → st.access a = some y ∧
      (∃ z, v.eval st = .int z ∧ lo ≤ z ∧ z ≤ hi) ∧ Q (st.store y (v.eval st))) :
    OkI R P fn e A (.store a v) (fun st => Q st ∧ CellIn y lo hi st) :=
  .store fun st hA hF => by
    obtain ⟨hx, ⟨z, hz, hlo, hhi⟩, hQ⟩ := h st hA hF
    exact ⟨y, hx, hQ, z, by simp [St.store, updI, hz], hlo, hhi⟩

/-- The store rule through another cell of the same slot: a cell the store does not write keeps its fact. -/
theorem OkI.storeKeepsOtherCell {R : Rules} {P : Prog} {fn : Fn} {e : Esc} {A Q : Assn} {a : Nat} {v : Opd}
    {y lo hi : Int}
    (h : ∀ st, A st → Fence fn e R.escapeAsked st → ∃ x, st.access a = some x ∧ x ≠ y ∧ Q (st.store x (v.eval st))) :
    OkI R P fn e (fun st => A st ∧ CellIn y lo hi st) (.store a v) (fun st => Q st ∧ CellIn y lo hi st) :=
  .store fun st ⟨hA, z, hz, hlo, hhi⟩ hF => by
    obtain ⟨x, hx, hne, hQ⟩ := h st hA hF
    exact ⟨x, hx, hQ, z, by simp [St.store, updI, Ne.symm hne, hz], hlo, hhi⟩

/-- The load rule from a kept cell: the loaded register holds an integer in the cell's interval. -/
theorem OkI.loadReadsCell {R : Rules} {P : Prog} {fn : Fn} {e : Esc} {A : Assn} {r a : Nat} {y lo hi : Int}
    (hx : ∀ st, A st → st.access a = some y) :
    OkI R P fn e (fun st => A st ∧ CellIn y lo hi st) (.load r a)
      (fun st => ∃ z, st.reg r = .int z ∧ lo ≤ z ∧ z ≤ hi) :=
  .load fun st ⟨hA, z, hz, hlo, hhi⟩ _ => ⟨y, hx st hA, z, by simp [St.set, upd, hz], hlo, hhi⟩

/-- The join: an arm's interval implies the hull of both arms'. -/
theorem CellIn.hullLeft {y lo₁ hi₁ lo₂ hi₂ : Int} {st : St} (h : CellIn y lo₁ hi₁ st) :
    CellIn y (min lo₁ lo₂) (max hi₁ hi₂) st := by
  obtain ⟨z, hz, hlo, hhi⟩ := h
  exact ⟨z, hz, by omega, by omega⟩

theorem CellIn.hullRight {y lo₁ hi₁ lo₂ hi₂ : Int} {st : St} (h : CellIn y lo₂ hi₂ st) :
    CellIn y (min lo₁ lo₂) (max hi₁ hi₂) st := by
  obtain ⟨z, hz, hlo, hhi⟩ := h
  exact ⟨z, hz, by omega, by omega⟩

/-- Each arm's edge into a join block whose predicate is the hull is accepted. -/
theorem Edge.hull {R : Rules} {fn : Fn} {e : Esc} {pred : Nat → Assn} {b j : Nat} {A : Assn}
    {y lo₁ hi₁ lo₂ hi₂ : Int} (hj : j < fn.blocks.length)
    (hp : ∀ st, CellIn y (min lo₁ lo₂) (max hi₁ hi₂) st → pred j st)
    (harm : (∀ st, A st → CellIn y lo₁ hi₁ st) ∨ ∀ st, A st → CellIn y lo₂ hi₂ st) :
    Edge R fn e pred b j A :=
  .inr ⟨hj, fun st hA _ => hp st (harm.elim (fun h => (h st hA).hullLeft) fun h => (h st hA).hullRight)⟩

/-- The back-edge drop: an edge whose target keeps no fact on the cell is accepted from any arm. -/
theorem Edge.drop {R : Rules} {fn : Fn} {e : Esc} {pred : Nat → Assn} {b j : Nat} {A A' : Assn}
    (hj : j < fn.blocks.length) (hw : ∀ st, A st → A' st) (hp : ∀ st, A' st → pred j st) :
    Edge R fn e pred b j A :=
  .inr ⟨hj, fun st hA _ => hp st (hw st hA)⟩

end SafeC.BoundsCore
