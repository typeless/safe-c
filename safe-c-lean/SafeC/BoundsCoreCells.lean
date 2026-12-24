-- The prover's kept cells over the core (core-language.md): the C++ prover holds, per block, a fact
-- for each cell of a slot that does not escape (an integer's interval, or a pointer's value), keeps it across a
-- store whose address the escape set does not derive from that slot, reads a load of it as the held value, and
-- joins two arms by the hull. Each rule here is derived from `OkI` and `Edge` under `Fence`; that the C++ prover
-- applies only these rules is argued by hand. A pointer `havoc` has no rule: `step` gives every havoc an integer.
import SafeC.BoundsCoreSound

namespace SafeC.BoundsCore

/-- Cell `y` holds a value with property `q`: an integer in an interval, or a pointer with known bounds. -/
def CellHolds (y : Int) (q : Val → Prop) : Assn := fun st => q (st.mem y)

/-- An integer in `[lo, hi]`. -/
def IntIn (lo hi : Int) (v : Val) : Prop := ∃ z, v = .int z ∧ lo ≤ z ∧ z ≤ hi

/-- Cell `y` holds an integer in `[lo, hi]`. -/
abbrev CellIn (y lo hi : Int) : Assn := CellHolds y (IntIn lo hi)

/-- A store through register `a` writes no cell of slot `s` when the escape set does not derive `a` from `s` and
`s` is kept. -/
theorem store_misses_kept {fn : Fn} {e : Esc} {asked : Bool} {st : St} {s a : Nat} {x y : Int} {v : Val}
    (hF : Fence fn e asked st) (hc : fn.Cell s y) (hk : asked = false ∨ ¬ e.E s) (hD : ¬ e.D a s)
    (hx : st.access a = some x) : (st.store x v).mem y = st.mem y := by
  have hne : x ≠ y := fun h => (hF s y hc hk).2 a hD (h ▸ St.access_meets hx)
  simp [St.store, updI, Ne.symm hne]

/-- A store to a cell of a kept slot `s` writes no cell reached through a register the escape set does not
derive from `s`: a field place whose base is derived from no slot keeps its value across a slot store. -/
theorem slot_store_misses_field {fn : Fn} {e : Esc} {asked : Bool} {st : St} {s b : Nat} {x y : Int} {v : Val}
    (hF : Fence fn e asked st) (hc : fn.Cell s x) (hk : asked = false ∨ ¬ e.E s) (hD : ¬ e.D b s)
    (hy : st.access b = some y) : (st.store x v).mem y = st.mem y := by
  have hne : x ≠ y := fun h => (hF s x hc hk).2 b hD (h ▸ St.access_meets hy)
  simp [St.store, updI, Ne.symm hne]

/-- The store rule with a kept cell: the cell's fact survives the store. -/
theorem OkI.storeKeepsCell {R : Rules} {P : Prog} {fn : Fn} {e : Esc} {A Q : Assn} {s a : Nat} {v : Opd}
    {y : Int} {q : Val → Prop} (hc : fn.Cell s y) (hk : R.escapeAsked = false ∨ ¬ e.E s) (hD : ¬ e.D a s)
    (h : ∀ st, A st → Fence fn e R.escapeAsked st → ∃ x, st.access a = some x ∧ Q (st.store x (v.eval st))) :
    OkI R P fn e (fun st => A st ∧ CellHolds y q st) (.store a v) (fun st => Q st ∧ CellHolds y q st) :=
  .store fun st ⟨hA, hq⟩ hF => by
    obtain ⟨x, hx, hQ⟩ := h st hA hF
    exact ⟨x, hx, hQ, by simp only [CellHolds]; rw [store_misses_kept hF hc hk hD hx]; exact hq⟩

/-- The store rule through the kept cell's own address: the cell holds the stored value afterwards. -/
theorem OkI.storeSetsCell {R : Rules} {P : Prog} {fn : Fn} {e : Esc} {A Q : Assn} {a : Nat} {v : Opd}
    {y : Int} {q : Val → Prop}
    (h : ∀ st, A st → Fence fn e R.escapeAsked st → st.access a = some y ∧ q (v.eval st) ∧
      Q (st.store y (v.eval st))) :
    OkI R P fn e A (.store a v) (fun st => Q st ∧ CellHolds y q st) :=
  .store fun st hA hF => by
    obtain ⟨hx, hq, hQ⟩ := h st hA hF
    exact ⟨y, hx, hQ, by simp [CellHolds, St.store, updI]; exact hq⟩

/-- The store rule through another cell of the same slot: a cell the store does not write keeps its fact. -/
theorem OkI.storeKeepsOtherCell {R : Rules} {P : Prog} {fn : Fn} {e : Esc} {A Q : Assn} {a : Nat} {v : Opd}
    {y : Int} {q : Val → Prop}
    (h : ∀ st, A st → Fence fn e R.escapeAsked st → ∃ x, st.access a = some x ∧ x ≠ y ∧ Q (st.store x (v.eval st))) :
    OkI R P fn e (fun st => A st ∧ CellHolds y q st) (.store a v) (fun st => Q st ∧ CellHolds y q st) :=
  .store fun st ⟨hA, hq⟩ hF => by
    obtain ⟨x, hx, hne, hQ⟩ := h st hA hF
    exact ⟨x, hx, hQ, by simp [CellHolds, St.store, updI, Ne.symm hne]; exact hq⟩

/-- The load rule from a kept cell: the loaded register holds a value with the cell's property. -/
theorem OkI.loadReadsCell {R : Rules} {P : Prog} {fn : Fn} {e : Esc} {A : Assn} {r a : Nat} {y : Int}
    {q : Val → Prop} (hx : ∀ st, A st → st.access a = some y) :
    OkI R P fn e (fun st => A st ∧ CellHolds y q st) (.load r a) (fun st => q (st.reg r)) :=
  .load fun st ⟨hA, hq⟩ _ => ⟨y, hx st hA, by simp [St.set, upd]; exact hq⟩

/-- A place holds register `r`'s value: memory at `y` equals `r`. -/
def FieldHolds (y : Int) (r : Nat) : Assn := fun st => st.mem y = st.reg r

/-- The load rule that records any place, a slot's or one a pointer reaches: after `r := load a`, the cell `a` reached holds `r`'s value. -/
theorem OkI.loadRecordsField {R : Rules} {P : Prog} {fn : Fn} {e : Esc} {A Q : Assn} {r a : Nat} {y : Int}
    (h : ∀ st, A st → Fence fn e R.escapeAsked st → st.access a = some y ∧ Q (st.set r (st.mem y))) :
    OkI R P fn e A (.load r a) (fun st => Q st ∧ FieldHolds y r st) :=
  .load fun st hA hF => by
    obtain ⟨hx, hQ⟩ := h st hA hF
    exact ⟨y, hx, hQ, by simp [FieldHolds, St.set, upd]⟩

/-- The store rule with a field place: a store to a cell of a kept slot `s`, through a register the escape set
derives from `s`, keeps a field place reached through a register it does not derive from `s`. -/
theorem OkI.storeKeepsField {R : Rules} {P : Prog} {fn : Fn} {e : Esc} {A Q : Assn} {s a b r : Nat} {v : Opd}
    {y : Int} (hk : R.escapeAsked = false ∨ ¬ e.E s) (hD : ¬ e.D b s)
    (h : ∀ st, A st → Fence fn e R.escapeAsked st → ∃ x, fn.Cell s x ∧ st.access a = some x ∧
      st.access b = some y ∧ Q (st.store x (v.eval st))) :
    OkI R P fn e (fun st => A st ∧ FieldHolds y r st) (.store a v) (fun st => Q st ∧ FieldHolds y r st) :=
  .store fun st ⟨hA, hy⟩ hF => by
    obtain ⟨x, hc, hx, hb, hQ⟩ := h st hA hF
    refine ⟨x, hx, hQ, ?_⟩
    simp only [FieldHolds] at hy ⊢
    rw [slot_store_misses_field hF hc hk hD hb]
    exact hy

/-- The store rule with a field place that holds a property: a store to a cell of a kept slot `s`, through a
register the escape set derives from `s`, keeps the property of a cell reached through a register it does not
derive from `s` (a field place that holds a constant). -/
theorem OkI.storeKeepsFieldCell {R : Rules} {P : Prog} {fn : Fn} {e : Esc} {A Q : Assn} {s a b : Nat} {v : Opd}
    {y : Int} {q : Val → Prop} (hk : R.escapeAsked = false ∨ ¬ e.E s) (hD : ¬ e.D b s)
    (h : ∀ st, A st → Fence fn e R.escapeAsked st → ∃ x, fn.Cell s x ∧ st.access a = some x ∧
      st.access b = some y ∧ Q (st.store x (v.eval st))) :
    OkI R P fn e (fun st => A st ∧ CellHolds y q st) (.store a v) (fun st => Q st ∧ CellHolds y q st) :=
  .store fun st ⟨hA, hq⟩ hF => by
    obtain ⟨x, hc, hx, hb, hQ⟩ := h st hA hF
    refine ⟨x, hx, hQ, ?_⟩
    simp only [CellHolds] at hq ⊢
    rw [slot_store_misses_field hF hc hk hD hb]
    exact hq

/-- The load rule from a field place: a second load of the place reads the value the first load recorded. -/
theorem OkI.loadReadsField {R : Rules} {P : Prog} {fn : Fn} {e : Esc} {A : Assn} {r r' a : Nat} {y : Int}
    (hx : ∀ st, A st → st.access a = some y) :
    OkI R P fn e (fun st => A st ∧ FieldHolds y r st) (.load r' a) (fun st => st.reg r' = st.reg r) :=
  .load fun st ⟨hA, hy⟩ _ => ⟨y, hx st hA, by simp [St.set, upd]; exact fun _ => hy⟩

/-- The store rule through a field place's own address: the place holds the stored register afterwards. -/
theorem OkI.storeSetsField {R : Rules} {P : Prog} {fn : Fn} {e : Esc} {A Q : Assn} {a r : Nat} {y : Int}
    (h : ∀ st, A st → Fence fn e R.escapeAsked st → st.access a = some y ∧ Q (st.store y (st.reg r))) :
    OkI R P fn e A (.store a (.reg r)) (fun st => Q st ∧ FieldHolds y r st) :=
  .store fun st hA hF => by
    obtain ⟨hx, hQ⟩ := h st hA hF
    exact ⟨y, hx, hQ, by simp [FieldHolds, St.store, updI, Opd.eval]⟩

/-- The store rule through another address: a field place the store does not write keeps its register. -/
theorem OkI.storeKeepsOtherField {R : Rules} {P : Prog} {fn : Fn} {e : Esc} {A Q : Assn} {a r : Nat} {v : Opd}
    {y : Int}
    (h : ∀ st, A st → Fence fn e R.escapeAsked st → ∃ x, st.access a = some x ∧ x ≠ y ∧ Q (st.store x (v.eval st))) :
    OkI R P fn e (fun st => A st ∧ FieldHolds y r st) (.store a v) (fun st => Q st ∧ FieldHolds y r st) :=
  .store fun st ⟨hA, hy⟩ hF => by
    obtain ⟨x, hx, hne, hQ⟩ := h st hA hF
    refine ⟨x, hx, hQ, ?_⟩
    simp only [FieldHolds] at hy ⊢
    simp [St.store, updI, Ne.symm hne]
    exact hy

/-- A string's length reads only cells inside its bounds: memory that agrees there gives the same length. -/
theorem strLen_frame {m m' : Int → Val} {x lo hi : Int} (h : ∀ y, lo ≤ y → y < hi → m y = m' y) :
    strLen m x lo hi = strLen m' x lo hi := by
  have hp : ∀ i ∈ List.range (hi - x).toNat,
      (decide (lo ≤ x + (i : Int)) && decide (m (x + i) = .int 0)) =
        (decide (lo ≤ x + (i : Int)) && decide (m' (x + i) = .int 0)) := by
    intro i hi'
    have hlt : x + (i : Int) < hi := by
      have := List.mem_range.mp hi'; omega
    by_cases hl : lo ≤ x + (i : Int)
    · rw [h _ hl hlt]
    · simp [hl]
  have hfind : ∀ l : List Nat, (∀ i ∈ l,
      (decide (lo ≤ x + (i : Int)) && decide (m (x + i) = .int 0)) =
        (decide (lo ≤ x + (i : Int)) && decide (m' (x + i) = .int 0))) →
      l.find? (fun i : Nat => decide (lo ≤ x + i) && decide (m (x + i) = .int 0)) =
        l.find? (fun i : Nat => decide (lo ≤ x + i) && decide (m' (x + i) = .int 0)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons i l ih =>
      intro hl
      simp only [List.find?_cons, hl i (List.mem_cons_self ..),
        ih fun j hj => hl j (List.mem_cons_of_mem _ hj)]
  unfold strLen
  rw [hfind _ hp]

/-- A `bounds p n` that holds makes `p` a pointer: a `check bounds(p, 0)` proven from the facts before `length p`
gives `OkI.length` its premise from the same facts, since a `check` keeps them. -/
theorem Cond.bounds_reg_ptr {st : St} {p : Nat} {n : Opd} (h : (Cond.bounds (.reg p) n).eval st = true) :
    ∃ x lo hi, st.reg p = .ptr x lo hi := by
  simp only [Cond.eval, Opd.eval] at h
  split at h
  · exact ⟨_, _, _, ‹_›⟩
  · exact absurd h (by decide)

/-- A `bounds` condition, under a test that its pointer is not null or alone, reads only the registers it names: a store, a call's memory, a
`havoc`'s counter, and a set of any other register keep it. A fact a use's own `assume` gives a held term stays
true until that term or its size is redefined, whatever is stored in the cell the term was read from. -/
theorem Cond.bounds_frame {st st' : St} {p n : Opd}
    (h : ∀ k, (p = .reg k ∨ n = .reg k) → st'.reg k = st.reg k) :
    (Cond.bounds p n).eval st' = (Cond.bounds p n).eval st ∧
      (Cond.when (.nonnull p) (.bounds p n)).eval st' = (Cond.when (.nonnull p) (.bounds p n)).eval st := by
  have hp : p.eval st' = p.eval st := by
    cases p with
    | reg k => exact h k (.inl rfl)
    | lit _ => rfl
  have hn : n.eval st' = n.eval st := by
    cases n with
    | reg k => exact h k (.inr rfl)
    | lit _ => rfl
  simp only [Cond.eval, Test.eval, hp, hn, and_self]

/-- Register `r` holds the length of the string register `b` points to. -/
def LengthHolds (b r : Nat) : Assn := fun st =>
  ∃ x lo hi, st.reg b = .ptr x lo hi ∧ st.reg r = .int (strLen st.mem x lo hi)

/-- The `length` rule that records a length place. -/
theorem OkI.lengthRecords {R : Rules} {P : Prog} {fn : Fn} {e : Esc} {A Q : Assn} {r p : Nat} (hne : r ≠ p)
    (h : ∀ st, A st → Fence fn e R.escapeAsked st → ∃ x lo hi, st.reg p = .ptr x lo hi ∧
      Q (st.set r (.int (strLen st.mem x lo hi)))) :
    OkI R P fn e A (.length r p) (fun st => Q st ∧ LengthHolds p r st) :=
  .length fun st hA hF => by
    obtain ⟨x, lo, hi, hp, hQ⟩ := h st hA hF
    exact ⟨x, lo, hi, hp, hQ, x, lo, hi, by simp [St.set, upd, Ne.symm hne, hp], by simp [St.set, upd]⟩

/-- The store rule with a length place: a store to a cell of a kept slot `s` keeps the length of a string
reached through a register the escape set does not derive from `s`. -/
theorem OkI.storeKeepsLength {R : Rules} {P : Prog} {fn : Fn} {e : Esc} {A Q : Assn} {s a b r : Nat}
    {v : Opd} (hk : R.escapeAsked = false ∨ ¬ e.E s) (hD : ¬ e.D b s)
    (h : ∀ st, A st → Fence fn e R.escapeAsked st → ∃ x, fn.Cell s x ∧ st.access a = some x ∧
      Q (st.store x (v.eval st))) :
    OkI R P fn e (fun st => A st ∧ LengthHolds b r st) (.store a v) (fun st => Q st ∧ LengthHolds b r st) :=
  .store fun st ⟨hA, ⟨y, lo, hi, hb, hr⟩⟩ hF => by
    obtain ⟨x, hc, hx, hQ⟩ := h st hA hF
    refine ⟨x, hx, hQ, y, lo, hi, hb, ?_⟩
    have hout : ¬ (lo ≤ x ∧ x < hi) := by
      have := (hF s x hc hk).2 b hD; rw [hb] at this; exact this
    show st.reg r = .int (strLen (st.store x (v.eval st)).mem y lo hi)
    rw [hr, strLen_frame (m := st.mem) (m' := (st.store x (v.eval st)).mem) fun z h1 h2 => ?_]
    simp only [St.store, updI]
    split
    · subst_vars; exact absurd ⟨h1, h2⟩ hout
    · rfl

/-- The `length` rule from a length place: the length of a string that register `p` points to, where `p`
holds the value the place's base held, is the place's value. -/
theorem OkI.lengthReads {R : Rules} {P : Prog} {fn : Fn} {e : Esc} {A : Assn} {r r' p b : Nat}
    (hp : ∀ st, A st → st.reg p = st.reg b) :
    OkI R P fn e (fun st => A st ∧ LengthHolds b r st) (.length r' p) (fun st => st.reg r' = st.reg r) :=
  .length fun st ⟨hA, ⟨x, lo, hi, hb, hr⟩⟩ _ => by
    refine ⟨x, lo, hi, (hp st hA).trans hb, ?_⟩
    by_cases h : r = r'
    · subst h; rfl
    · simp [St.set, upd, hr]

/-- The join: an arm's interval implies the hull of both arms'. -/
theorem CellIn.hullLeft {y lo₁ hi₁ lo₂ hi₂ : Int} {st : St} (h : CellIn y lo₁ hi₁ st) :
    CellIn y (min lo₁ lo₂) (max hi₁ hi₂) st := by
  obtain ⟨z, hz, hlo, hhi⟩ := h
  exact ⟨z, hz, by omega, by omega⟩

theorem CellIn.hullRight {y lo₁ hi₁ lo₂ hi₂ : Int} {st : St} (h : CellIn y lo₂ hi₂ st) :
    CellIn y (min lo₁ lo₂) (max hi₁ hi₂) st := by
  obtain ⟨z, hz, hlo, hhi⟩ := h
  exact ⟨z, hz, by omega, by omega⟩

/-- A difference bound an arm gives only through zero: `x - 0 ≤ a` and `0 - y ≤ b` give `x - y ≤ c` for any
`c ≥ a + b`, so the arm implies the hull's bound between `x` and `y` though it states none between them. -/
theorem diff_le_through_zero {x y a b c : Int} (hx : x - 0 ≤ a) (hy : 0 - y ≤ b) (hc : a + b ≤ c) :
    x - y ≤ c := by
  omega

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
