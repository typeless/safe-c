-- Ownership as facts and effects (notes/core-language.md, "Ownership"). An instruction's row says what it ends, and a
-- fact holds after the instruction unless an effect of the row ends it (`holds_after`). For the checker of Core.lean, which
-- `core_sound` is about, what a `free`, a move, a store, a `_Take` and a call end is what their rows end: the
-- `_row` theorems, for a move and a `_Take` before the result gets its variable. Outside the rows are an owner that a
-- call takes only if it succeeds (`PK.succ`), the preconditions, new borrows and joins. A state also holds the path from
-- each borrow to its root, which no fact has and `changes` reads: what p came from stays live.
import SafeC.Core
namespace SafeC.Core

/-- `owns x`: x's object is freed, moved or returned here. `live p x`: the borrow p points into what the root x owns or,
for a parameter, points to. -/
inductive Fact
  | owns (x : Nat)
  | live (p x : Nat)

/-- `ends x`: x is given away. `changes p`: something p reaches may be freed or moved. -/
inductive OwnEff
  | ends (x : Nat)
  | changes (p : Nat)

def Fact.Holds (g : St) : Fact → Prop
  | .owns x => g x = .own
  | .live p x => ∃ c, ∃ a as, g p = .bor c (a :: as) ∧ (a :: as).getLastD p = x

def OwnEff.Ends (g : St) : OwnEff → Fact → Prop
  | .ends x, .owns y => y = x
  | .ends x, .live p y => p = x ∨ y = x
  | .changes _, .owns _ => False
  | .changes p, .live q y => y = rootOf g p ∧ q ∉ clo g p

def OwnEff.hits (g : St) : OwnEff → Nat → Bool
  | .ends x, y => y == x
  | .changes p, y => hit g p y

/-- The state after code with the row `r`. -/
def after (r : List OwnEff) (g : St) : St :=
  prune fun x => if r.any (·.hits g x) then .dead else g x

/-- The row of a call: a `const` parameter has no effect. `argSt_row` leaves out `.succ`. -/
def ownRow (az : List (Nat × PK)) : List OwnEff :=
  az.filterMap fun q => match q.2 with
    | .own => some (.ends q.1)
    | .excl => some (.changes q.1)
    | .shr | .succ => none

/-! ## The checker's rules are rows -/

theorem moveOut_row (m : Bool) (o : Nat) (g : St) : moveOut (Rules.full m) o g = after [.ends o] g := by
  simp only [moveOut, Rules.full, after, ite_true]
  congr 1; funext x
  by_cases h : x = o <;> simp [upd, OwnEff.hits, h]

theorem mutate_row (m : Bool) (v : Nat) (g : St) : mutate (Rules.full m) v g = after [.changes v] g := by
  simp [mutate, Rules.full, after, OwnEff.hits]

theorem prune_upd (h : St) (o : Nat) :
    prune (fun x => if x = o then .dead else prune h x) = prune fun x => if x = o then .dead else h x := by
  funext x
  by_cases hx : x = o
  · simp only [prune, hx, ite_true]
  · cases k : h x with
    | bor c l =>
      cases l with
      | nil => simp only [prune, hx, k, ite_false]
      | cons a as =>
        by_cases hr : as.getLastD a = o
        · have e : prune h x = .bor c (a :: as) ∨ prune h x = .dead := by
            simp only [prune, k]; split <;> simp
          generalize prune h = g at e ⊢
          rcases e with e | e <;>
            simp only [prune, hx, hr, ite_false, ite_true, e, k, K.lv, Bool.false_and, Bool.false_eq_true]
        · by_cases hc : ((h (as.getLastD a)).lv && (h (as.getLastD a)).path.isEmpty &&
            (!c || (h (as.getLastD a)).ex)) = true
          · have e : prune h x = .bor c (a :: as) := by simp only [prune, k, hc, ite_true]
            have hp : (h (as.getLastD a)).path = [] := by
              simp only [Bool.and_eq_true, List.isEmpty_iff] at hc; exact hc.1.2
            have er : prune h (as.getLastD a) = h (as.getLastD a) := by
              cases k' : h (as.getLastD a) with
              | bor c' l' =>
                have : l' = [] := by simpa only [k', K.path] using hp
                subst this; simp only [prune, k']
              | _ => simp only [prune, k']
            generalize prune h = g at e er ⊢
            simp only [prune, hx, hr, ite_false, e, er, k]
          · have e : prune h x = .dead := by simp only [prune, k, hc, ite_false, Bool.false_eq_true]
            generalize prune h = g at e ⊢
            simp only [prune, hx, hr, ite_false, e, k, hc, Bool.false_eq_true]
    | _ => simp only [prune, hx, k, ite_false]

/-- `v->f = o` gives o away and may free what the field held. -/
theorem store_row (m : Bool) (v o : Nat) (g : St) :
    moveOut (Rules.full m) o (mutate (Rules.full m) v g) = after [.changes v, .ends o] g := by
  rw [mutate_row, moveOut_row]
  simp only [after, List.any_cons, List.any_nil, Bool.or_false, OwnEff.hits, beq_iff_eq]
  rw [prune_upd]
  congr 1; funext x
  by_cases h : x = o <;> simp [h]

theorem argSt_row (m : Bool) (d : Dest) (az : List (Nat × PK)) (g : St) (hs : ∀ q ∈ az, q.2 ≠ .succ) :
    argSt (Rules.full m) d az g = after (ownRow az) g := by
  have key : ∀ x, (ownRow az).any (·.hits g x) =
      (az.contains (x, .own) || az.any (fun q => q.2 == .excl && hit g q.1 x)) := by
    intro x
    clear d
    induction az with
    | nil => rfl
    | cons q az ih =>
      have ih := ih fun p hp => hs p (List.mem_cons_of_mem _ hp)
      have hq := hs q (List.mem_cons_self ..)
      obtain ⟨v, k⟩ := q
      cases k with
      | succ => exact absurd rfl hq
      | own =>
        simp only [ownRow, List.filterMap_cons, List.any_cons, List.contains_cons, OwnEff.hits] at ih ⊢
        rw [ih]
        by_cases h : x = v <;> simp [h, BEq.beq]
      | excl =>
        simp only [ownRow, List.filterMap_cons, List.any_cons, List.contains_cons, OwnEff.hits] at ih ⊢
        rw [ih]
        cases hit g v x <;> simp [BEq.beq]
      | shr =>
        simp only [ownRow, List.filterMap_cons, List.any_cons, List.contains_cons] at ih ⊢
        rw [ih]
        simp [BEq.beq]
  have hsucc : ∀ x, az.contains (x, PK.succ) = false := by
    intro x
    cases h : az.contains (x, PK.succ) with
    | false => rfl
    | true => exact absurd rfl (hs _ (List.contains_iff_mem.mp h))
  simp only [argSt, Rules.full, after, Bool.true_and, hsucc]
  congr 1; funext x
  rw [key x]
  cases az.contains (x, PK.own) <;> simp only [Bool.false_or, Bool.true_or, ite_true] <;> rfl

/-! ## The frame rule -/

/-- A state the checker keeps: a borrow's root is live, and a capable borrow's root is capable. -/
theorem prune_root {g : St} (hg : prune g = g) {p a : Nat} {c : Bool} {as : List Nat} (h : g p = .bor c (a :: as)) :
    (g (as.getLastD a)).lv = true ∧ (g (as.getLastD a)).path = [] ∧ (c = true → (g (as.getLastD a)).ex = true) := by
  have e := congrFun hg p
  simp only [prune, h] at e
  split at e
  · rename_i hc
    simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true, Bool.not_eq_true'] at hc
    exact ⟨hc.1.1, hc.1.2, fun h => hc.2.resolve_left (by simp [h])⟩
  · cases e

theorem root_eq {g : St} {p a : Nat} {c : Bool} {as : List Nat} (h : g p = .bor c (a :: as)) :
    rootOf g p = as.getLastD a := by
  simp only [rootOf, h, K.path]; exact List.getLastD_cons ..

theorem root_mem_clo (g : St) (v : Nat) : rootOf g v ∈ clo g v := by
  unfold rootOf clo
  cases h : (g v).path with
  | nil => simp
  | cons a as =>
    rw [List.getLastD_cons, List.getLastD_eq_getLast?]
    refine List.mem_cons_of_mem _ ?_
    cases h' : as.getLast? with
    | none => simp
    | some b => simpa using .inr (List.mem_of_getLast? h')

theorem root_root {g : St} {x : Nat} (h : (g x).path = []) : rootOf g x = x := by simp [rootOf, h]

/-- An effect ends a borrow exactly when it reaches the borrow or its root. -/
theorem ends_iff {g : St} (hg : prune g = g) (e : OwnEff) {p a : Nat} {c : Bool} {as : List Nat}
    (h : g p = .bor c (a :: as)) :
    e.Ends g (.live p (as.getLastD a)) ↔ (e.hits g p = true ∨ e.hits g (as.getLastD a) = true) := by
  obtain ⟨hl, hr, -⟩ := prune_root hg h
  have hp : p ≠ as.getLastD a := by
    intro hp; rw [← hp, h] at hr; cases hr
  cases e with
  | ends x =>
    simp only [OwnEff.Ends, OwnEff.hits, beq_iff_eq]
  | changes v =>
    simp only [OwnEff.Ends, OwnEff.hits, hit, root_eq h, root_root hr, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    refine ⟨.inl, fun h' => h'.resolve_right fun ⟨e, hn⟩ => hn (e ▸ root_mem_clo g v)⟩

theorem any_hits {g : St} (r : List OwnEff) (x : Nat) :
    r.any (·.hits g x) = true ↔ ∃ e ∈ r, e.hits g x = true := by simp [List.any_eq_true]

theorem prune_own {g : St} {x : Nat} : prune g x = .own ↔ g x = .own := by
  cases h : g x with
  | bor c l =>
    cases l with
    | nil => simp [prune, h]
    | cons a as =>
      simp only [prune, h]
      by_cases hc : ((g (as.getLastD a)).lv && (g (as.getLastD a)).path.isEmpty &&
        (!c || (g (as.getLastD a)).ex)) = true <;>
        simp only [hc, ite_true, ite_false, Bool.false_eq_true, reduceCtorEq]
  | _ => simp [prune, h]

theorem prune_bor {g : St} {x a : Nat} {c : Bool} {as : List Nat} :
    prune g x = .bor c (a :: as) ↔ g x = .bor c (a :: as) ∧
      ((g (as.getLastD a)).lv && (g (as.getLastD a)).path.isEmpty && (!c || (g (as.getLastD a)).ex)) = true := by
  cases h : g x with
  | bor c' l =>
    cases l with
    | nil => simp [prune, h]
    | cons a' as' =>
      simp only [prune, h]
      by_cases hc : ((g (as'.getLastD a')).lv && (g (as'.getLastD a')).path.isEmpty &&
        (!c' || (g (as'.getLastD a')).ex)) = true
      · simp only [hc, ite_true, K.bor.injEq, List.cons.injEq]
        exact ⟨fun h => ⟨h, by obtain ⟨rfl, rfl, rfl⟩ := h; exact hc⟩, (·.1)⟩
      · simp only [hc, Bool.false_eq_true, ite_false, K.bor.injEq, List.cons.injEq, reduceCtorEq, false_iff]
        rintro ⟨⟨rfl, rfl, rfl⟩, h'⟩; exact hc h'
  | _ => simp [prune, h]

/-- The frame rule: after the row, exactly the facts hold that held before and that no effect of the row ends. -/
theorem holds_after {g : St} {r : List OwnEff} (hg : prune g = g) (f : Fact) :
    f.Holds (after r g) ↔ f.Holds g ∧ ∀ e ∈ r, ¬ e.Ends g f := by
  cases f with
  | owns x =>
    simp only [Fact.Holds, after, prune_own]
    have he : g x = .own → ∀ e : OwnEff, (e.hits g x = true ↔ e.Ends g (.owns x)) := by
      intro h e
      cases e with
      | ends y => simp [OwnEff.hits, OwnEff.Ends]
      | changes v =>
        have hr : rootOf g x = x := root_root (by simp [h, K.path])
        simp only [OwnEff.hits, OwnEff.Ends, hit, hr, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
          List.contains_eq_mem, decide_eq_false_iff_not, iff_false]
        exact fun ⟨e, hn⟩ => hn (e ▸ root_mem_clo g v)
    by_cases hx : r.any (·.hits g x) = true
    · simp only [hx, ite_true, reduceCtorEq, false_iff]
      intro ⟨h, hn⟩
      obtain ⟨e, hr, hh⟩ := (any_hits r x).mp hx
      exact hn e hr ((he h e).mp hh)
    · simp only [hx, Bool.false_eq_true, ite_false]
      exact ⟨fun h => ⟨h, fun e hr hE => hx ((any_hits r x).mpr ⟨e, hr, (he h e).mpr hE⟩)⟩, (·.1)⟩
  | live p x =>
    simp only [Fact.Holds, after, prune_bor]
    constructor
    · rintro ⟨c, a, as, ⟨h, hc⟩, hx⟩
      rw [List.getLastD_cons] at hx
      subst hx
      by_cases hp : r.any (·.hits g p) = true
      · simp [hp] at h
      · simp only [hp, Bool.false_eq_true, ite_false] at h
        refine ⟨⟨c, a, as, h, List.getLastD_cons ..⟩, fun e he hE => ?_⟩
        rcases (ends_iff hg e h).mp hE with h1 | h1
        · exact hp ((any_hits r p).mpr ⟨e, he, h1⟩)
        · have := (any_hits r _).mpr ⟨e, he, h1⟩
          simp only [this, ite_true, K.lv, Bool.false_and, Bool.false_eq_true] at hc
    · rintro ⟨⟨c, a, as, h, hx⟩, hn⟩
      rw [List.getLastD_cons] at hx
      subst hx
      have np : ¬ r.any (·.hits g p) = true := fun hh => by
        obtain ⟨e, he, hh⟩ := (any_hits r p).mp hh
        exact hn e he ((ends_iff hg e h).mpr (.inl hh))
      have nr : ¬ r.any (·.hits g (as.getLastD a)) = true := fun hh => by
        obtain ⟨e, he, hh⟩ := (any_hits r _).mp hh
        exact hn e he ((ends_iff hg e h).mpr (.inr hh))
      obtain ⟨hl, hr, hc⟩ := prune_root hg h
      refine ⟨c, a, as, ⟨?_, ?_⟩, List.getLastD_cons ..⟩
      · simp only [np, Bool.false_eq_true, ite_false, h]
      · simp only [nr, Bool.false_eq_true, ite_false, hl, hr, List.isEmpty_nil, Bool.and_true, Bool.true_and]
        cases c <;> simp_all

theorem prune_nil {g : St} {x : Nat} (h : (g x).path = []) : prune g x = g x := by
  cases k : g x with
  | bor c l =>
    have : l = [] := by simpa only [k, K.path] using h
    subst this; simp only [prune, k]
  | _ => simp only [prune, k]

theorem prune_prune (g : St) : prune (prune g) = prune g := by
  funext x
  cases h : (prune g x).path with
  | nil => exact prune_nil h
  | cons a as =>
    cases k : prune g x with
    | bor c l =>
      have : l = a :: as := by simpa only [k, K.path] using h
      subst this
      obtain ⟨-, hc⟩ := prune_bor.mp k
      refine prune_bor.mpr ⟨k, ?_⟩
      have hr : (g (as.getLastD a)).path = [] := by
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hc; exact hc.1.2
      rw [prune_nil hr]; exact hc
    | _ => simp [k, K.path] at h

/-- What a row leaves is a state the frame rule applies to again. -/
theorem after_pruned (r : List OwnEff) (g : St) : prune (after r g) = after r g := prune_prune _

end SafeC.Core
