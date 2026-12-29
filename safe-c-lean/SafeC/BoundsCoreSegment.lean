-- The segment conditions of a contract, `a[lo ... hi] < n` (core-language.md): each element of the array `a` at an
-- index from `lo` to `hi`, both included, has a property. The array is `N` cells from `b`; an index outside it names no
-- element, so the condition says nothing of it. `lo`, `hi` and the property are values, fixed where the condition is
-- evaluated: a later store to a variable `hi` was read from leaves the fact and changes what the variable holds. The
-- rules here are the prover's: read, store, shrink, grow, empty, frame, and a call whose row lists a segment. Each
-- has a state for which it fails without its premise. That a store reaches the array only where its lvalue subscripts
-- the field is the lowering's to show (`hx` in `SegHolds.store_apart`): the struct's `_Invariant` names the field, and
-- Safe C gives no pointer to an element of such a field.
import SafeC.BoundsCoreHoles
import SafeC.BoundsCoreRows

namespace SafeC.BoundsCore

/-- Each element at an index of the array `[b, b + N)` from `lo` to `hi` has property `q`. -/
def SegHolds (b N lo hi : Int) (q : Val → Prop) : Assn :=
  fun st => ∀ i, lo ≤ i → i ≤ hi → 0 ≤ i → i < N → q (st.mem (b + i))

variable {b N lo hi lo' hi' x k : Int} {q q' : Val → Prop} {st st' : St} {v : Val}

/-- A fact of memory: registers and the count of `havoc`s do not matter. -/
theorem SegHolds.mem_eq (hm : ∀ i, 0 ≤ i → i < N → st'.mem (b + i) = st.mem (b + i))
    (h : SegHolds b N lo hi q st) : SegHolds b N lo hi q st' :=
  fun i h1 h2 h3 h4 => hm i h3 h4 ▸ h i h1 h2 h3 h4

/-- Read: an element at an index in the segment and in the array has the property. -/
theorem SegHolds.read (h : SegHolds b N lo hi q st) (h1 : lo ≤ k) (h2 : k ≤ hi) (h3 : 0 ≤ k) (h4 : k < N) :
    q (st.mem (b + k)) := h k h1 h2 h3 h4

/-- Shrink the segment, and weaken the property. -/
theorem SegHolds.shrink (hl : lo ≤ lo') (hh : hi' ≤ hi) (hq : ∀ v, q v → q' v) (h : SegHolds b N lo hi q st) :
    SegHolds b N lo' hi' q' st :=
  fun i h1 h2 h3 h4 => hq _ (h i (Int.le_trans hl h1) (Int.le_trans h2 hh) h3 h4)

/-- A segment that holds no index has every property. -/
theorem SegHolds.empty (h : hi < lo) : SegHolds b N lo hi q st := fun i h1 h2 _ _ => by omega

/-- So has one with no index in the array. -/
theorem SegHolds.outside (h : hi < 0 ∨ N ≤ lo) : SegHolds b N lo hi q st := fun i h1 h2 h3 h4 => by omega

/-- Two segments that meet or touch are one: with a segment of one element, growing at either end. -/
theorem SegHolds.join (ht : lo' ≤ hi + 1) (h : SegHolds b N lo hi q st) (h' : SegHolds b N lo' hi' q st) :
    SegHolds b N lo hi' q st := fun i h1 h2 h3 h4 => by
  by_cases hi : i ≤ hi
  · exact h i h1 hi h3 h4
  · exact h' i (by omega) h2 h3 h4

/-- One element whose value is known. -/
theorem SegHolds.single (h : q (st.mem (b + k))) : SegHolds b N k k q st := fun i h1 h2 _ _ => by
  obtain rfl : i = k := by omega
  exact h

theorem SegHolds.grow_up (h : SegHolds b N lo hi q st) (hk : q (st.mem (b + (hi + 1)))) :
    SegHolds b N lo (hi + 1) q st := .join (Int.le_refl _) h (.single hk)

theorem SegHolds.grow_down (h : SegHolds b N lo hi q st) (hk : q (st.mem (b + (lo - 1)))) :
    SegHolds b N (lo - 1) hi q st := .join (by omega) (.single hk) h

/-- Store to an element: the fact stays if the value has the property, or the index is outside the segment. -/
theorem SegHolds.store (hv : q v ∨ k < lo ∨ hi < k) (h : SegHolds b N lo hi q st) :
    SegHolds b N lo hi q (st.store (b + k) v) := fun i h1 h2 h3 h4 => by
  simp only [St.store, updI]
  split
  · next he => exact hv.elim id fun hv => by omega
  · exact h i h1 h2 h3 h4

/-- Store elsewhere: a cell outside the array. -/
theorem SegHolds.store_apart (hx : x < b ∨ b + N ≤ x) (h : SegHolds b N lo hi q st) :
    SegHolds b N lo hi q (st.store x v) :=
  h.mem_eq fun i h3 h4 => by simp only [St.store, updI]; rw [ite_eq_right (by omega)]

/-- A store through a pointer to the same field of an object that may be this one (`b' = b`) or is another, whose array
shares no cell with this one. -/
theorem SegHolds.store_alias {b' : Int} (hb : b' = b ∨ b' + N ≤ b ∨ b + N ≤ b') (hk : 0 ≤ k ∧ k < N)
    (hv : q v ∨ k < lo ∨ hi < k) (h : SegHolds b N lo hi q st) : SegHolds b N lo hi q (st.store (b' + k) v) := by
  rcases hb with rfl | hb
  · exact h.store hv
  · exact h.store_apart (by omega)

/-- The effect of a `_Writes(a[lo' ... hi'])`: it changes no element of the array outside the segment. -/
def SegWrites (b N lo hi : Int) (m m' : Int → Val) : Prop :=
  ∀ i, 0 ≤ i → i < N → (i < lo ∨ hi < i) → m' (b + i) = m (b + i)

/-- A call that writes a segment keeps a fact of the elements outside it. -/
theorem SegHolds.call_apart (hw : SegWrites b N lo' hi' st.mem st'.mem) (hd : hi < lo' ∨ hi' < lo)
    (h : SegHolds b N lo hi q st) : SegHolds b N lo hi q st' := fun i h1 h2 h3 h4 => by
  rw [hw i h3 h4 (by omega)]; exact h i h1 h2 h3 h4

/-- And a call whose `_Post` says that each element it may have written has the property keeps a fact of any segment.
The segment of the `_Post`, `[lp, hp]`, covers the written one. -/
theorem SegHolds.call_post {lp hp : Int} (hw : SegWrites b N lo' hi' st.mem st'.mem) (hl : lp ≤ lo') (hh : hi' ≤ hp)
    (hpost : SegHolds b N lp hp q st') (h : SegHolds b N lo hi q st) : SegHolds b N lo hi q st' :=
  fun i h1 h2 h3 h4 => by
    by_cases hi : lo' ≤ i ∧ i ≤ hi'
    · exact hpost i (by omega) (by omega) h3 h4
    · rw [hw i h3 h4 (by omega)]; exact h i h1 h2 h3 h4

/-- Both rules for a call through a pointer to the same field of an object that may be this one or is another. The call
changes nothing outside that array. -/
theorem SegHolds.call_alias {b' lp hp : Int} (hb : b' = b ∨ b' + N ≤ b ∨ b + N ≤ b')
    (hw : SegWrites b' N lo' hi' st.mem st'.mem) (ho : ∀ x, x < b' ∨ b' + N ≤ x → st'.mem x = st.mem x)
    (hd : (hi < lo' ∨ hi' < lo) ∨ (lp ≤ lo' ∧ hi' ≤ hp ∧ SegHolds b' N lp hp q st'))
    (h : SegHolds b N lo hi q st) : SegHolds b N lo hi q st' := by
  rcases hb with rfl | hb
  · rcases hd with hd | ⟨hl, hh, hpost⟩
    · exact h.call_apart hw hd
    · exact SegHolds.call_post hw hl hh hpost h
  · exact h.mem_eq fun i h3 h4 => ho _ (by omega)

/-- The body check of a `_Writes(a[lo ... hi])`: code that writes nothing has it, a store to the array has it if its
index is in the segment, a store elsewhere has it, and sequencing keeps it; so has a call whose own
segment lies inside. -/
theorem SegWrites.refl {m : Int → Val} : SegWrites b N lo hi m m := fun _ _ _ _ => rfl

theorem SegWrites.store (hk : lo ≤ k ∧ k ≤ hi) : SegWrites b N lo hi st.mem (st.store (b + k) v).mem :=
  fun i _ _ ho => by simp only [St.store, updI]; rw [ite_eq_right (by omega)]

theorem SegWrites.store_apart (hx : x < b ∨ b + N ≤ x) : SegWrites b N lo hi st.mem (st.store x v).mem :=
  fun i _ _ _ => by simp only [St.store, updI]; rw [ite_eq_right (by omega)]

theorem SegWrites.trans {m m' m'' : Int → Val} (h : SegWrites b N lo hi m m') (h' : SegWrites b N lo hi m' m'') :
    SegWrites b N lo hi m m'' := fun i h1 h2 h3 => (h' i h1 h2 h3).trans (h i h1 h2 h3)

theorem SegWrites.mono {m m' : Int → Val} (hl : lo ≤ lo') (hh : hi' ≤ hi) (h : SegWrites b N lo' hi' m m') :
    SegWrites b N lo hi m m' := fun i h1 h2 h3 => h i h1 h2 (by omega)

/-- The frame rule: code whose row reaches no cell of the array keeps the fact. -/
theorem Row.keeps_segment {P : Prog} {H : Nat → Int → Prop} {V : Int → Prop} {r : Row}
    (h : r.Allows P H V st.mem st'.mem) (hv : ∀ y, b ≤ y → y < b + N → ¬ V y)
    (hy : ∀ y, b ≤ y → y < b + N → ¬ r.May P H st.mem false y) (hs : SegHolds b N lo hi q st) :
    SegHolds b N lo hi q st' :=
  hs.mem_eq fun i h3 h4 => h.1 _ (hv _ (by omega) (by omega)) (hy _ (by omega) (by omega))

/-! ## The rules in the judgment -/

variable {R : Rules} {P : Prog} {fn : Fn} {e : Esc} {A Q : Assn} {r a : Nat} {w : Opd}

/-- `r := a[k]`, with `k` proven in the segment and in the array: `r` has the property, and the fact stays. -/
theorem OkI.loadReadsSegment
    (h : ∀ st, A st → ∃ k, st.access a = some (b + k) ∧ lo ≤ k ∧ k ≤ hi ∧ 0 ≤ k ∧ k < N) :
    OkI R P fn e (fun st => A st ∧ SegHolds b N lo hi q st) (.load r a)
      (fun st => q (st.reg r) ∧ SegHolds b N lo hi q st) :=
  .load fun st ⟨hA, hs⟩ _ => by
    obtain ⟨k, hx, h1, h2, h3, h4⟩ := h st hA
    exact ⟨_, hx, by simp only [St.set, upd, ite_eq_left]; exact hs.read h1 h2 h3 h4, hs.mem_eq fun _ _ _ => rfl⟩

/-- `a[k] = w`, with the value proven to have the property or `k` proven outside the segment. -/
theorem OkI.storeKeepsSegment
    (h : ∀ st, A st → Fence fn e R.escapeAsked st → ∃ k, st.access a = some (b + k) ∧
      (q (w.eval st) ∨ k < lo ∨ hi < k) ∧ Q (st.store (b + k) (w.eval st))) :
    OkI R P fn e (fun st => A st ∧ SegHolds b N lo hi q st) (.store a w)
      (fun st => Q st ∧ SegHolds b N lo hi q st) :=
  .store fun st ⟨hA, hs⟩ hF => by
    obtain ⟨k, hx, hk, hQ⟩ := h st hA hF
    exact ⟨_, hx, hQ, hs.store hk⟩

/-- The frame rule for a store: its address is outside the array. -/
theorem OkI.storeMissesSegment
    (h : ∀ st, A st → Fence fn e R.escapeAsked st → ∃ x, st.access a = some x ∧ (x < b ∨ b + N ≤ x) ∧
      Q (st.store x (w.eval st))) :
    OkI R P fn e (fun st => A st ∧ SegHolds b N lo hi q st) (.store a w)
      (fun st => Q st ∧ SegHolds b N lo hi q st) :=
  .store fun st ⟨hA, hs⟩ hF => by
    obtain ⟨x, hx, hk, hQ⟩ := h st hA hF
    exact ⟨_, hx, hQ, hs.store_apart hk⟩

/-- An edge into a block that states a segment `[lo', hi']` with property `q'`, each a function of the state there: the
fact at the end of the arm covers it, or it is empty. A loop head's segment is proven so on entry and on each way back,
so one that grows in the body needs the new element's value (`grow_up`). -/
theorem Edge.segment {pred : Nat → Assn} {c c' : Nat} {L H L' H' : St → Int} {p p' : St → Val → Prop}
    (hc : c' < fn.blocks.length) (hp : pred c' = fun st => SegHolds b N (L' st) (H' st) (p' st) st)
    (h : ∀ st, A st →
      (SegHolds b N (L st) (H st) (p st) st ∧ L st ≤ L' st ∧ H' st ≤ H st ∧ ∀ v, p st v → p' st v) ∨
      H' st < L' st) :
    Edge R fn e pred c c' A :=
  .inr ⟨hc, fun st hA _ => by
    rw [hp]
    rcases h st hA with ⟨hs, hl, hh, hq⟩ | he
    · exact hs.shrink hl hh hq
    · exact .empty he⟩

/-! ## Each premise is needed

`int a[4]` at 0 holds 0 but for a 9 where the state says so; the property is `< 4`. -/

def small (v : Val) : Prop := v.toInt < 4

instance : DecidablePred small := fun v => inferInstanceAs (Decidable (v.toInt < 4))

/-- `a[i] = 9`, the rest 0. -/
def nineAt (i : Int) : St := ⟨fun _ => .int 0, fun k => if k = i then .int 9 else .int 0, 0⟩

theorem nineAt_segment {i : Int} (h : hi < i ∨ i < lo) : SegHolds 0 4 lo hi small (nineAt i) :=
  fun j h1 h2 _ _ => by simp only [nineAt, small]; rw [ite_eq_right (by omega)]; decide

/-- A read past the end of the segment, and one before it. -/
theorem read_past : ∃ st, SegHolds 0 4 1 2 small st ∧ ¬ small (st.mem (0 + 3)) :=
  ⟨nineAt 3, nineAt_segment (by omega), by decide⟩

theorem read_before : ∃ st, SegHolds 0 4 1 2 small st ∧ ¬ small (st.mem (0 + 0)) :=
  ⟨nineAt 0, nineAt_segment (by omega), by decide⟩

/-- A store of 9 inside the segment. -/
theorem store_large : ∃ st, SegHolds 0 4 1 2 small st ∧ ¬ SegHolds 0 4 1 2 small (st.store (0 + 2) (.int 9)) :=
  ⟨st0, fun _ _ _ _ _ => by simp [st0, small, Val.toInt],
    fun h => absurd (h 2 (by decide) (by decide) (by decide) (by decide)) (by decide)⟩

/-- Growing by an element nothing is known of: what a contract that read `hi` again after `hi++` would do. -/
theorem grow_unknown : ∃ st, SegHolds 0 4 1 2 small st ∧ ¬ SegHolds 0 4 1 (2 + 1) small st :=
  ⟨nineAt 3, nineAt_segment (by omega),
    fun h => absurd (h 3 (by decide) (by decide) (by decide) (by decide)) (by decide)⟩

/-- A call that writes `a[1 ... 3]` with a `_Post` of `a[1 ... 2]` only. -/
theorem post_shorter : ∃ st st' : St, SegWrites 0 4 1 3 st.mem st'.mem ∧ SegHolds 0 4 1 2 small st' ∧
    SegHolds 0 4 1 3 small st ∧ ¬ SegHolds 0 4 1 3 small st' :=
  ⟨st0, nineAt 3, fun i _ _ h => by simp only [st0, nineAt]; rw [ite_eq_right (by omega)], nineAt_segment (by omega),
    fun _ _ _ _ _ => by simp [st0, small, Val.toInt],
    fun h => absurd (h 3 (by decide) (by decide) (by decide) (by decide)) (by decide)⟩

/-- A store through a second pointer to the array, with no premise on its address. -/
theorem store_through_alias : ∃ st x, SegHolds 0 4 1 2 small st ∧ ¬ SegHolds 0 4 1 2 small (st.store x (.int 9)) :=
  let ⟨st, h, h'⟩ := store_large; ⟨st, _, h, h'⟩

/-! ## A program

`int a[4]` (global 0) with `a[1 ... 2] < 4` assumed as a `_Pre` gives it; `a[a[k]]`: the inner read has the
property, so the outer one is inside. With `k = 3` the run reads `a[9]`. -/

def inner (k : Int) : List Inst := [.global 4 0, .op 5 .add (.reg 4) (.lit k), .load 0 5]

theorem inner_ok (hg : P.globalPtr 0 = .ptr 0 0 4) (h1 : 1 ≤ k) (h2 : k ≤ 2) :
    OkL R P fn e (SegHolds 0 4 1 2 fun v => ∃ p, v = .int p ∧ 0 ≤ p ∧ p < 4) (inner k ++ index) fun _ => True :=
  .cons (B := fun st => st.reg 4 = .ptr 0 0 4 ∧
      SegHolds 0 4 1 2 (fun v => ∃ p, v = .int p ∧ 0 ≤ p ∧ p < 4) st)
    (.conseq (fun st h => ⟨by simp [hg], h.mem_eq fun _ _ _ => rfl⟩) .global fun _ h => h)
  (.cons (B := fun st => st.reg 5 = .ptr k 0 4 ∧
      SegHolds 0 4 1 2 (fun v => ∃ p, v = .int p ∧ 0 ≤ p ∧ p < 4) st)
    (.op fun st ⟨h, hs⟩ _ => ⟨.ptr k 0 4, by simp [Opd.eval, h, Op.apply], by simp, hs.mem_eq fun _ _ _ => rfl⟩)
  (.cons (.conseq (fun _ h => h)
    (OkI.loadReadsSegment (A := fun st => st.reg 5 = .ptr k 0 4) fun st h =>
      ⟨k, by simp [St.access, h]; omega, h1, h2, by omega, by omega⟩) fun _ h => h.1)
  (index_ok hg)))

/-- One past the segment: the state meets the condition, and the run ends in UB. -/
theorem inner_past : SegHolds 0 4 1 2 small (nineAt 3) ∧
    (match steps (oneFn ⟨0, fun _ => 0, fun _ => 0, 0, [], fun _ => True, fun _ _ => True⟩ 4) ω0
      ⟨0, fun _ => 0, fun _ => 0, 0, [], fun _ => True, fun _ _ => True⟩ (fun _ _ => .ub) (inner 3 ++ index)
      (nineAt 3) with | .ub => true | _ => false) = true :=
  ⟨nineAt_segment (by omega), by decide +kernel⟩

end SafeC.BoundsCore
