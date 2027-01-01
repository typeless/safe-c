-- The steps the prover over the core takes that are not a rule of their own: what a join, a widening, a
-- declaration or a library fact says of integers and of the pointers they bound.
import SafeC.BoundsCore

namespace SafeC.BoundsCore

/-- `bounds p n` gives `room p n`: the prover proves the first and the check asks the second. -/
theorem Cond.bounds_room {st : St} {p n : Opd} (h : (Cond.bounds p n).eval st = true) :
    (Cond.room p n).eval st = true := by
  simp only [Cond.eval] at *
  split at h
  · next hp hn => simp only [hp, hn, decide_eq_true_eq] at *; omega
  · cases h

/-- A null pointer has room for a size of 0. -/
theorem Cond.null_room {st : St} {p n : Opd} (hp : p.eval st = .int 0) (hn : n.eval st = .int 0) :
    (Cond.room p n).eval st = true := by
  simp [Cond.eval, hp, hn]

/-- Two values that each have a constant bound are related by the sum of the bounds: a widening keeps a relation
the state before it implies, and a join one that each arm does. -/
theorem through_zero {x y a b : Int} (hx : x ≤ a) (hy : -y ≤ b) : x - y ≤ a + b := by
  omega

/-- A join keeps, of a relation each arm has, the greatest bound: `best = 0` where `1 ≤ n`, and `best = i` where
`i < n`, give `best < n` after either. -/
theorem join_bound {x y a b : Int} {p q : Prop} (h : p ∨ q) (hp : p → x - y ≤ a) (hq : q → x - y ≤ b) :
    x - y ≤ max a b := by
  rcases h with h | h
  · have := hp h; omega
  · have := hq h; omega

/-- A variable length array's count, tested at its declaration to be positive and to keep its bytes within `m`,
scales by the element's size without a wrap. -/
theorem array_bytes {n s m : Int} (hs : 0 < s) (hn : 1 ≤ n) (hm : n ≤ m / s) : s ≤ n * s ∧ n * s ≤ m := by
  constructor
  · have := Int.mul_le_mul_of_nonneg_right hn (Int.le_of_lt hs); omega
  · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hm (Int.le_of_lt hs)) (Int.ediv_mul_le m (by omega))

/-- A struct that ends in an array of `n` elements of `s` bytes at offset `o` spans `o + n * s` bytes, so an
access of its fields before the array, and one of an element below `n`, stay in bounds. -/
theorem flexible_span {x hi o s n i k : Int} (h : x + (o + n * s) ≤ hi) (hs : 0 ≤ s) (hn : 0 ≤ n) (hk : k ≤ o)
    (hi0 : i + 1 ≤ n) : x + k ≤ hi ∧ x + o + (i * s + s) ≤ hi := by
  have h1 := Int.mul_nonneg hn hs
  have h2 := Int.mul_le_mul_of_nonneg_right hi0 hs
  rw [Int.add_mul, Int.one_mul] at h2
  constructor <;> omega

/-- The bytes before a string's length hold no 0, so a read there is of a byte that is not one, and the byte at
the length is a cell in bounds. -/
theorem strLen_reads {m : Int → Val} {x lo hi y : Int} (hlo : lo ≤ x) (hxy : x ≤ y) (hy : y < hi) (h0 : m y = .int 0) :
    x + strLen m x lo hi ≤ y ∧ m (x + strLen m x lo hi) = .int 0 ∧
      ∀ i, 0 ≤ i → i < strLen m x lo hi → m (x + i) ≠ .int 0 := by
  unfold strLen
  split
  · next n hn =>
    rw [List.find?_range_eq_some] at hn
    obtain ⟨hv, hmem, hlt⟩ := hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    refine ⟨?_, hv.2, fun i hi0 hin hz => ?_⟩
    · apply Int.not_lt.mp
      intro hgt
      have := hlt (y - x).toNat (by omega)
      rw [show x + ((y - x).toNat : Int) = y by omega] at this
      simp [h0] at this
      omega
    · have := hlt i.toNat (by omega)
      rw [show x + (i.toNat : Int) = x + i by omega] at this
      simp [hz] at this
      omega
  · next hn =>
    rw [List.find?_eq_none] at hn
    have := hn (y - x).toNat (List.mem_range.mpr (by omega))
    rw [show x + ((y - x).toNat : Int) = y by omega] at this
    simp [h0] at this
    omega

/-- A store to a cell apart from the 0 a terminated pointer's fact names keeps the fact: a `restrict` parameter's
object is apart from what the call's other arguments point to, by the check at each call. -/
theorem Cond.terminated_apart {st : St} {p : Opd} {x lo hi y z : Int} {v : Val} (hp : p.eval st = .ptr x lo hi)
    (hlo : lo ≤ x) (hx : x ≤ y) (hy : y < hi) (h0 : st.mem y = .int 0) (hz : z ≠ y) :
    (Cond.terminated p).eval (st.store z v) = true := by
  refine Cond.terminated_at (y := y) (by cases p <;> simpa [Opd.eval, St.store] using hp) hlo hx hy ?_
  simp [St.store, updI, Ne.symm hz, h0]

/-- `_Terminated(p + i)` with `0 ≤ i` and `p` not below its bounds: some `n` bytes from `p`, more than `i`, are within
`p`'s bounds and end with a cell that holds 0. So the bytes up to `p + i` are in bounds too. -/
theorem Cond.terminated_after {st : St} {p q : Opd} {x lo hi i : Int} (hp : p.eval st = .ptr x lo hi)
    (hq : q.eval st = .ptr (x + i) lo hi) (hlo : lo ≤ x) (hi0 : 0 ≤ i) :
    (Cond.terminated q).eval st = true ↔
      ∃ n, i < n ∧ (Cond.bounds p (.lit n)).eval st = true ∧ st.mem (x + n - 1) = .int 0 := by
  have lit : ∀ n, (Opd.lit n).eval st = .int n := fun _ => rfl
  simp only [Cond.eval, hp, hq, lit, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨_, k, hk, h0⟩
    refine ⟨i + k + 1, by omega, ⟨by omega, hlo, by omega⟩, ?_⟩
    rw [show x + (i + k + 1) - 1 = x + i + (k : Int) by omega]
    exact h0
  · rintro ⟨n, hn, ⟨_, _, hb⟩, h0⟩
    refine ⟨by omega, (n - i - 1).toNat, by omega, ?_⟩
    rw [show x + i + ((n - i - 1).toNat : Int) = x + n - 1 by omega]
    exact h0

/-- `apart p q` holds exactly where no cell is within both bounds: pointers into two slots, or into a slot and
into what the caller or a global holds, have it by `Layout`. -/
theorem Cond.apart_iff {st : St} {p q : Opd} :
    (Cond.apart p q).eval st = true ↔ ∀ y, (p.eval st).Meets y → ¬ (q.eval st).Meets y := by
  simp only [Cond.eval]
  cases hp : p.eval st with
  | int z => simp [Val.Meets]
  | ptr x lo hi =>
    cases hq : q.eval st with
    | int z => simp [Val.Meets]
    | ptr x' lo' hi' =>
      simp only [decide_eq_true_eq, Val.Meets]
      constructor
      · intro h y hy hy'
        omega
      · intro h
        apply Classical.byContradiction
        intro hn
        have := h (max lo lo') (by omega)
        omega

/-- A store through `p`, in bounds, leaves the 0 a terminated `q` names where the caller checked the two apart. -/
theorem Cond.terminated_through_apart {st : St} {p q : Opd} {x lo hi x' lo' hi' y : Int} {v : Val}
    (hp : p.eval st = .ptr x lo hi) (hq : q.eval st = .ptr x' lo' hi') (ha : (Cond.apart p q).eval st = true)
    (hx : lo ≤ x) (hx' : x < hi) (hlo : lo' ≤ x') (hy : x' ≤ y) (hy' : y < hi') (h0 : st.mem y = .int 0) :
    (Cond.terminated q).eval (st.store x v) = true := by
  refine Cond.terminated_apart hq hlo hy hy' h0 ?_
  intro e
  have := Cond.apart_iff.mp ha x
  rw [hp, hq] at this
  simp only [Val.Meets] at this
  omega

/-- An offset of a pointer that is not null and whose bounds hold it differs from the null pointer, and two
offsets of one address are equal exactly when the addresses are. -/
theorem one_origin {a x y : Int} : a + x = a + y ↔ x = y := by
  omega

end SafeC.BoundsCore
