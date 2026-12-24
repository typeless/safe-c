-- The prover's `mul` rule over the core (core-language.md): a difference bound `x - y ≤ c`
-- scales by a constant `k > 0` to the two products when neither product wraps, so `mul x, k` and `mul y, k`
-- keep the relation their factors had. That the C++ prover applies the rule only where its intervals show both
-- products inside the type is argued by hand.
import SafeC.BoundsCore

namespace SafeC.BoundsCore

theorem wrap_mul_le {x y c k : Int} (hk : 0 < k) (hxy : x - y ≤ c)
    (hx : -M ≤ k * x ∧ k * x < M) (hy : -M ≤ k * y ∧ k * y < M) :
    wrap (k * x) - wrap (k * y) ≤ k * c := by
  have h : k * (x - y) ≤ k * c := Int.mul_le_mul_of_nonneg_left hxy (by omega)
  rw [Int.mul_sub] at h
  generalize k * x = a at *
  generalize k * y = b at *
  generalize k * c = d at *
  simp only [wrap, M] at *
  omega

theorem op_mul_le {x y c k : Int} (hk : 0 < k) (hxy : x - y ≤ c)
    (hx : -M ≤ x * k ∧ x * k < M) (hy : -M ≤ y * k ∧ y * k < M) :
    ∃ u v, Op.mul.apply (.int x) (.int k) = some (.int u) ∧ Op.mul.apply (.int y) (.int k) = some (.int v) ∧
      u - v ≤ k * c := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  rw [Int.mul_comm x k, Int.mul_comm y k] at *
  exact wrap_mul_le hk hxy hx hy

/-- `mul x, 1` is `x` where `x` does not wrap, so a unit product stands for its factor. -/
theorem op_mul_one {x : Int} (hx : -M ≤ x ∧ x < M) :
    Op.mul.apply (.int x) (.int 1) = some (.int x) := by
  have h : Op.mul.apply (.int x) (.int 1) = some (.int (wrap (x * 1))) := rfl
  rw [h, Int.mul_one]
  simp only [wrap, M] at *
  congr 2
  omega

/-- A join's arm names a product by a constant: where the arm's factor is a constant step `s` from a factor whose
product it knows, and neither product wraps, the arm's product is the known one moved by `k * s`. -/
theorem carried_product {x s k : Int} (hx : -M ≤ k * x ∧ k * x < M) (hs : -M ≤ k * (x + s) ∧ k * (x + s) < M) :
    wrap (k * (x + s)) = wrap (k * x) + k * s := by
  rw [Int.mul_add] at *
  generalize k * x = a at *
  generalize k * s = b at *
  simp only [wrap, M] at *
  omega

/-- A join's arm names a sum whose operands' steps cancel: the sum is the one it knows, wrapped or not. -/
theorem balanced_sum (x y s : Int) : wrap (x + s + (y - s)) = wrap (x + y) := by
  congr 1
  omega

/-- A loop's pointer offset `p` gains `k * d` where its counter `i` loses `d`: their balanced sum stays `t`, so while
the counter is not negative the offset is at most `t`. -/
theorem balanced_offset {p i k t : Int} (hk : 0 < k) (ht : p + k * i = t) (hi : 0 ≤ i) : p ≤ t := by
  have := Int.mul_nonneg (Int.le_of_lt hk) hi
  omega

/-- A quotient `q` of `x ≥ 0` by a constant `k > 0`, against `x`: the product does not wrap where `x` does not. -/
theorem quotient_product {x k : Int} (hk : 0 < k) (hx : 0 ≤ x) (hr : x < M) :
    wrap (k * (x / k)) ≤ x ∧ x ≤ wrap (k * (x / k)) + (k - 1) := by
  have hd := Int.mul_ediv_add_emod x k
  have hm := Int.emod_nonneg x (by omega : k ≠ 0)
  have hl := Int.emod_lt_of_pos x hk
  have hq := Int.mul_nonneg (Int.le_of_lt hk) (Int.ediv_nonneg hx (Int.le_of_lt hk))
  generalize k * (x / k) = a at *
  generalize x % k = b at *
  simp only [wrap, M] at *
  omega

/-- The distance of an address `x` from the upper end `hi` is the one a program computes where it fits, also where `x` is
after `hi` and the distance is negative. -/
theorem end_distance {x hi : Int} (h : -M ≤ hi - x ∧ hi - x < M) : wrap (hi - x) = hi - x := by
  simp only [wrap, M] at *
  omega

/-- A step `s ≥ 0` from an address `a` goes to no address below it where the sum is an address. -/
theorem step_not_below {a s : Int} (ha : 0 ≤ a) (hs : 0 ≤ s) (h : a + s < 2 * M) : a ≤ (a + s) % (2 * M) := by
  rw [Int.emod_eq_of_lt (by omega) h]
  omega

/-- A step of at most the largest object `m` from an address `a` of an object of `size ≤ m` bytes at `lo`, or from at most
`2 * m` past its end, does not wrap around where the address space holds `4 * m` after `lo`. -/
theorem step_no_wrap {m lo size a s : Int} (hl : 0 ≤ lo) (hz : size ≤ m) (h : lo ≤ a ∧ a ≤ lo + size + 2 * m)
    (hs : 0 ≤ s ∧ s ≤ m) (room : lo + 4 * m < 2 * M) : lo ≤ (a + s) % (2 * M) := by
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- A quotient rounded towards 0 is at least 1 only where what was divided is not negative, so there the product of the
divisor and the quotient is at most what was divided. -/
theorem quotient_positive {x k : Int} (hk : 0 < k) (hq : 1 ≤ x.tdiv k) : 0 ≤ x ∧ k * x.tdiv k ≤ x := by
  have hx : 0 ≤ x := by
    apply Classical.byContradiction
    intro h
    have hn : (-x).tdiv k = -(x.tdiv k) := Int.neg_tdiv ..
    have := Int.tdiv_nonneg (by omega : 0 ≤ -x) (Int.le_of_lt hk)
    omega
  refine ⟨hx, ?_⟩
  have hd := Int.mul_tdiv_add_tmod x k
  have hm := Int.tmod_nonneg k hx
  omega

end SafeC.BoundsCore
