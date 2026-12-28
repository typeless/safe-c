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

/-- A loop that adds a variable `s` to `p` and 1 to its counter `i` keeps `p - s * i`, whatever wraps on the way. -/
theorem variable_step (p s i : Int) :
    wrap (wrap (p + s) - wrap (s * (i + 1))) = wrap (p - wrap (s * i)) := by
  rw [Int.mul_add, Int.mul_one]
  generalize s * i = x
  simp only [wrap, M]
  omega

/-- Where the counter enters at 0, `p - s * i` enters at `p`. -/
theorem variable_step_enters {p s : Int} (hp : -M ≤ p ∧ p < M) : wrap (p - wrap (s * 0)) = p := by
  simp only [Int.mul_zero, wrap, M] at *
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

/-- Two products by the same factor `w ≥ 0`, where neither wraps, differ by at most the other factors' difference times
`w`: from `j ≤ h - 1`, row `j` of width `w` ends at or before the end of the `h` rows. -/
theorem product_row {a b c w : Int} (hw : 0 ≤ w) (hab : a - b ≤ c) (ha : -M ≤ a * w ∧ a * w < M)
    (hb : -M ≤ b * w ∧ b * w < M) : wrap (a * w) ≤ wrap (b * w) + c * w := by
  have h := Int.mul_le_mul_of_nonneg_right hab hw
  rw [Int.sub_mul] at h
  generalize a * w = x at *
  generalize b * w = y at *
  generalize c * w = z at *
  simp only [wrap, M] at *
  omega

/-- A product by a factor between 0 and one whose product fits below `m` fits there too. -/
theorem product_fits {a b w m : Int} (ha : 0 ≤ a) (hab : a ≤ b) (hw : 0 ≤ w) (hb : b * w ≤ m) :
    0 ≤ a * w ∧ a * w ≤ m :=
  ⟨Int.mul_nonneg ha hw, Int.le_trans (Int.mul_le_mul_of_nonneg_right hab hw) hb⟩

/-- The test `h ≤ m / w` shows that `h * w` is at most `m`. -/
theorem quotient_fits {h w m : Int} (hw : 0 < w) (hh : h ≤ m / w) : h * w ≤ m :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right hh (Int.le_of_lt hw)) (Int.ediv_mul_le m (by omega))

/-- An unsigned sum that is not below an operand did not wrap: the test `a + b < a`. -/
theorem sum_fits {a b m : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hbm : b < m) (ham : a < m) (h : a ≤ (a + b) % m) :
    a + b < m := by
  by_cases hs : a + b < m
  · exact hs
  · have he : (a + b) % m = a + b - m := by
      rw [← Int.sub_emod_right (a + b) m]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    omega

/-- A signed sum at least 0 with an operand at least 0 did not wrap: past `m` it is the sum less `2 * m`. -/
theorem signed_sum_fits {a b m s : Int} (ha : 0 ≤ a) (ham : a < m) (hb : -m ≤ b) (hbm : b < m) (hs : 0 ≤ s)
    (h : s = if a + b < m then a + b else a + b - 2 * m) : -m ≤ a + b ∧ a + b < m := by
  split at h <;> omega

/-- A product within a product: where neither wraps, the outer one is the product of all three factors, so it is one
product however it is grouped. -/
theorem product_expands {a b c : Int} (hi : -M ≤ a * b ∧ a * b < M) (ho : -M ≤ a * b * c ∧ a * b * c < M) :
    wrap (wrap (a * b) * c) = a * b * c := by
  have h : wrap (a * b) = a * b := by
    generalize a * b = x at *
    simp only [wrap, M] at *
    omega
  rw [h]
  generalize a * b * c = y at *
  simp only [wrap, M] at *
  omega

/-- A product whose factors are each between 0 and a factor of a product of at most `m`, where the factors left over are
at least 1, is at most `m`: its own operation does not wrap where the other's does not. -/
theorem monomial_fits {a b x y r m : Int} (ha : 0 ≤ a) (hab : a ≤ b) (hx : 0 ≤ x) (hxy : x ≤ y) (hr : 1 ≤ r)
    (h : b * y * r ≤ m) : 0 ≤ a * x ∧ a * x ≤ m := by
  have hax : a * x ≤ b * y := Int.mul_le_mul hab hxy hx (Int.le_trans ha hab)
  have hby : 0 ≤ b * y := Int.mul_nonneg (Int.le_trans ha hab) (Int.le_trans hx hxy)
  have hle : b * y * 1 ≤ b * y * r := Int.mul_le_mul_of_nonneg_left hr hby
  rw [Int.mul_one] at hle
  exact ⟨Int.mul_nonneg ha hx, by omega⟩

/-- Factors that may be below 0 are in both products, and their product `s` is at least 0: where the other factors `a` of
one are at most the others `b` of a product of at most `m`, the first product is at most `m` too. -/
theorem signed_part_fits {s a b m : Int} (hs : 0 ≤ s) (ha : 0 ≤ a) (hab : a ≤ b) (h : b * s ≤ m) :
    0 ≤ a * s ∧ a * s ≤ m :=
  product_fits ha hab hs h

/-- A factor that is another value plus a constant, in range, distributes over a product: rows of `w + 1` elements. -/
theorem shifted_factor {v x s c r : Int} (h : -M ≤ x + s ∧ x + s < M) (hv : v = wrap (x + s)) :
    c * (v * r) = c * (x * r) + c * s * r := by
  have e : wrap (x + s) = x + s := by
    simp only [wrap, M] at *
    omega
  rw [hv, e, Int.add_mul, Int.mul_add, Int.mul_assoc c s r]

/-- One factor `v` of a product replaced through a bound `v - w ≤ c`, where the product `r` of the others is at least 0:
`k` times the product is at most `k` times the new one and `k * c` times the others. -/
theorem row_step {k r v w c : Int} (hk : 0 ≤ k) (hr : 0 ≤ r) (h : v - w ≤ c) :
    k * (r * v) ≤ k * (r * w) + k * c * r := by
  have hs := Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg hk hr)
  rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc] at hs
  have he : k * r * c = k * c * r := by rw [Int.mul_assoc, Int.mul_comm r c, ← Int.mul_assoc]
  omega

/-- A product `m` of factors at least 0 is at most the end of a product of it and others that are at least 1. -/
theorem part_of_product {k m r h : Int} (hk : 0 < k) (hm : 0 ≤ m) (hr : 1 ≤ r) (hh : k * (m * r) ≤ h) :
    m ≤ h / k := by
  rw [Int.le_ediv_iff_mul_le hk, Int.mul_comm]
  have hle : m * 1 ≤ m * r := Int.mul_le_mul_of_nonneg_left hr hm
  rw [Int.mul_one] at hle
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hk)) hh

/-- A factor `v` at most `n` times a product `s` leaves the other factors `x` to the rest `y` of a product. -/
theorem factor_by_product {k n c v s x y : Int} (hk : 0 < k) (hx : 0 ≤ x) (hs : 0 ≤ s) (hv : v ≤ n * s)
    (h : k * n * x ≤ c * y) : k * (v * x) ≤ c * (s * y) := by
  have h1 : k * (v * x) ≤ k * (n * s * x) :=
    Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right hv hx) (Int.le_of_lt hk)
  have h2 : s * (k * n * x) ≤ s * (c * y) := Int.mul_le_mul_of_nonneg_left h hs
  have e1 : k * (n * s * x) = s * (k * n * x) := by ac_rfl
  have e2 : c * (s * y) = s * (c * y) := by ac_rfl
  omega

/-- A name `p` and the inverse `t - y` of the sum `t` that a loop keeps are the same number: both are in the range of a
type of `m` values, and `t` is `p + y` in that type. So `p` is replaced where `t - y` does not wrap, whether or not `p +
y` does. -/
theorem balanced_step {p t y lo m : Int} (hp : lo ≤ p ∧ p < lo + m) (hb : lo ≤ t - y ∧ t - y < lo + m)
    (hc : (t - (p + y)) % m = 0) : p = t - y := by
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hc
  have hm : 0 < m := by omega
  have h1 : m * k < m * 1 := by omega
  have h2 : m * (-1) < m * k := by omega
  have h3 := Int.lt_of_mul_lt_mul_left h1 (Int.le_of_lt hm)
  have h4 := Int.lt_of_mul_lt_mul_left h2 (Int.le_of_lt hm)
  have : k = 0 := by omega
  subst this
  omega

/-- `v` is at most `w + b`, and `n` times `w` at most `s + d`: a multiple of `v` is bounded by one of `s`. -/
theorem bound_by_multiple {k n v w s b d : Int} (hk : 0 ≤ k) (hn : 0 ≤ n) (hv : v ≤ w + b) (hs : n * w ≤ s + d) :
    k * n * v ≤ k * s + k * n * b + k * d := by
  have h1 := Int.mul_le_mul_of_nonneg_left hv (Int.mul_nonneg hk hn)
  have h2 := Int.mul_le_mul_of_nonneg_left hs hk
  rw [Int.mul_add] at h1 h2
  have e : k * n * w = k * (n * w) := Int.mul_assoc k n w
  omega

/-- The bounds `l` and `h` of a product of `n` by a constant `k` above 0, which does not wrap, are carried back to `n`:
`h / k` rounded down and `l / k` rounded up. -/
theorem factor_bounds {k n l h : Int} (hk : 0 < k) (hl : l ≤ k * n) (hh : k * n ≤ h) :
    -(-l / k) ≤ n ∧ n ≤ h / k := by
  constructor
  · have : -n ≤ -l / k := by
      rw [Int.le_ediv_iff_mul_le hk, Int.neg_mul, Int.mul_comm]
      omega
    omega
  · rw [Int.le_ediv_iff_mul_le hk, Int.mul_comm]
    exact hh

/-- The least value of a sum that does not wrap and the most the other operand can be give the least of an operand. -/
theorem sum_operand_least {t x y l h : Int} (ht : t = x + y) (hl : l ≤ t) (hh : y ≤ h) : l - h ≤ x := by
  omega

/-- `k` at least 0 times what a condition says is at most 0 is taken from `l`: what is left at most 0 bounds `l`. -/
theorem use_condition {k l p : Int} (hk : 0 ≤ k) (hp : p ≤ 0) (hr : l - k * p ≤ 0) : l ≤ 0 := by
  have h := Int.mul_le_mul_of_nonneg_left hp hk
  omega

/-- A value `y` that is `x` wrapped to `n` bits, signed or not, moved by `k` and wrapped to `m` bits, no more than
`n`, is `x + k` wrapped to `m` bits: wrapping twice is wrapping once. -/
theorem wrap_twice {x y k : Int} {m n : Nat} (h : m ≤ n) (hy : y % 2 ^ n = x % 2 ^ n) :
    (y + k) % 2 ^ m = (x + k) % 2 ^ m := by
  have hd : (2 : Int) ^ m ∣ 2 ^ n := by exact_mod_cast Nat.pow_dvd_pow 2 h
  rw [Int.add_emod, ← Int.emod_emod_of_dvd y hd, hy, Int.emod_emod_of_dvd x hd, ← Int.add_emod]

/-- With fewer bits in between it is not: 255 through a signed 8-bit value is 65535 in 16 bits, not 255. -/
theorem wrap_twice_needs_bits : ∃ x y : Int, y % 2 ^ 8 = x % 2 ^ 8 ∧ y % 2 ^ 16 ≠ x % 2 ^ 16 :=
  ⟨255, -1, by decide, by decide⟩

end SafeC.BoundsCore
