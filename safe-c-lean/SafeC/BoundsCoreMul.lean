-- The prover's `mul` rule over the core (core-language.md, increment 3, P1): a difference bound `x - y ≤ c`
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

end SafeC.BoundsCore
