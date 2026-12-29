-- The prover's `stride` rule over the core (core-language.md): the offset of a loop's pointer is a value `b` the loop
-- does not change, plus `c`, plus a multiple of `k`. The edges into the loop's head prove it, and it lowers an upper
-- bound of the offset to one that the offset can reach. The offset is an unbounded number, as the model's pointer
-- arithmetic is; `counter_wraps` shows why an integer counter, whose sum may wrap, does not have the rule.
import SafeC.BoundsCoreCells

namespace SafeC.BoundsCore

/-- `x` is `b + c` plus a multiple of `k`. -/
def Stride (b c k x : Int) : Prop := (x - b - c) % k = 0

instance {b c k x : Int} : Decidable (Stride b c k x) := inferInstanceAs (Decidable (_ = _))

/-- An edge enters with `x` a constant from `b`, which its facts state from above and from below. -/
theorem Stride.enters {b c d k x : Int} (hu : x - b ≤ d) (hl : b - x ≤ -d) (hd : (d - c) % k = 0) :
    Stride b c k x := by
  have : x - b - c = d - c := by omega
  rw [Stride, this, hd]

/-- An edge goes back with `x'` a constant multiple of `k` from the offset `x` that has the stride. The distance is one
that facts state, so a sum that wrapped is not one of these. -/
theorem Stride.steps {b c d k x x' : Int} (h : Stride b c k x) (hu : x' - x ≤ d) (hl : x - x' ≤ -d)
    (hd : d % k = 0) : Stride b c k x' := by
  have : x' - b - c = (x - b - c) + d := by omega
  rw [Stride, this, Int.add_emod, h, hd]
  simp

/-- A stride of `k` is one of every divisor `j` of `k`, so a head may take what several ways back share. -/
theorem Stride.weaken {b c j k x : Int} (h : Stride b c k x) (hj : j ∣ k) : Stride b c j x :=
  Int.emod_eq_zero_of_dvd (Int.dvd_trans hj (Int.dvd_of_emod_eq_zero h))

/-- What the rule is for: an offset at most `n` from `b` is at most the last number up to `n` that has the stride. -/
theorem Stride.upper {b c k n x : Int} (hk : 0 < k) (h : Stride b c k x) (hn : x - b ≤ n) :
    x - b ≤ n - (n - c) % k := by
  have h1 := Int.mul_ediv_add_emod (x - b - c) k
  have h2 := Int.mul_ediv_add_emod (n - c) k
  rw [h, Int.add_zero] at h1
  have hq : (x - b - c) / k ≤ (n - c) / k := Int.ediv_le_ediv hk (by omega)
  have := Int.mul_le_mul_of_nonneg_left hq (Int.le_of_lt hk)
  omega

/-- An edge into a block that states a stride, where `x`, `b` and the offset there are functions of the state: the end of
the arm has the offset a constant from `b`, or a multiple of `k` from one that has the stride. -/
theorem Edge.stride {R : Rules} {fn : Fn} {e : Esc} {pred : Nat → Assn} {i j : Nat} {A : Assn} {c k : Int}
    {B X X' : St → Int} (hj : j < fn.blocks.length) (hp : pred j = fun st => Stride (B st) c k (X' st))
    (h : ∀ st, A st → ∃ d, (X' st - B st ≤ d ∧ B st - X' st ≤ -d ∧ (d - c) % k = 0) ∨
      (Stride (B st) c k (X st) ∧ X' st - X st ≤ d ∧ X st - X' st ≤ -d ∧ d % k = 0)) :
    Edge R fn e pred i j A :=
  .inr ⟨hj, fun st hA _ => by
    rw [hp]
    obtain ⟨d, ⟨hu, hl, hd⟩ | ⟨hs, hu, hl, hd⟩⟩ := h st hA
    · exact .enters hu hl hd
    · exact hs.steps hu hl hd⟩

/-! ## Each premise is needed -/

/-- An 8-bit counter that adds 3 from 0 is at 2 after it wraps, and 2 is not a multiple of 3. -/
theorem counter_wraps : Stride 0 0 3 255 ∧ ¬ Stride 0 0 3 ((255 + 3) % 256) := by decide

/-- A way back that is not a multiple of `k`, and one of two ways in that is not `c` from `b`. -/
theorem wrong_step : Stride 0 0 8 8 ∧ ¬ Stride 0 0 8 (8 + 9) := by decide

theorem wrong_entry : Stride 0 2 8 2 ∧ ¬ Stride 0 2 8 3 := by decide

/-- Without the stride the bound does not go down: 257 is at most 257, and not at most 250. -/
theorem no_stride : ∃ x : Int, x - 0 ≤ 257 ∧ ¬ x - 0 ≤ 257 - (257 - 2) % 8 := ⟨257, by decide, by decide⟩

end SafeC.BoundsCore
