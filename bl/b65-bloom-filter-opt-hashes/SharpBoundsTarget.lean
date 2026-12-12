import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SharpBounds

/-- Bloom filter optimal hash ratio `ln 2 ≥ C` (`≈ 0.693147`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → C * b ≤ b * Real.log 2

end SharpBounds

namespace SharpBounds

private theorem l2_1 : ((693147180559945309:ℝ)/1000000000000000000) ≤ Real.log ((2:ℝ)/1) ∧
    Real.log ((2:ℝ)/1) ≤ ((69314718055994531:ℝ)/100000000000000000) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1:ℝ)/2) (by norm_num) 72
  norm_num [Finset.sum_range_succ] at h
  rw [abs_le] at h

  have he : Real.log (1/2:ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [he] at h
  norm_num
  constructor <;> linarith only [h.1,h.2]

theorem target_bound : target_pred (693147180559945309/1000000000000000000) := by
  intro b hb
  rw [mul_comm b (Real.log 2)]
  exact mul_le_mul_of_nonneg_right (by simpa using l2_1.1) hb.le

end SharpBounds

#print axioms SharpBounds.target_bound
