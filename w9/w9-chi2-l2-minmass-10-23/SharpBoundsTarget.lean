import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-chi2-l2-minmass-10-23` — Information Theory · Pearson χ² Bounds):
    Pearson χ²-to-ℓ² Divergence Envelope Under Reference Mass Floor q_min = 10/23.
    Exact Pearson χ²-to-squared-ℓ² multiplier when every reference coordinate satisfies q_i ≥ 10/23: sharp factor 1/α = 23/10. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, ((10 : ℝ) / (23 : ℝ)) ≤ q i) →
    (∑ i : Fin n, (p i - q i) ^ 2 / q i) ≤ C * (∑ i : Fin n, (p i - q i) ^ 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (23/10 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n p q hq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hqi := hq i
  have hpos : 0 < q i := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10/23) hqi
  apply (div_le_iff₀ hpos).2
  have hm := mul_le_mul_of_nonneg_left hqi
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 23/10) (sq_nonneg (p i - q i)))
  nlinarith only [hm]

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (23/10 : ℝ) ≤ C := by
  have hw := h.2 1 (fun _ => (33/23 : ℝ)) (fun _ => (10/23 : ℝ)) (by intro i; norm_num)
  norm_num [Fin.sum_univ_one] at hw
  exact hw

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
