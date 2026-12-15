import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-lecam-bounded-ratio-tv-23-1` — Information Theory · f-Divergence Joint Range):
    Bounded-Likelihood Le Cam Triangular-to-TV Divergence Constant (Ratio Cap M = 23/1).
    Exact Le Cam triangular-discrimination to L¹ total-variation ratio under likelihood-ratio cap M = 23/1: sharp constant (M−1)/(M+1) = 11/12 vs. unrestricted Le Cam bound 1. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i ∧ (1 : ℝ) * p i ≤ (23 : ℝ) * q i ∧ (1 : ℝ) * q i ≤ (23 : ℝ) * p i) →
    (∑ i : Fin n, (p i - q i) ^ 2 / (p i + q i)) ≤ C * (∑ i : Fin n, |p i - q i|)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (11/12 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n p q h
  have term (i : Fin n) : (p i - q i)^2 / (p i + q i) ≤ (11/12 : ℝ) * |p i - q i| := by
    obtain ⟨hp, hq, hpq, hqp⟩ := h i
    have hdiff : |p i - q i| ≤ (11/12 : ℝ) * (p i + q i) := by
      rw [abs_le]
      constructor <;> linarith only [hpq, hqp]
    have multiplied := mul_le_mul_of_nonneg_right hdiff (abs_nonneg (p i - q i))
    apply (div_le_iff₀ (add_pos hp hq)).2
    rw [← sq_abs (p i - q i), pow_two]
    nlinarith only [multiplied]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => term i

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (11/12 : ℝ) ≤ C := by
  let p : Fin 2 → ℝ := ![23/24, 1/24]
  let q : Fin 2 → ℝ := ![1/24, 23/24]
  have hv := h.2 2 p q (by intro i; fin_cases i <;> norm_num [p,q])
  norm_num [p, q, Fin.sum_univ_two] at hv
  linarith only [hv]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
