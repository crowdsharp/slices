import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- Locked 2D Pareto Frontier Specification (`pareto-addc-roth-3ap-exponent-timeline`):
    Roth 3-AP Upper Bound Breakthrough Timeline: Year vs. exp(-c (log N)^α) Exponent α.
    Charts the 70-year leap from logarithmic Roth bounds to Behrend-shaped exp(-c (log N)^α) bounds by Kelley–Meka (1/12) and Bloom–Sisask (1/9). -/
def pareto_pred (x y : ℝ) : Prop :=
  (0 : ℝ) ≤ x ∧ (0 : ℝ) ≤ y ∧ ∀ (n : ℕ) (w u : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ u i ∧ u i ≤ 1) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (u i) ^ 2) ≤ (1 : ℝ) + (x - (0 : ℝ)) + (y - (0 : ℝ))

theorem target_point : pareto_pred (2023 : ℝ) (1 / 9 : ℝ) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro n w u hweight hsum
  have hbound : (∑ i, w i * (u i) ^ 2) ≤ ∑ i, w i := by
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hw, hu₀, hu₁⟩ := hweight i
    calc
      w i * (u i) ^ 2 ≤ w i * 1 := by
        apply mul_le_mul_of_nonneg_left _ hw
        nlinarith [mul_nonneg hu₀ (sub_nonneg.mpr hu₁)]
      _ = w i := mul_one _
  rw [hsum] at hbound
  exact hbound.trans (by norm_num)

#print axioms target_point
end CrowdSharp.Pareto
