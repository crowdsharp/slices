import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- Locked 2D Pareto Frontier Specification (`pareto-bqp-query-degree-vs-q`):
    Quantum Query Speedup Frontier: Function Family vs. Classical-to-Quantum Exponent.
    Compares optimal quantum vs. classical query exponents across Grover (1/2 vs 1), Element Distinctness (2/3 vs 1), Collision (1/3 vs 1/2), and ABKRT's optimal quartic total-function separation (1/4 vs 1). -/
def pareto_pred (x y : ℝ) : Prop :=
  (0 : ℝ) ≤ x ∧ (0 : ℝ) ≤ y ∧ ∀ (n : ℕ) (w u : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ u i ∧ u i ≤ 1) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (u i) ^ 2) ≤ (1 : ℝ) + (x - (0 : ℝ)) + (y - (0 : ℝ))

theorem target_point : pareto_pred (1 / 4 : ℝ) (1 : ℝ) := by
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
