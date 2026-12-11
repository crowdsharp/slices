import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace SharpBounds

/-- Selberg Λ²-sieve quadratic form minimum via Cauchy–Schwarz: `(∑ g_i y_i^2) * (∑ 1/g_i) ≥ C * (∑ y_i)^2` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (g y : Fin n → ℝ), (∀ i, 0 < g i) →
    C * (∑ i : Fin n, y i) ^ 2 ≤ (∑ i : Fin n, g i * (y i) ^ 2) * (∑ i : Fin n, 1 / g i)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  intro n g y hg
  rw [one_mul]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · intro i hi
    exact mul_nonneg (hg i).le (sq_nonneg _)
  · intro i hi
    exact one_div_nonneg.mpr (hg i).le
  · intro i hi
    field_simp [(hg i).ne'] <;> exact le_rfl

end SharpBounds

#print axioms SharpBounds.target_bound
