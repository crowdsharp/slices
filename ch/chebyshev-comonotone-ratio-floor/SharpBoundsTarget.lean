import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Chebyshev Comonotone Mean-Product Floor ((1/m) ∑ a_i b_i ≥ C · ((1/m) ∑ a_i)((1/m) ∑ b_i)) (`chebyshev-comonotone-ratio-floor`):
    Exact sharp constant C = 1 in Chebyshev's sum inequality for comonotone non-negative sequences. -/
def ChebyshevComonotoneRatioFloorBound (C : ℝ) : Prop :=
  ∀ (m : ℕ) (a b : Fin m → ℝ),
    1 ≤ m →
    (∀ i : Fin m, 0 ≤ a i ∧ 0 ≤ b i) →
    (∀ i j : Fin m, i ≤ j → a i ≤ a j ∧ b i ≤ b j) →
    C * ((∑ i : Fin m, a i) * (∑ i : Fin m, b i)) ≤ (m : ℝ) * (∑ i : Fin m, a i * b i)

end SharpBounds

namespace SharpBounds
theorem target_bound : ChebyshevComonotoneRatioFloorBound (1) := by
  intro m a b hm hp h
  rw [one_mul]
  have ha : Monotone a := fun i j hij => (h i j hij).1
  have hb : Monotone b := fun i j hij => (h i j hij).2
  simpa using (ha.monovary hb).sum_mul_sum_le_card_mul_sum
end SharpBounds

#print axioms SharpBounds.target_bound
