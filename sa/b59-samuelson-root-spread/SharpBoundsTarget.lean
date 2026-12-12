import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Laguerre–Samuelson Real-Root Spread (`n = 3`):
    for any `3` reals `r`, `(r 0 - μ)² ≤ C² · ((1/3) ∑ (r_i - μ)²)` (exact `C = √(3 - 1)`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ r : Fin 3 → ℝ,
    let μ := (∑ i : Fin 3, r i) / (3 : ℝ)
    (r 0 - μ) ^ 2 ≤ C ^ 2 * ((∑ i : Fin 3, (r i - μ) ^ 2) / (3 : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (70710678118654753/50000000000000000) := by
  refine ⟨by norm_num,?_⟩
  intro r
  dsimp only
  have h : (r 0-(∑ i, r i)/(3:ℝ))^2 ≤
      (2:ℝ)*((∑ i, (r i-(∑ j, r j)/(3:ℝ))^2)/3) := by
    simp only [Fin.sum_univ_three]
    nlinarith only [sq_nonneg (r 1-r 2)]
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
