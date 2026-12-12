import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Laguerre–Samuelson Real-Root Spread (`n = 4`):
    for any `4` reals `r`, `(r 0 - μ)² ≤ C² · ((1/4) ∑ (r_i - μ)²)` (exact `C = √(4 - 1)`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ r : Fin 4 → ℝ,
    let μ := (∑ i : Fin 4, r i) / (4 : ℝ)
    (r 0 - μ) ^ 2 ≤ C ^ 2 * ((∑ i : Fin 4, (r i - μ) ^ 2) / (4 : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (17320508075688773/10000000000000000) := by
  refine ⟨by norm_num,?_⟩
  intro r
  dsimp only
  have h : (r 0-(∑ i, r i)/(4:ℝ))^2 ≤
      (3:ℝ)*((∑ i, (r i-(∑ j, r j)/(4:ℝ))^2)/4) := by
    simp only [Fin.sum_univ_four]
    nlinarith only [sq_nonneg (r 1-r 2), sq_nonneg (r 1-r 3), sq_nonneg (r 2-r 3)]
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
