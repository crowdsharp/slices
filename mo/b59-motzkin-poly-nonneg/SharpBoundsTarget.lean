import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Motzkin's Non-SOS Nonnegative Polynomial (1967):
    for all `x, y ∈ ℝ`, `C ≤ x⁴ y² + x² y⁴ - 3 x² y² + 1` (exact `C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x y : ℝ, C ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (0 : ℝ) := by

  intro x y
  let a := |x*y|
  have ha : 0 ≤ a := abs_nonneg _
  have ha2 : a^2 = x^2*y^2 := by
    dsimp [a]
    rw [sq_abs, mul_pow]
  have hxy : 2*a ≤ x^2+y^2 := by
    dsimp [a]
    rw [abs_mul]
    nlinarith only [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]
  have hmul := mul_nonneg (sub_nonneg.mpr hxy) (sq_nonneg a)
  have hfac : 0 ≤ (a-1)^2*(2*a+1) := mul_nonneg (sq_nonneg _) (by linarith)
  calc
    _ = (x^2+y^2-2*a)*a^2 + (a-1)^2*(2*a+1) := by
      linear_combination -(x^2+y^2-3)*ha2
    _ ≥ 0 := add_nonneg hmul hfac

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
