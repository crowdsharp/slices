import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Dirichlet Imaginary Quadratic L-Value Lower Bound L(1, χ_{−7}) = π / √7 ≥ C (`C <= pi / sqrt(7)  (L(1, chi_{-7}) = 1.18741041...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r ∧ r ^ 2 = 7 → C * r ≤ Real.pi

theorem target_bound : target_pred (11874104117 / 10000000000) := by
  intro r hr
  have hbound : r ≤ (2.645751311065 : ℝ) := by nlinarith only [hr.2, hr.1, sq_nonneg (r - 2.645751311065)]
  exact (mul_le_mul_of_nonneg_left hbound (by norm_num)).trans
    ((by norm_num : (11874104117 / 10000000000 : ℝ) * 2.645751311065 ≤
      3.14159265358979323846).trans Real.pi_gt_d20.le)

#print axioms target_bound

end SharpBounds
