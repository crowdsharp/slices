import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w9-cubic-young-fenchel-split-k68`): Cubic Young–Fenchel absorption trade-off
    `68 x y² ≤ alpha x³ + beta y³` for all `x, y ≥ 0`. -/
def pareto_pred (alpha beta : ℝ) : Prop :=
  0 < alpha ∧ 0 < beta ∧ ∀ x y : ℝ,
    0 ≤ x → 0 ≤ y → (68 : ℝ) * x * (y ^ 2) ≤ alpha * (x ^ 3) + beta * (y ^ 3)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (272/27) (68) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro x y hx hy
  have hsum : 0 ≤ x + 3 * y := by positivity
  have h := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 272/27)
    (sq_nonneg (x - (3 / 2) * y))) hsum
  nlinarith only [h]

theorem lower_bound_for_any_valid_offset (C : ℝ) (h : pareto_pred (272/27) C) : (68 : ℝ) ≤ C := by
  have hw := h.2.2 (3 / 2) 1 (by norm_num) (by norm_num)
  norm_num at hw
  linarith only [hw]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.lower_bound_for_any_valid_offset
