import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w9-cubic-young-fenchel-split-k55`): Cubic Young–Fenchel absorption trade-off
    `55 x y² ≤ alpha x³ + beta y³` for all `x, y ≥ 0`. -/
def pareto_pred (alpha beta : ℝ) : Prop :=
  0 < alpha ∧ 0 < beta ∧ ∀ x y : ℝ,
    0 ≤ x → 0 ≤ y → (55 : ℝ) * x * (y ^ 2) ≤ alpha * (x ^ 3) + beta * (y ^ 3)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (165/16) (440/9) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro x y hx hy
  have hs : 0 ≤ y + (3/8 : ℝ)*x :=
    add_nonneg hy (mul_nonneg (by norm_num) hx)
  have h := mul_nonneg (sq_nonneg (y - (3/4 : ℝ)*x)) hs
  nlinarith only [h]

theorem lower_bound_for_any_valid_cubic_weight (C : ℝ) (hc : pareto_pred (165/16) C) :
    (440/9 : ℝ) ≤ C := by
  have h := hc.2.2 1 (3/4 : ℝ) (by norm_num) (by norm_num)
  norm_num at h
  linarith only [h]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.lower_bound_for_any_valid_cubic_weight
