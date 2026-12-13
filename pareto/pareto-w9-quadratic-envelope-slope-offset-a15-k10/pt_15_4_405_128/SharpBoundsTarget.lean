import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w9-quadratic-envelope-slope-offset-a15-k10`): Affine upper envelope `(slope) u + offset` dominating
    concave gain `15 u - 10 u²` across all `u ≥ 0`. -/
def pareto_pred (slope offset : ℝ) : Prop :=
  0 ≤ slope ∧ 0 ≤ offset ∧ ∀ u : ℝ,
    0 ≤ u → (15 : ℝ) * u - (10 : ℝ) * (u ^ 2) ≤ slope * u + offset

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (15/4) (405/128) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro u _
  nlinarith only [sq_nonneg (u - (9/16 : ℝ))]

theorem lower_bound_for_any_valid_offset (C : ℝ) (h : pareto_pred (15/4) C) : (405/128 : ℝ) ≤ C := by
  have hval := h.2.2 (9/16 : ℝ) (by norm_num)
  norm_num at hval
  linarith only [hval]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.lower_bound_for_any_valid_offset
