import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w11-prophet-cap-vs-ratio-base-14`): Future spike ceiling `H_cap` (larger covers heavier-tailed prizes above base `14`)
    vs. achievable prophet competitive ratio `c_pr` (higher is closer to omniscient prophet). -/
def pareto_pred (H_cap c_pr : ℝ) : Prop :=
  (14 : ℝ) < H_cap ∧ 0 < c_pr ∧ ∃ θ : ℝ,
    0 ≤ θ ∧ θ ≤ 1 ∧ ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      c_pr * ((14 : ℝ) + α * (H_cap - (14 : ℝ))) ≤ θ * (14 : ℝ) + (1 - θ) * α * H_cap

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (35) (5/8) := by
  refine ⟨by norm_num, by norm_num, (5/8 : ℝ), by norm_num, by norm_num, ?_⟩
  intro α _ _
  nlinarith only []

theorem upper_bound_for_any_valid_prophet_ratio (C : ℝ) (h : pareto_pred (35) C) :
    C ≤ (5/8 : ℝ) := by
  obtain ⟨_, _, θ, _, _, hθ⟩ := h
  have h0 := hθ 0 (by norm_num) (by norm_num)
  have h1 := hθ 1 (by norm_num) (by norm_num)
  norm_num at h0 h1
  linarith only [h0,h1]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.upper_bound_for_any_valid_prophet_ratio
