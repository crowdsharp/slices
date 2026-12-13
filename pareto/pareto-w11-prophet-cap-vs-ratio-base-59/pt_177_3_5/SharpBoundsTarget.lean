import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w11-prophet-cap-vs-ratio-base-59`): Future spike ceiling `H_cap` (larger covers heavier-tailed prizes above base `59`)
    vs. achievable prophet competitive ratio `c_pr` (higher is closer to omniscient prophet). -/
def pareto_pred (H_cap c_pr : ℝ) : Prop :=
  (59 : ℝ) < H_cap ∧ 0 < c_pr ∧ ∃ θ : ℝ,
    0 ≤ θ ∧ θ ≤ 1 ∧ ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      c_pr * ((59 : ℝ) + α * (H_cap - (59 : ℝ))) ≤ θ * (59 : ℝ) + (1 - θ) * α * H_cap

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (177) (3 / 5) := by
  refine ⟨by norm_num, by norm_num, (3 / 5 : ℝ), by norm_num, by norm_num, ?_⟩
  intro α _ _
  exact le_of_eq (by ring)

theorem upper_bound_for_any_valid_ratio (C : ℝ) (h : pareto_pred (177) C) : C ≤ 3 / 5 := by
  obtain ⟨_, _, θ, _, _, hθ⟩ := h
  have h0 := hθ 0 (by norm_num) (by norm_num)
  have h1 := hθ 1 (by norm_num) (by norm_num)
  norm_num at h0 h1
  linarith only [h0,h1]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.upper_bound_for_any_valid_ratio
