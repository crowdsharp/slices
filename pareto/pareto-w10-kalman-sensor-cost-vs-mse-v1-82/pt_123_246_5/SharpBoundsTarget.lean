import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w10-kalman-sensor-cost-vs-mse-v1-82`): Auxiliary sensor variance allowance `v_aux` (higher allows noisier/cheaper hardware)
    vs. achievable fused posterior variance `mse_c` (lower is sharper estimation) with primary variance `82`. -/
def pareto_pred (v_aux mse_c : ℝ) : Prop :=
  0 < v_aux ∧ 0 < mse_c ∧ ∃ w₁ w₂ : ℝ,
    w₁ + w₂ = 1 ∧ (82 : ℝ) * w₁ ^ 2 + v_aux * w₂ ^ 2 ≤ mse_c

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (123) (246/5) := by
  exact ⟨by norm_num, by norm_num, 3/5, 2/5, by norm_num, by norm_num⟩

theorem lower_bound_for_any_valid_mse (C : ℝ) (h : pareto_pred (123) C) : (246/5 : ℝ) ≤ C := by
  obtain ⟨_, _, w₁, w₂, hw, he⟩ := h
  have hw₂ : w₂ = 1 - w₁ := by linarith only [hw]
  rw [hw₂] at he
  nlinarith only [he, sq_nonneg (w₁ - (3/5 : ℝ))]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.lower_bound_for_any_valid_mse
