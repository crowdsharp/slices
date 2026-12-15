import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w10-kalman-sensor-cost-vs-mse-v1-48`): Auxiliary sensor variance allowance `v_aux` (higher allows noisier/cheaper hardware)
    vs. achievable fused posterior variance `mse_c` (lower is sharper estimation) with primary variance `48`. -/
def pareto_pred (v_aux mse_c : ℝ) : Prop :=
  0 < v_aux ∧ 0 < mse_c ∧ ∃ w₁ w₂ : ℝ,
    w₁ + w₂ = 1 ∧ (48 : ℝ) * w₁ ^ 2 + v_aux * w₂ ^ 2 ≤ mse_c

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (36/1 : ℝ) (144/7 : ℝ) := by
  refine ⟨by norm_num, by norm_num, 3 / 7, 4 / 7, ?_, ?_⟩ <;> norm_num

theorem least_mse (y : ℝ) (h : pareto_pred (36/1 : ℝ) y) : (144/7 : ℝ) ≤ y := by
  obtain ⟨hx, hy, w₁, w₂, hw, hm⟩ := h
  rw [show w₂ = 1 - w₁ by linarith only [hw]] at hm
  nlinarith only [hm, sq_nonneg (w₁ - (3/7 : ℝ))]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point

#print axioms CrowdSharp.Pareto.least_mse
