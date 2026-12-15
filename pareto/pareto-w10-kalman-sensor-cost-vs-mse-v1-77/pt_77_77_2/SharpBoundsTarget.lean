import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (v_aux mse_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w10-kalman-sensor-cost-vs-mse-v1-77`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w10-kalman-sensor-cost-vs-mse-v1-77`): Auxiliary sensor variance allowance `v_aux` (higher allows noisier/cheaper hardware)
    vs. achievable fused posterior variance `mse_c` (lower is sharper estimation) with primary variance `77`. -/
def pareto_pred (v_aux mse_c : ℝ) : Prop :=
  0 < v_aux ∧ 0 < mse_c ∧ ∃ w₁ w₂ : ℝ,
    w₁ + w₂ = 1 ∧ (77 : ℝ) * w₁ ^ 2 + v_aux * w₂ ^ 2 ≤ mse_c

theorem target_point : pareto_pred (77) (77/2) := by
  refine ⟨by norm_num, by norm_num, 1/2, 1/2, by norm_num, ?_⟩
  norm_num

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
