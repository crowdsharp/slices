import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (r_pen val_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w9-lqr-effort-vs-value-p20-a4`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w9-lqr-effort-vs-value-p20-a4`): Control-effort penalty `r_pen` (lower is cheaper actuator weight)
    vs. guaranteed quadratic Bellman value floor `val_c` (higher is tighter cost certificate). -/
def pareto_pred (r_pen val_c : ℝ) : Prop :=
  0 < r_pen ∧ 0 < val_c ∧ ∀ x u : ℝ,
    val_c * (x ^ 2) ≤ r_pen * (u ^ 2) + (20 : ℝ) * ((4 : ℝ) * x + u) ^ 2

theorem target_point : pareto_pred (1) (320/21) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro x u
  nlinarith only [sq_nonneg (u + (80/21 : ℝ) * x)]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
