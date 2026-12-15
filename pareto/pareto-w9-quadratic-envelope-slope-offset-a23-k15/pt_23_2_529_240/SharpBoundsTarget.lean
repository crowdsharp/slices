import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (slope offset : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w9-quadratic-envelope-slope-offset-a23-k15`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w9-quadratic-envelope-slope-offset-a23-k15`): Affine upper envelope `(slope) u + offset` dominating
    concave gain `23 u - 15 u²` across all `u ≥ 0`. -/
def pareto_pred (slope offset : ℝ) : Prop :=
  0 ≤ slope ∧ 0 ≤ offset ∧ ∀ u : ℝ,
    0 ≤ u → (23 : ℝ) * u - (15 : ℝ) * (u ^ 2) ≤ slope * u + offset

theorem target_point : pareto_pred (23/2) (529/240) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro u _
  nlinarith only [sq_nonneg (u - (23/60 : ℝ))]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
