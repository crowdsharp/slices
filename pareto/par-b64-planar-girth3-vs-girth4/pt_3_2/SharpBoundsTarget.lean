import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b64-planar-girth3-vs-girth4`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Planar Graph Edge Slope Frontier: General c₁ vs. Triangle-Free c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c1 ∧ 0 < c2 ∧
  (∀ V E F : ℝ, 3 ≤ V → V - E + F = 2 → 3 * F ≤ 2 * E → E ≤ c1 * V - 6) ∧
  (∀ V E F : ℝ, 3 ≤ V → V - E + F = 2 → 4 * F ≤ 2 * E → E ≤ c2 * V - 4)

theorem target_point : pareto_pred (3) (2) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro V E F hV hEuler hFaces
    linarith only [hEuler, hFaces]
  · intro V E F hV hEuler hFaces
    linarith only [hEuler, hFaces]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
