import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-tverberg-dimension-vs-centerpoint-depth/ -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Euclidean Dimension d vs. Rado Centerpoint Halfspace Depth Floor 1 / (d + 1) (`pareto-tverberg-dimension-vs-centerpoint-depth`):
    2D dimension d vs. guaranteed Rado centerpoint halfspace depth 1/(d + 1) frontier across 1 ≤ d ≤ 6. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 < y ∧
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ 6 ∧
    x ≤ (d : ℝ) ∧ y ≤ 1 / ((d : ℝ) + 1)

theorem target_point : pareto_pred (2) (1/3) := by
  exact ⟨by norm_num, by norm_num, 2, by decide, by decide, by norm_num, by norm_num⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
