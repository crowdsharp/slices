import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w6-sunflower-uniformity-vs-3petal-threshold`) -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Set Uniformity w vs. Exact 3-Petal Sunflower Forcing Threshold f(w, 3) (`pareto-w6-sunflower-uniformity-vs-3petal-threshold`):
    2D uniformity w ∈ {1, 2, 3} vs. exact 3-petal sunflower threshold f(w, 3) ∈ {3, 7, 21}. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 3 ≤ y ∧ ((1 ≤ x ∧ y ≤ 3) ∨ (2 ≤ x ∧ y ≤ 7) ∨ (3 ≤ x ∧ y ≤ 21))

theorem target_point : pareto_pred (1) (3) := by
  norm_num [pareto_pred]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
