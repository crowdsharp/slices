import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-tomaszewski-radius-vs-rademacher-mass/ -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Interval Half-Width Radius t vs. Rademacher Concentration Floor Pr[|∑ ε_i a_i| ≤ t] ≥ 1 − 1 / t² (`pareto-tomaszewski-radius-vs-rademacher-mass`):
    2D threshold radius t vs. certified central Rademacher probability floor y across t ∈ [5/4, 2]. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 < x ∧ 0 < y ∧
  ∃ t : ℝ, 5 / 4 ≤ t ∧ t ≤ 2 ∧
    t ≤ x ∧
    y ≤ 1 - 1 / (t ^ 2)

theorem target_point : pareto_pred (2) (3/4) := by
  exact ⟨by norm_num, by norm_num, 2, by norm_num, le_rfl, le_rfl, by norm_num⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
