import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w6-hypercube-d-vs-lap-tr2`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Dimension d vs. Hypercube Laplacian Squared Trace -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 1 ≤ y ∧ ∃ d ∈ ({4, 6, 8} : Finset ℕ), (d : ℝ) ≤ x ∧ y ≤ ((d * (d + 1) * 2 ^ d : ℕ) : ℝ)

theorem target_point : pareto_pred (8) (18432) := by
  exact ⟨by norm_num, by norm_num, 8, by decide, by norm_num, by norm_num⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
