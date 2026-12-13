import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w7-turan-n-vs-edges-r3`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Vertices n vs. Triangle-Free K₄-Free Turán Edges e(T(n,3)) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  9 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({9, 15, 24} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ (((2 * n ^ 2) / 6 : ℕ) : ℝ)

theorem target_point : pareto_pred (24) (192) := by
  exact ⟨by norm_num, by norm_num, 24, by decide, by norm_num, by norm_num⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
