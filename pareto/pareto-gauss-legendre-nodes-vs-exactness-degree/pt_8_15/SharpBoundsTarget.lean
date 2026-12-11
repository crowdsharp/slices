import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-gauss-legendre-nodes-vs-exactness-degree/ -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Gauss–Legendre Quadrature Node Count n vs. Maximum Exact Polynomial Degree 2n − 1 (`pareto-gauss-legendre-nodes-vs-exactness-degree`):
    2D node budget n vs. exact Gauss–Legendre polynomial degree 2n − 1 across 1 ≤ n ≤ 8. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 1 ≤ y ∧
  ∃ n : ℕ, 1 ≤ n ∧ n ≤ 8 ∧
    (n : ℝ) ≤ x ∧
    y ≤ ((2 * n - 1 : ℕ) : ℝ)

theorem target_point : pareto_pred (8) (15) := by
  exact ⟨by norm_num, by norm_num, 8, by decide, by decide, by norm_num, by norm_num⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
