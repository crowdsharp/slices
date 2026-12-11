import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — 2×2 Nilpotent Numerical Radius r vs. Exact Crouzeix Operator Norm 2r (`pareto-crouzeix-nilpotent-radius-vs-spectral-norm-doubling`):
    2D numerical radius r ∈ {1, 2, 3} vs. exact 2×2 Jordan nilpotent spectral norm 2r. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 2 ≤ y ∧
  ∃ r : ℕ, 1 ≤ r ∧ r ≤ 3 ∧
    (r : ℝ) ≤ x ∧ y ≤ (2 * r : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (3) (6) := by
  refine ⟨by norm_num, by norm_num, 3, ?_⟩
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
