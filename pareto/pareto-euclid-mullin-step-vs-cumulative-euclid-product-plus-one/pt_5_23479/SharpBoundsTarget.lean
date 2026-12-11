import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Euclid–Mullin Iteration Depth k vs. Euclid Radical Witness 1 + ∏_{i=1}^k q_i (`pareto-euclid-mullin-step-vs-cumulative-euclid-product-plus-one`):
    2D prefix length k ∈ {3, 4, 5} vs. exact Euclid–Mullin candidate integer 1 + ∏_{i=1}^k q_i. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 43 ≤ y ∧
  ((3 ≤ x ∧ y ≤ 43) ∨ (4 ≤ x ∧ y ≤ 1807) ∨ (5 ≤ x ∧ y ≤ 23479))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (5) (23479) := by
  exact ⟨by norm_num, by norm_num, Or.inr (Or.inr ⟨le_rfl, le_rfl⟩)⟩
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
