import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Non-Hirsch Polytope Dimension d vs. Certified Hirsch Diameter Excess Ratio (d + 1) / d (`pareto-santos-spindle-dimension-vs-hirsch-excess-ratio`):
    2D non-Hirsch polytope dimension d ∈ {20, 23, 43} vs. certified Hirsch excess ratio (d + 1) / d. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  20 ≤ x ∧ (44 : ℝ) / 43 ≤ y ∧
  ((43 ≤ x ∧ y ≤ (44 : ℝ) / 43) ∨
   (23 ≤ x ∧ y ≤ (24 : ℝ) / 23) ∨
   (20 ≤ x ∧ y ≤ (21 : ℝ) / 20))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred 20 (21 / 20) := by
  unfold pareto_pred
  exact ⟨by norm_num, by norm_num, Or.inr (Or.inr ⟨by norm_num, le_rfl⟩)⟩
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
