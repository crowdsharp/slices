import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — First Out-Neighborhood Size d₁ vs. Guaranteed Second Neighborhood ≥ 0.67815 d₁ (`pareto-w8-seymour-outdeg-vs-second-nbhd`):
    2D first out-degree d₁ vs. guaranteed second out-neighborhood size. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 ≤ y ∧ y ≤ (67815 / 100000) * x

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (10) (13563/2000) := by
  norm_num [pareto_pred]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
