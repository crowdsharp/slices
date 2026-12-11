import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Planar Graph Order V vs. Euler Maximum Edge Count 3V − 6 (`pareto-w7-planar-vertices-vs-max-edges`):
    2D order V ≥ 3 vs. maximum simple planar edge count 3V − 6. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 3 ≤ y ∧ y ≤ 3 * x - 6

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (5) (9) := by
  norm_num [pareto_pred]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
