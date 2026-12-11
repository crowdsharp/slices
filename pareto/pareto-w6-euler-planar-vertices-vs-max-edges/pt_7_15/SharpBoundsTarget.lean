import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Planar Vertex Count n vs. Maximum Simple Planar Edge Count 3n − 6 (`pareto-w6-euler-planar-vertices-vs-max-edges`):
    2D vertex count n ∈ {4, 5, 6, 7} vs. Euler planar edge ceiling 3n − 6. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 6 ≤ y ∧ y ≤ 3 * x - 6

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (7) (15) := by
  norm_num [pareto_pred]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
