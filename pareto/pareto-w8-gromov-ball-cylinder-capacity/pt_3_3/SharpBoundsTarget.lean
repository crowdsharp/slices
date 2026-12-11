import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Cylinder Radius R vs. Maximal Symplectically Embeddable Ball Radius r ≤ R (`pareto-w8-gromov-ball-cylinder-capacity`):
    2D symplectic cylinder radius R vs. maximum embedded ball radius r ≤ R. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ y ≤ x

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (3) (3) := by norm_num [pareto_pred]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
