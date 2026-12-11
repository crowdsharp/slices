import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Affine Space Dimension n over 𝔽₃ vs. Exact Maximum 3-AP-Free Cap Set Size (`pareto-f3-affine-dimension-vs-exact-cap-set-maximum`):
    2D dimension n ∈ {2, 3, 4} over 𝔽₃ vs. exact maximum line-free cap set cardinality r₃(𝔽₃ⁿ). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 4 ≤ y ∧
  ((2 ≤ x ∧ y ≤ 4) ∨ (3 ≤ x ∧ y ≤ 9) ∨ (4 ≤ x ∧ y ≤ 20))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (4) (20) := by
  norm_num [pareto_pred]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
