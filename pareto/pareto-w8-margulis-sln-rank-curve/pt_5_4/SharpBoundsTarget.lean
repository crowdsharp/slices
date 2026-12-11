import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Matrix Size n ≥ 3 vs. Real Rank n − 1 of SL_n(ℝ) (`pareto-w8-margulis-sln-rank-curve`):
    2D SL_n(ℝ) dimension n ≥ 3 vs. real rank n − 1. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 2 ≤ y ∧ y ≤ x - 1

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (5) (4) := by norm_num [pareto_pred]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
