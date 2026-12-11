import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Total Variation Separation δ vs. Le Cam Quadratic Hellinger/Testing Affinity Ceiling 1 − δ² (`pareto-tv-distance-vs-le-cam-testing-affinity-ceiling`):
    2D total variation separation δ ∈ {1/2, 3/5, 4/5} vs. sharp squared Hellinger affinity ceiling 1 − δ². -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (1 : ℝ) / 2 ≤ x ∧ x ≤ 4 / 5 ∧ (9 : ℝ) / 25 ≤ y ∧
  1 - x ^ 2 ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (4/5) (9/25) := by
  norm_num [pareto_pred]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
