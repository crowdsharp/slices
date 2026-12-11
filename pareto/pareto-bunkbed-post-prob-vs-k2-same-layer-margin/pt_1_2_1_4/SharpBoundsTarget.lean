import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Edge Retention Probability p vs. K₂ Bunkbed Same-Layer Percolation Margin p(1 − p) (`pareto-bunkbed-post-prob-vs-k2-same-layer-margin`):
    2D bond probability p ∈ {1/4, 1/3, 1/2} vs. exact K₂ bunkbed horizontal-minus-diagonal connection margin p(1 − p). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (1 : ℝ) / 4 ≤ x ∧ x ≤ 1 / 2 ∧ 0 < y ∧
  y ≤ x * (1 - x)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (1/2) (1/4) := by
  norm_num [pareto_pred]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
