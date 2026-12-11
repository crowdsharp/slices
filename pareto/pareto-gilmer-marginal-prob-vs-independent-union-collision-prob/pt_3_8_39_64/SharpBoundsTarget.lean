import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Marginal Element Frequency p vs. Independent Union-Closed Pairwise Probability 2p − p² (`pareto-gilmer-marginal-prob-vs-independent-union-collision-prob`):
    2D marginal frequency p ∈ {1/4, (3−√5)/2, 1/2} vs. independent union frequency 2p − p². -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (1 : ℝ) / 4 ≤ x ∧ x ≤ 1 / 2 ∧ (7 : ℝ) / 16 ≤ y ∧
  y ≤ 2 * x - x ^ 2

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (3/8) (39/64) := by norm_num [pareto_pred]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
