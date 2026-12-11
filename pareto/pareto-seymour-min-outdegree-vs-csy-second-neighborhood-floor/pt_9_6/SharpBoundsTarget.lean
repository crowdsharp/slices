import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Digraph Minimum Out-Degree δ⁺ vs. Chen–Shen–Yuster Guaranteed Second-Out-Neighborhood Floor (`pareto-seymour-min-outdegree-vs-csy-second-neighborhood-floor`):
    2D oriented-graph minimum out-degree δ⁺ ∈ {3, 6, 9} vs. Chen–Shen–Yuster certified |N⁺⁺(v)| integer floor. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 2 ≤ y ∧
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧
    (3 * k : ℝ) ≤ x ∧ y ≤ (2 * k : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (9) (6) := by
  refine ⟨by norm_num, by norm_num, 3, ?_⟩
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
