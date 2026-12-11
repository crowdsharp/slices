import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Odd Cycle Order 2k + 1 vs. Exact Max-Cut Edge Fraction 2k / (2k + 1) (`pareto-odd-cycle-order-vs-maxcut-bipartite-edge-fraction`):
    2D odd-cycle order 2k + 1 vs. exact integral Max-Cut fraction 2k / (2k + 1) across k ∈ {1, 2, 3}. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ (2 : ℝ) / 3 ≤ y ∧ y < 1 ∧
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧
    ((2 * k + 1 : ℕ) : ℝ) ≤ x ∧ y ≤ ((2 * k : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (7) (6 / 7) := by
  refine ⟨by norm_num, by norm_num, by norm_num, 3, ?_⟩
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
