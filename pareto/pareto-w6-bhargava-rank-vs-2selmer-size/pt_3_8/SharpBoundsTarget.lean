import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Mordell–Weil Rank r vs. Minimal 2-Selmer Group Cardinality 2^r (`pareto-w6-bhargava-rank-vs-2selmer-size`):
    2D rank r ∈ {0, 1, 2, 3} vs. minimal 2-Selmer size 2^r. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 ≤ x ∧ 1 ≤ y ∧ ∃ r : ℕ, r ≤ 3 ∧ (r : ℝ) ≤ x ∧ y ≤ ((2 ^ r : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (3) (8) := by
  refine ⟨by norm_num, by norm_num, 3, by decide, by norm_num, ?_⟩
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
