import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Hadamard Index k vs. Total Orthogonal ±1 Entries (4k)² = 16 k² (`pareto-w6-hadamard-k-vs-matrix-entries`):
    2D index k ∈ {1, 2, 3, 4} vs. total ±1 entries 16 k². -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 16 ≤ y ∧ y ≤ 16 * x ^ 2

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (5) (400) := by norm_num [pareto_pred]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
