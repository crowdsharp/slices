import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Color Count r vs. Minimal Binary Hales–Jewett Cube Cardinality 2^{HJ(2, r)} = 2^r (`pareto-w6-hales-jewett-binary-colors-vs-cube`):
    2D color count r ∈ {2, 3, 4, 5} vs. minimal binary cube cardinality 2^r. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 4 ≤ y ∧ ∃ r : ℕ, 2 ≤ r ∧ r ≤ 5 ∧ (r : ℝ) ≤ x ∧ y ≤ ((2 ^ r : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (5) (32) := by
  refine ⟨by norm_num, by norm_num, 5, ?_⟩
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
