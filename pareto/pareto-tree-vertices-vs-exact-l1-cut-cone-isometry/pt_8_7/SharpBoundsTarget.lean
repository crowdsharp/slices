import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Weighted Tree Vertex Count n vs. Exact ℓ₁ Cut-Cone Isometric Dimension n − 1 (`pareto-tree-vertices-vs-exact-l1-cut-cone-isometry`):
    2D tree vertex count n ∈ {4, 6, 8} vs. exact distortion-1 ℓ₁ cut-coordinate dimension n − 1. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 3 ≤ y ∧
  ∃ k : ℕ, 2 ≤ k ∧ k ≤ 4 ∧
    x ≤ (2 * k : ℝ) ∧ ((2 * k - 1 : ℕ) : ℝ) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (8) (7) := by
  refine ⟨by norm_num,by norm_num,4,by decide,by decide,?_,?_⟩ <;> norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
