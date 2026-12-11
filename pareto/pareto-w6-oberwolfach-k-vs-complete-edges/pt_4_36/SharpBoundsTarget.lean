import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — 2-Factor Multiplicity k vs. Complete-Graph Edge Count |E(K_{2k+1})| = k(2k + 1) (`pareto-w6-oberwolfach-k-vs-complete-edges`):
    2D multiplicity k ∈ {1, 2, 3, 4} vs. total edge count k(2k + 1). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 3 ≤ y ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ (k : ℝ) ≤ x ∧ y ≤ ((k * (2 * k + 1) : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (4) (36) := by
  refine ⟨by norm_num,by norm_num,4,by decide,by decide,?_,?_⟩ <;> norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
