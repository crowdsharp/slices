import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Cycle Length 2k vs. Wiener Index k³ -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  8 ≤ x ∧ 1 ≤ y ∧ ∃ k ∈ ({4, 8, 12} : Finset ℕ), ((2 * k : ℕ) : ℝ) ≤ x ∧ y ≤ ((k ^ 3 : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (24) (1728) := by
  exact ⟨by norm_num,by norm_num,12,by simp,by norm_num,by norm_num⟩
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
