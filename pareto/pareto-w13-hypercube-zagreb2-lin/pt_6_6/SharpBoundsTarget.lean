import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. Linear Floor n -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (2 : ℝ) ≤ x ∧ (2 : ℝ) ≤ y ∧ ∃ n ∈ ({2, 4, 6} : Finset ℕ), x ≤ (n : ℝ) ∧ ((n : ℝ)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (6) (6) := by
  exact ⟨by norm_num,by norm_num,6,by simp,by norm_num,by norm_num⟩
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
