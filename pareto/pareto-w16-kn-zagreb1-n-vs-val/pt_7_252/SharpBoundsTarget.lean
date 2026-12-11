import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Order n vs. Complete Graph K_n First Zagreb Index M₁(K_n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (3 : ℝ) ≤ x ∧ (12 : ℝ) ≤ y ∧ ∃ n ∈ ({3, 5, 7} : Finset ℕ), x ≤ (n : ℝ) ∧ ((n : ℝ) * (((n : ℝ) - 1) ^ 2)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (7) (252) := by
  exact ⟨by norm_num,by norm_num,7,by simp,by norm_num,by norm_num⟩
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
