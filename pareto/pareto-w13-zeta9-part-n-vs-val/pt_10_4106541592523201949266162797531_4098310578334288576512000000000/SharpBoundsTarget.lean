import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Terms n vs. ζ_9(n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (2 : ℝ) ≤ x ∧ (1 : ℝ) ≤ y ∧ ∃ n ∈ ({2, 5, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 9)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (10) (4106541592523201949266162797531/4098310578334288576512000000000) := by
  refine ⟨by norm_num,by norm_num,10,by simp,by norm_num,?_⟩
  have h : Finset.Icc 1 (10:ℕ) = {1,2,3,4,5,6,7,8,9,10} := by decide
  rw [h]
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
