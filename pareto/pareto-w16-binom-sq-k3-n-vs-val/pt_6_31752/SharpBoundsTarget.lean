import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. Weighted Binomial² -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (2 : ℝ) ≤ x ∧ (12 : ℝ) ≤ y ∧ ∃ n ∈ ({2, 4, 6} : Finset ℕ), x ≤ (n : ℝ) ∧ (∑ k ∈ Finset.range (n + 1), ((k : ℝ) ^ 3) * (((Nat.choose n k) : ℝ) ^ 2)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (6) (31752) := by
  refine ⟨by norm_num,by norm_num,6,by simp,by norm_num,?_⟩
  have h : Finset.range 7 = {0,1,2,3,4,5,6} := by decide
  rw [h]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
