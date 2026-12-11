import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Vars m vs. dim RM(3, m) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (4 : ℝ) ≤ x ∧ (15 : ℝ) ≤ y ∧ ∃ n ∈ ({4, 7, 11} : Finset ℕ), x ≤ (n : ℝ) ∧ (∑ i ∈ Finset.range (3 + 1), ((Nat.choose n i) : ℝ)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (11) (232) := by
  exact ⟨by norm_num,by norm_num,11,by simp,by norm_num,by norm_num [Finset.sum_range_succ,Nat.choose_eq_descFactorial_div_factorial]⟩
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
