import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Length n vs. 7^n Ambient Space -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (3 : ℝ) ≤ x ∧ (343 : ℝ) ≤ y ∧ ∃ n ∈ ({3, 6, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ ((7 : ℝ) ^ n) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (10) (282475249) := by
  refine ⟨by norm_num,by norm_num,10,by simp,by norm_num,?_⟩
  norm_num [Nat.choose_eq_descFactorial_div_factorial]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
