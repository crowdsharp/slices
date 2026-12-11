import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Length n vs. V_2(n,3) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (4 : ℝ) ≤ x ∧ (15 : ℝ) ≤ y ∧ ∃ n ∈ ({4, 7, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ (1 + (1 : ℝ) * (n : ℝ) + ((1 : ℝ) ^ 2) * ((Nat.choose n 2) : ℝ) + ((1 : ℝ) ^ 3) * ((Nat.choose n 3) : ℝ)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (10) (176) := by
  refine ⟨by norm_num,by norm_num,10,by simp,by norm_num,?_⟩
  norm_num [Nat.choose_eq_descFactorial_div_factorial]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
