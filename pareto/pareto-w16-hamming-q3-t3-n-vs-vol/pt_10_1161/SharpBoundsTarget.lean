import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Length n vs. V_3(n,3) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (4 : ℝ) ≤ x ∧ (65 : ℝ) ≤ y ∧ ∃ n ∈ ({4, 7, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ (1 + (2 : ℝ) * (n : ℝ) + ((2 : ℝ) ^ 2) * ((Nat.choose n 2) : ℝ) + ((2 : ℝ) ^ 3) * ((Nat.choose n 3) : ℝ)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (10) (1161) := by
  refine ⟨by norm_num,by norm_num,10,by simp,by norm_num,?_⟩
  norm_num [Nat.choose_eq_descFactorial_div_factorial]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
