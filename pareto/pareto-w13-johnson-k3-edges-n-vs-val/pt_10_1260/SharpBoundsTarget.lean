import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Order n vs. Johnson Graph J(n, 3) Edge Count -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (4 : ℝ) ≤ x ∧ (6 : ℝ) ≤ y ∧ ∃ n ∈ ({4, 7, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ ((3 : ℝ) * ((n : ℝ) - 3) * ((Nat.choose n 3) : ℝ) / 2) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (10) (1260) := by
  exact ⟨by norm_num,by norm_num,10,by simp,by norm_num,by norm_num [Nat.choose_eq_descFactorial_div_factorial]⟩
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
