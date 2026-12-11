import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. 2^(5n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (1 : ℝ) ≤ x ∧ (32 : ℝ) ≤ y ∧ ∃ n ∈ ({1, 2, 3} : Finset ℕ), x ≤ (n : ℝ) ∧ ((2 : ℝ) ^ (5 * n)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (3) (32768) := by
  refine ⟨by norm_num,by norm_num,3,by simp,by norm_num,?_⟩
  norm_num [Nat.choose_eq_descFactorial_div_factorial]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
