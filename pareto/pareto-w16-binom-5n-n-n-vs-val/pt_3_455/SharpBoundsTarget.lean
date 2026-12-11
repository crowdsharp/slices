import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. C(5n, n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (1 : ℝ) ≤ x ∧ (5 : ℝ) ≤ y ∧ ∃ n ∈ ({1, 2, 3} : Finset ℕ), x ≤ (n : ℝ) ∧ (((Nat.choose (5 * n) n) : ℝ)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (3) (455) := by
  refine ⟨by norm_num,by norm_num,3,by simp,by norm_num,?_⟩
  norm_num [Nat.choose_eq_descFactorial_div_factorial]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
