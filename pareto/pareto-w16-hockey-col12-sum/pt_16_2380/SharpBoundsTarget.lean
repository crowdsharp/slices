import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. Sum Col 12 -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (12 : ℝ) ≤ x ∧ (1 : ℝ) ≤ y ∧ ∃ n ∈ ({12, 14, 16} : Finset ℕ), x ≤ (n : ℝ) ∧ (∑ k ∈ Finset.Icc 12 n, ((Nat.choose k 12) : ℝ)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (16) (2380) := by
  refine ⟨by norm_num,by norm_num,16,by simp,by norm_num,?_⟩
  simp only [← Nat.cast_sum, Nat.sum_Icc_choose]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
