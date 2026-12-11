import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Coupons n vs. E[T_n] -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (2 : ℝ) ≤ x ∧ (3 : ℝ) ≤ y ∧ ∃ n ∈ ({2, 5, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ ((n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (2) (3) := by
  refine ⟨by norm_num,by norm_num,2,by simp,by norm_num,?_⟩
  have h : Finset.Icc 1 (2:ℕ) = {1,2} := by decide
  rw [h]
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
