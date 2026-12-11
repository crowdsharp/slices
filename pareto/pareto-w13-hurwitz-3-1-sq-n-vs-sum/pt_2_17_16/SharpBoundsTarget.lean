import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Terms n vs. Hurwitz Zeta ζ(2, 1/3) Partial Sum -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (2 : ℝ) ≤ x ∧ (1 : ℝ) ≤ y ∧ ∃ n ∈ ({2, 5, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (((3 * k - 2) : ℝ) ^ 2)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (2) (17/16) := by
  refine ⟨by norm_num,by norm_num,2,by simp,by norm_num,?_⟩
  have h : Finset.Icc 1 (2:ℕ) = {1,2} := by decide
  rw [h]
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
