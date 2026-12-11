import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Terms n vs. η₂(n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (2 : ℝ) ≤ x ∧ (0 : ℝ) ≤ y ∧ ∃ n ∈ ({2, 4, 6} : Finset ℕ), x ≤ (n : ℝ) ∧ (∑ k ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ (k - 1)) / ((k : ℝ) ^ 2)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (2) (3/4) := by
  refine ⟨by norm_num,by norm_num,2,by simp,by norm_num,?_⟩
  have hi : Finset.Icc 1 (2:ℕ) = {1,2} := by decide
  rw [hi]
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
