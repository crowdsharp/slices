import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Terms n vs. β_2(n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (2 : ℝ) ≤ x ∧ (0 : ℝ) ≤ y ∧ ∃ n ∈ ({2, 4, 6} : Finset ℕ), x ≤ (n : ℝ) ∧ (∑ k ∈ Finset.range n, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 2)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (6) (10956424/12006225) := by
  refine ⟨by norm_num,by norm_num,6,by simp,by norm_num,?_⟩
  have hi : Finset.range 6 = {0,1,2,3,4,5} := by decide
  rw [hi]
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
