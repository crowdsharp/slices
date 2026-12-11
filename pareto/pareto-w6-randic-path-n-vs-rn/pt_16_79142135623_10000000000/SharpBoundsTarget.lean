import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Vertices n vs. Path Randić Index R(P_n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  6 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({6, 10, 16} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((n - 3 : ℕ) : ℝ) / 2 + Real.sqrt 2

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (16) (79142135623/10000000000) := by
  refine ⟨by norm_num,by norm_num,16,by simp,by norm_num,?_⟩
  have hr : (14142135623/10000000000 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  norm_num at * <;> linarith
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
