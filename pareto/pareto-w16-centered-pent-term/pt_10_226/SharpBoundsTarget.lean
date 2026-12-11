import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. Term Centered Pentagonal Numbers C₅(n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (2 : ℝ) ≤ x ∧ (6 : ℝ) ≤ y ∧ ∃ n ∈ ({2, 5, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ (5 * (n : ℝ) * ((n : ℝ) - 1) / 2 + 1) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (10) (226) := by
  exact ⟨by norm_num,by norm_num,10,by simp,by norm_num,by norm_num⟩
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
