import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Order n vs. Wheel Graph W_n Second Zagreb Index M₂(W_n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (3 : ℝ) ≤ x ∧ (54 : ℝ) ≤ y ∧ ∃ n ∈ ({3, 6, 9} : Finset ℕ), x ≤ (n : ℝ) ∧ (3 * (n : ℝ) * ((n : ℝ) + 3)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (9) (324) := by
  exact ⟨by norm_num,by norm_num,9,by simp,by norm_num,by norm_num⟩
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
