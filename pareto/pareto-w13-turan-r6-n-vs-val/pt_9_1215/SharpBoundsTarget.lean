import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Order n vs. Complete 6-Partite Turán Edges t₆(6n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (3 : ℝ) ≤ x ∧ (135 : ℝ) ≤ y ∧ ∃ n ∈ ({3, 6, 9} : Finset ℕ), x ≤ (n : ℝ) ∧ (15 * ((n : ℝ) ^ 2)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (9) (1215) := by
  exact ⟨by norm_num,by norm_num,9,by simp,by norm_num,by norm_num⟩
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
