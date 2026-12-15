import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Order k vs. k-Bonacci Growth Root r_k -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 1.5 < y ∧ y < 2 ∧ ∃ k ∈ ({2, 4, 8} : Finset ℕ), (k : ℝ) ≤ x ∧ y ^ (k + 1) - 2 * y ^ k + 1 ≤ 0

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (4 : ℝ) (963780987741/500000000000 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, 4, by simp, by norm_num, ?_⟩
  norm_num

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
