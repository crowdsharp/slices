import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale k vs. Scaled Cantelli Tail 1/(1 + 4k²) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (1 : ℝ) ≤ x ∧ (0 : ℝ) ≤ y ∧ ∃ n ∈ ({1, 2, 5} : Finset ℕ), x ≤ (n : ℝ) ∧ ((1 : ℝ) / (1 + 4 * ((n : ℝ) ^ 2))) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (5) (1/101) := by
  refine ⟨by norm_num, by norm_num, 5, by simp, by norm_num, by norm_num⟩
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
