import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Rounds k vs. Miller–Rabin Error Ceiling 4^{-k} -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 0 < y ∧ ∃ k ∈ ({2, 5, 10} : Finset ℕ), (k : ℝ) ≤ x ∧ ((1 : ℝ) / 4) ^ k ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (10) (1/1048576) := by
  exact ⟨by norm_num,by norm_num,10,by simp,by norm_num,by norm_num⟩
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
