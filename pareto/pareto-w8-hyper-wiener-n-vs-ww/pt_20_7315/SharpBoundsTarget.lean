import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Vertices n vs. Path Hyper-Wiener Index WW(P_n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  6 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({6, 12, 20} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ (((n * (n ^ 2 - 1) * (n + 2)) / 24 : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (20) (7315) := by
  exact ⟨by norm_num,by norm_num,20,by simp,by norm_num,by norm_num⟩
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
