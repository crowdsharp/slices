import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Set Size n vs. Central Stirling S(n, 3) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  6 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({6, 8, 10} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ (((∑ j ∈ Finset.range 4, ((-1 : ℤ) ^ (3 - j)) * (Nat.choose 3 j : ℤ) * (j : ℤ) ^ n) / 6) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (10 : ℝ) (9330 : ℝ) := by
  refine ⟨by norm_num, by norm_num, 10, by simp, le_rfl, ?_⟩
  norm_num [Finset.sum_range_succ, Nat.choose, Nat.factorial]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
