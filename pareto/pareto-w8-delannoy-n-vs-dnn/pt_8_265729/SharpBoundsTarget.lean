import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Grid n vs. Central Delannoy Number D(n, n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({3, 5, 8} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((∑ k ∈ Finset.range (n + 1), Nat.choose n k * Nat.choose n k * 2 ^ k : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (8) (265729) := by
  refine ⟨by norm_num,by norm_num,8,by simp,by norm_num,?_⟩
  exact_mod_cast (by decide : 265729 ≤ ∑ k ∈ Finset.range (8+1), Nat.choose 8 k * Nat.choose 8 k * 2 ^ k)
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
