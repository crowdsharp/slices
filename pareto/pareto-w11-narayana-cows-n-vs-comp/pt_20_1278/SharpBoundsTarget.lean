import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Sum n vs. Narayana's Cows {1, 3}-Compositions -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  8 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({8, 14, 20} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((∑ b ∈ Finset.range (n / 3 + 1), Nat.choose (n - 2 * b) b : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (20) (1278) := by
  refine ⟨by norm_num,by norm_num,20,by simp,by norm_num,?_⟩
  exact_mod_cast (by decide : 1278 ≤ ∑ b ∈ Finset.range (20 / 3 + 1), Nat.choose (20 - 2 * b) b)
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
