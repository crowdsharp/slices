import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Length n vs. 111-Avoiding Binary Strings -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  5 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({5, 10, 15} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((∑ b ∈ Finset.range ((n + 1) / 2 + 1), ∑ c ∈ Finset.range ((n + 1 - 2 * b) / 3 + 1), Nat.choose (n + 1 - b - 2 * c) b * Nat.choose (n + 1 - 2 * b - 2 * c) c : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (15) (10609) := by
  refine ⟨by norm_num,by norm_num,15,by simp,by norm_num,?_⟩
  exact_mod_cast (by decide +kernel : 10609 ≤ ∑ b ∈ Finset.range ((15 + 1) / 2 + 1), ∑ c ∈ Finset.range ((15 + 1 - 2 * b) / 3 + 1), Nat.choose (15 + 1 - b - 2 * c) b * Nat.choose (15 + 1 - 2 * b - 2 * c) c)
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
