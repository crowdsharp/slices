import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Order n vs. Fourth-Power Binomial Sum b_n -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({3, 5, 8} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 4 : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (5) (21252) := by
  refine ⟨by norm_num,by norm_num,5,by simp,by norm_num,?_⟩
  exact_mod_cast (by decide : 21252 ≤ ∑ k ∈ Finset.range (5+1), (Nat.choose 5 k)^4)
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
