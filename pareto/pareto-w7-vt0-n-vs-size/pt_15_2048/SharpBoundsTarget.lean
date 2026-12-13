import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Block Length n vs. Deletion Code |VT₀(n)| -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  5 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({5, 10, 15} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ (((∑ d ∈ Finset.filter (fun d => d % 2 = 1) (Nat.divisors (n + 1)), Nat.totient d * 2 ^ ((n + 1) / d)) / (2 * (n + 1)) : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private theorem exactCount :
    ((∑ d ∈ (Nat.divisors (15+1)).filter (fun d => d % 2 = 1),
      Nat.totient d * 2 ^ ((15+1) / d)) / (2 * (15+1)) : ℕ) = 2048 := by
  decide +kernel

theorem target_point : pareto_pred (15 : ℝ) (2048 : ℝ) := by
  refine ⟨by norm_num, by norm_num, 15, by simp, le_rfl, ?_⟩
  exact_mod_cast exactCount.ge

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
