import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. Σ σ_2(k) (Extended Window) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (3 : ℝ) ≤ x ∧ (16 : ℝ) ≤ y ∧ ∃ n ∈ ({3, 6, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ (∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Nat.divisors k, ((d : ℝ) ^ 2)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (10) (469) := by
  refine ⟨by norm_num,by norm_num,10,by simp,by norm_num,?_⟩
  simp only [← Nat.cast_pow, ← Nat.cast_sum]
  exact_mod_cast (show (∑ k ∈ Finset.Icc 1 (10:ℕ), ∑ d ∈ k.divisors, d^2) ≤ 469 by decide)
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
