import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.Basic

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Matrix Order n vs. Van der Waerden Doubly-Stochastic Permanent Floor n! / nⁿ (`pareto-matrix-order-vs-van-der-waerden-permanent-floor`):
    2D doubly-stochastic order n ∈ {2, 3, 4} vs. exact Van der Waerden permanent minimum n! / n^n. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ x ≤ 4 ∧ (3 : ℝ) / 32 ≤ y ∧
  ∃ n : ℕ, 2 ≤ n ∧ n ≤ 4 ∧
    x ≤ (n : ℝ) ∧ y ≤ (Nat.factorial n : ℝ) / ((n : ℝ) ^ n)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (4) (3/32) := by
  refine ⟨by norm_num, le_rfl, le_rfl, 4, ?_⟩
  norm_num [Nat.factorial_succ]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
