import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Pascal Row n vs. Chu–Vandermonde Squared Row Sum ∑ C(n, k)² = C(2n, n) (`pareto-chu-vandermonde-order-vs-squared-binomial-row-sum`):
    2D Pascal row index n ∈ {3, 4, 5} vs. exact Chu–Vandermonde central binomial sum C(2n, n). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 20 ≤ y ∧
  ∃ n : ℕ, 3 ≤ n ∧ n ≤ 5 ∧
    (n : ℝ) ≤ x ∧ y ≤ (Nat.choose (2 * n) n : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (5) (252) := by
  refine ⟨by norm_num, by norm_num, 5, by omega, by omega, by norm_num, ?_⟩
  have h : Nat.choose (2 * 5) 5 = 252 := by decide
  rw [h] <;> norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
