import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Matrix Order n vs. Dittert's Mass-n Barycenter Maximum 2 − n! / nⁿ (`pareto-dittert-dimension-vs-barycenter-functional-cap`):
    2D matrix dimension n vs. exact Dittert global maximum 2 − n! / n^n across 2 ≤ n ≤ 6. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 1 < y ∧ y < 2 ∧
  ∃ n : ℕ, 2 ≤ n ∧ n ≤ 6 ∧
    x ≤ (n : ℝ) ∧
    (2 : ℝ) - (Nat.factorial n : ℝ) / ((n : ℝ) ^ n) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (6) (643/324) := by
  refine ⟨by norm_num,by norm_num,by norm_num,6,?_⟩
  norm_num [Nat.factorial]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
