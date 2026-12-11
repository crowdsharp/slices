import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Summation Horizon n vs. r = 3 Hockey-Stick Tetrahedral Sum C(n + 1, 4) (`pareto-hockey-stick-horizon-vs-4simplex-figurate-sum`):
    2D upper horizon n ∈ {8, 9, 10} vs. exact r = 3 hockey-stick simplex sum C(n + 1, 4). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  8 ≤ x ∧ 126 ≤ y ∧
  ∃ n : ℕ, 8 ≤ n ∧ n ≤ 10 ∧
    (n : ℝ) ≤ x ∧ y ≤ (Nat.choose (n + 1) 4 : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (10) (330) := by
  refine ⟨by norm_num, by norm_num, 10, by omega, by omega, by norm_num, ?_⟩
  have h : Nat.choose (10+1) 4 = 330 := by decide
  norm_num [h]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
