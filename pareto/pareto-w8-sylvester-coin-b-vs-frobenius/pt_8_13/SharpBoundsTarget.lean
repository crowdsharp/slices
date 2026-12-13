import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Second Coin b ≥ 4 (gcd(3, b) = 1) vs. Frobenius Number g(3, b) = 2b − 3 (`pareto-w8-sylvester-coin-b-vs-frobenius`):
    2D second coin b vs. exact Frobenius number g(3, b) = 2b − 3. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 0 ≤ y ∧ y ≤ 2 * x - 3

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

/-- Coins of denominations 3 and 8 have Frobenius number 13. -/
theorem frobeniusThreeEight : FrobeniusNumber 13 ({3,8} : Set ℕ) :=
  frobeniusNumber_pair (by decide : Nat.Coprime 3 8) (by decide) (by decide)

theorem target_point : pareto_pred (8 : ℝ) (13 : ℝ) := by
  norm_num [pareto_pred]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
