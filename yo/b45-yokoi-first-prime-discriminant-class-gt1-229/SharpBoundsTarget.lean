import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Squarefree

namespace SharpBounds

/-- Smallest Yokoi Prime p = m² + 4 With Real Quadratic Class Number h(ℚ(√p)) > 1: p ≤ C (229 = 15² + 4, h = 3) (`min{p = m^2 + 4 prime (m odd) : exists reduced form (a >= 2, b, -c) of disc p} <= C  (365 -> sharp 229)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ m ∈ Finset.Icc 1 25, m % 2 = 1 ∧ Nat.Prime (m ^ 2 + 4) ∧ (∃ a ∈ Finset.Icc 2 20, ∃ b ∈ Finset.Icc 1 m, ∃ c ∈ Finset.Icc 1 20, b ^ 2 + 4 * a * c = m ^ 2 + 4 ∧ ((2 * a : ℤ) - (b : ℤ)) ^ 2 < ((m ^ 2 + 4 : ℕ) : ℤ) ∧ m ^ 2 + 4 < (2 * a + b) ^ 2) ∧ ((m ^ 2 + 4 : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (229 : ℝ) := by
  refine ⟨15,by norm_num,by norm_num,by norm_num,?_,by norm_num⟩
  exact ⟨3,by norm_num,11,by norm_num,9,by norm_num,by norm_num,by norm_num,by norm_num⟩
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
