import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.Interval.Finset.Nat

namespace SharpBounds

/-- Abundancy index of `n = 12`: `(∑ d ∈ Nat.divisors 12, d) / 12 ≥ C` (exact `7/3`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 12
  C ≤ ((∑ d ∈ Nat.divisors n, d) : ℝ) / (n : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (7/3) := by
  change (7/3:ℝ) ≤ (∑ d ∈ Nat.divisors 12, (d:ℝ))/12
  rw [← Nat.cast_sum,show (∑ d ∈ Nat.divisors 12, d) = 28 by decide]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
