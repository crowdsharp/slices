import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.Divisors

namespace SharpBounds

/-- Exact divisor count of the highly composite number `60`: `d(60) ≥ C` (exact `12`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 60
  (∑ j ∈ Finset.range 3, (1 : ℕ)) = 3 ∧
  (C ≤ ((Nat.divisors n).card : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (12) := by
  constructor
  · decide
  · rw [show (Nat.divisors 60).card = 12 by decide]
    norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
