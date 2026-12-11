import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Exact prime count `π(100) ≥ C` (exact `25`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let N : ℕ := 100
  C ≤ (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ)

end SharpBounds

namespace SharpBounds

private def primesTo100 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
private theorem primeSet100 : (Finset.Icc 1 100).filter Nat.Prime = primesTo100 := by decide

theorem target_bound : target_pred (25) := by
  change (25:ℝ) ≤ (((Finset.Icc 1 100).filter Nat.Prime).card : ℝ)
  norm_num [primeSet100, show primesTo100.card = 25 by decide]

end SharpBounds

#print axioms SharpBounds.target_bound
