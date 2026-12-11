import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Partial Mertens reciprocal prime sum up to `100`: `∑_{p ≤ 100} 1/p ≥ C` (`C ≈ 1.8028`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let N : ℕ := 100
  C ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

end SharpBounds

namespace SharpBounds

private def primesTo100 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
private theorem primeSet100 : (Finset.Icc 1 100).filter Nat.Prime = primesTo100 := by decide

theorem target_bound : target_pred (4156517583588203716343221884611037839/2305567963945518424753102147331756070) := by
  change _ ≤ ∑ p ∈ (Finset.Icc 1 100).filter Nat.Prime, (1:ℝ)/p
  rw [primeSet100]
  norm_num [primesTo100,Finset.sum_insert]

end SharpBounds

#print axioms SharpBounds.target_bound
