import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Divisors

namespace SharpBounds

/-- Normalized Titchmarsh Shifted-Prime Divisor Sum (1 / 100) ∑_{3≤p≤100 Prime} d(p − 1) ≥ C (159 / 100) (`(1 / 100) * sum_{3 <= p <= 100 prime} d(p - 1) >= C  (7/5 -> sharp 159/100)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 100).filter Nat.Prime).sum (fun p => (Nat.divisors (p - 1)).card) : ℕ) : ℝ) / 100

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (159/100) := by
  have hn : ((Finset.Icc 3 100).filter Nat.Prime).sum (fun p => (Nat.divisors (p-1)).card) = 159 := by decide +kernel
  unfold target_pred
  rw [hn]
  norm_num
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
