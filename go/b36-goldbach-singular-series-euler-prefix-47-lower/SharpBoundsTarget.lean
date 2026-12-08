import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Truncated Goldbach / Twin-Prime Euler Product 2 ∏_{3≤p≤47} (1 − 1/(p−1)²) ≥ C (`C <= 2 * prod_{3 <= p <= 47 prime} (1 - 1 / (p - 1)^2)  (1.32556456...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ 2 * (((Finset.Icc 3 47).filter Nat.Prime).prod (fun p => (1 : ℝ) - 1 / (((p : ℝ) - 1) ^ 2)))

theorem target_bound : target_pred (3041106216468949733/2294196982052290560) := by
  unfold target_pred
  rw [show (Finset.Icc 3 47).filter Nat.Prime = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} by decide]
  norm_num [Finset.prod_insert]

end SharpBounds

#print axioms SharpBounds.target_bound
