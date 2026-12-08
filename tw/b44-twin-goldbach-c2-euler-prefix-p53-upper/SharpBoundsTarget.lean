import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hardy–Littlewood Binary Goldbach Base Prefix 2 ∏_{3≤p≤53} (1 − 1/(p − 1)²) ≤ C (`2 * prod_{3 <= p <= 53 prime} (1 - 1 / (p - 1)^2) <= C  (27/20 -> sharp 1.3250743...)`). -/
def target_pred (C : ℝ) : Prop :=
  (2 : ℝ) * (((Finset.Icc 3 53).filter Nat.Prime).prod (fun p => (1 : ℝ) - 1 / (((p - 1 : ℕ) : ℝ) ^ 2))) ≤ C

theorem target_bound : target_pred (16213234917387714257/12235717237612216320) := by
  unfold target_pred
  rw [show (Finset.Icc 3 53).filter Nat.Prime = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53} by decide]
  norm_num [Finset.prod_insert]

end SharpBounds

#print axioms SharpBounds.target_bound
