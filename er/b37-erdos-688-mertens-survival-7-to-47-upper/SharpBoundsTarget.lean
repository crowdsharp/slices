import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SharpBounds

/-- Prime-Band Uncovered Survival Product ∏_{7≤p≤47} (1 − 1/p) ≤ C (`prod_{7 <= p <= 47 prime} (1 - 1 / p) <= C  (6019743744000 / 11573306655157 = 0.52014035...)`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 7 47).filter Nat.Prime).prod (fun p => (1 : ℝ) - 1 / (p : ℝ))) ≤ C

end SharpBounds

namespace SharpBounds
private theorem primesInRange :
    ((Finset.Icc 7 47).filter Nat.Prime) = ({7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} : Finset ℕ) := by
  decide +kernel

theorem target_bound : target_pred (6019743744000 / 11573306655157 : ℝ) := by
  unfold target_pred
  rw [primesInRange]
  norm_num [Finset.sum_insert, Finset.prod_insert]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
