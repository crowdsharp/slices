import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SharpBounds

/-- Certified lower bound `c` on `∑_{p ≤ 100} 1/p` (`≈ 1.80279`). -/
def target_pred (c : ℝ) : Prop :=
  0 < c ∧ c ≤ ∑ p ∈ (Finset.Icc 1 100).filter Nat.Prime, (p : ℝ)⁻¹

end SharpBounds

namespace SharpBounds
private theorem primesInRange :
    ((Finset.Icc 1 100).filter Nat.Prime) = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := by
  decide +kernel

theorem target_bound : target_pred (4156517583588203716343221884611037839 / 2305567963945518424753102147331756070 : ℝ) := by
  unfold target_pred
  rw [primesInRange]
  norm_num [Finset.sum_insert, Finset.prod_insert]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
