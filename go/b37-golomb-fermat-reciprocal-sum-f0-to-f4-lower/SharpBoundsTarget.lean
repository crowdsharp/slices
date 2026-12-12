import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Golomb Fermat-Prime Reciprocal Sum Prefix ∑_{n=0}^4 1 / (2^{2ⁿ} + 1) ≥ C (`sum_{n=0}^4 1 / (2^(2^n) + 1) >= C  (2560071829 / 4294967295 = 0.59606317...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.range 5).sum (fun n => (1 : ℝ) / ((2 ^ (2 ^ n) + 1 : ℕ) : ℝ)))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (2560071829/4294967295) := by
  unfold target_pred
  norm_num [Finset.sum_range_succ]

end SharpBounds

#print axioms SharpBounds.target_bound
