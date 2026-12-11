import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Discrete Fejér Pair-Correlation Weight (1/10) ∑_{k=−9}^{9} (1 − |k|/10)² ≤ C (`(1/10) * sum_{k=-9..9} (1 - |k|/10)^2 <= C  (7/10 = 0.70 -> sharp 67/100 = 2/3 + 1/300)`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc (-9 : ℤ) 9).sum (fun k => ((10 - (k.natAbs : ℝ)) ^ 2) / 1000))) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (67/100) := by
  unfold target_pred
  rw [show Finset.Icc (-9:ℤ) 9 = {-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9} by decide +kernel]
  norm_num [Finset.sum_insert]
end SharpBounds

#print axioms SharpBounds.target_bound
