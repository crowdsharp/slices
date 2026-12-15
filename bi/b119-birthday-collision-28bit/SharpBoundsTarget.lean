import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Birthday 50%-Collision Threshold for 28-Bit Hash √(2^{29} ln 2) ≤ C (≈ 19290.7) (50%-probability hash collision sample size for 28-bit digests). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  Real.sqrt (2 * ((2 : ℝ) ^ 28) * Real.log 2) ≤ C

theorem target_bound : target_pred (192907/10) := by
  unfold target_pred
  rw [Real.sqrt_le_iff]
  constructor
  · norm_num
  · norm_num
    linarith only [Real.log_two_lt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
