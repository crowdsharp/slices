import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Bloom Filter Optimal Hash Count k* = 26·ln 2 ≤ C (≈ 18.0218) (Optimal number of independent hash functions at 26 bits per key). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (26 : ℝ) * Real.log 2 ≤ C

theorem target_bound : target_pred (18022/1000) := by
  unfold target_pred
  linarith only [Real.log_two_lt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
