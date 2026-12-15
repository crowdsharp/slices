import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Bloom Filter Optimal Hash Count k* = 25·ln 2 ≤ C (≈ 17.3287) (Optimal number of independent hash functions at 25 bits per key). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (25 : ℝ) * Real.log 2 ≤ C

theorem target_bound : target_pred (17329/1000) := by
  unfold target_pred
  linarith only [Real.log_two_lt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
