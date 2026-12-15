import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Bloom Filter Optimal Hash Count k* = 21·ln 2 ≤ C (≈ 14.5561) (Optimal number of independent hash functions at 21 bits per key). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (21 : ℝ) * Real.log 2 ≤ C

theorem target_bound : target_pred (14557/1000) := by
  unfold target_pred
  linarith only [Real.log_two_lt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
