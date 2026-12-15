import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Bloom Filter Optimal Hash Count k* = 18·ln 2 ≤ C (≈ 12.4766) (Optimal number of independent hash functions at 18 bits per key). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (18 : ℝ) * Real.log 2 ≤ C

theorem target_bound : target_pred (12477/1000) := by
  unfold target_pred
  linarith only [Real.log_two_lt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
