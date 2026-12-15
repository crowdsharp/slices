import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Bloom Filter Optimal Hash Count k* = 27·ln 2 ≤ C (≈ 18.7150) (Optimal number of independent hash functions at 27 bits per key). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (27 : ℝ) * Real.log 2 ≤ C

theorem target_bound : target_pred (18715/1000) := by
  norm_num [target_pred]
  linarith only [Real.log_two_lt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
