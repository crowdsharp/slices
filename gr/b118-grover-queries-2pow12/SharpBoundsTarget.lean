import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

namespace SharpBounds

/-- Grover Quantum Search Queries on N = 2^{12}: (π/4)√(2^{12}) ≤ C (≈ 50.27) (Optimal Grover query count on an unstructured 2^12-item database). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (Real.pi / 4) * Real.sqrt ((2 ^ 12 : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (5027/100) := by
  norm_num [target_pred]
  linarith only [Real.pi_lt_d20]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
