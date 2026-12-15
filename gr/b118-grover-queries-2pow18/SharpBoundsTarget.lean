import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

namespace SharpBounds

/-- Grover Quantum Search Queries on N = 2^{18}: (π/4)√(2^{18}) ≤ C (≈ 402.12) (Optimal Grover query count on an unstructured 2^18-item database). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (Real.pi / 4) * Real.sqrt ((2 ^ 18 : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (40213/100) := by
  norm_num [target_pred]
  linarith only [Real.pi_lt_d20]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
