import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

namespace SharpBounds

/-- Grover Quantum Search Queries on N = 2^{22}: (π/4)√(2^{22}) ≤ C (≈ 1608.50) (Optimal Grover query count on an unstructured 2^22-item database). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (Real.pi / 4) * Real.sqrt ((2 ^ 22 : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (160850/100) := by
  norm_num [target_pred]
  linarith only [Real.pi_lt_d20]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
